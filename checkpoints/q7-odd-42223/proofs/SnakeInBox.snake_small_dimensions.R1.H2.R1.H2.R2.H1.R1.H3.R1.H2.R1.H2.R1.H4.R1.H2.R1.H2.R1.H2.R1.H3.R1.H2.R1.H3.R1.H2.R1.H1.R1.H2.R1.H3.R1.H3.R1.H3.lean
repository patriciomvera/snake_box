import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (lf 1204357) (lf 7010591510958326464662) (lf 1053968771944571042) (lf 123156845821996)) (node (lf 100615582834835) (lf 117111747322053) (lf 13429720636300764741676) (lf 100615582834835)) (node (lf 123708011454609) (lf 14698602707) (lf 2023543) (lf 123708011454609)) (node (lf 129204227498147) (lf 6376104027) (lf 3326257) (lf 129204227498147))) (node (node (lf 110511187370117) (lf 833265998702641304) (lf 531485236149411938) (lf 109963377180726)) (node (lf 88520954929289) (lf 468422745127460932) (lf 140203773485287) (lf 88520954929289)) (node (lf 125905692565667) (lf 9002984002601856041108) (lf 16577650871) (lf 125905692565667)) (node (lf 16040452267) (lf 123709890978005) (lf 3187075) (lf 16040452267))) (node (node (lf 9731940489) (lf 69823350956087) (lf 7047274569) (lf 116561118134336)) (node (lf 1810593) (lf 1925325) (lf 1153051262549885104) (lf 1810593)) (node (lf 100617059377319) (lf 9076798001593970114710) (lf 999516) (lf 100617059377319)) (node (lf 11879686289) (lf 123710025162911) (lf 92369177608216) (lf 11879686289))) (node (node (lf 99516071190675) (lf 140200551833759) (lf 15638012073) (lf 139652204838996)) (node (lf 158336117121048) (lf 14027432137) (lf 2007219) (lf 158336117121048)) (node (lf 128104447402149) (lf 5973286937) (lf 9445881521099733975230) (lf 128104447402149)) (node (lf 12550824099) (lf 141302345441489) (lf 102265856147496) (lf 12550824099)))) (node (node (node (lf 9463472261) (lf 9076653869361651826838) (lf 59930162274341) (lf 100067638165556)) (node (lf 118209782161559) (lf 117111478853765) (lf 15906676941) (lf 118209782161559)) (node (lf 15235063971) (lf 51132995625029) (lf 974903) (lf 15235063971)) (node (lf 1053944579064430763) (lf 14967070931) (lf 3162443) (lf 1053944579064430763))) (node (node (lf 110512261177481) (lf 549473243359494170) (lf 131407277777063) (lf 125356540198966)) (node (lf 7969714099905612644488) (lf 119310502125765) (lf 16040960177) (lf 7969714099905612644488)) (node (lf 125905692598437) (lf 531476438982516818) (lf 1007707) (lf 125905692598437)) (node (lf 8781505959783715651750) (lf 15101305045) (lf 1409068) (lf 8781505959783715651750))) (node (node (lf 11879587985) (lf 140200686117051) (lf 7047258153) (lf 126456722931776)) (node (lf 990879889287708812) (lf 7315497029) (lf 974899) (lf 990879889287708812)) (node (lf 127005875298467) (lf 48934106603545) (lf 69826438225983) (lf 127005875298467)) (node (lf 12953460881) (lf 1008928926708973726) (lf 102264782405656) (lf 12953460881))) (node (node (lf 117110136283283) (lf 4362584112) (lf 4501501009324950700074) (lf 139652339056726)) (node (lf 106113677910169) (lf 14027432081) (lf 2023603) (lf 106113677910169)) (node (lf 128104984289445) (lf 123709622509769) (lf 17249067233) (lf 128104984289445)) (node (lf 29140413874196) (lf 9445746397716005191840) (lf 117659019165736) (lf 29140413874196)))) (node (node (node (lf 11074117765) (lf 101717107974297) (lf 486445941139210276) (lf 116560312827956)) (node (lf 819742003801809042) (lf 954875284611965060) (lf 1067481769849749676) (lf 819742003801809042)) (node (lf 1351717) (lf 414379549934632980) (lf 7986798679) (lf 1351717)) (node (lf 11879686315) (lf 9224371956933029675162) (lf 3342667) (lf 11879686315))) (node (node (lf 900812294115631236) (lf 1532077) (lf 8781695141208057757862) (lf 109963645616186)) (node (lf 7969822190145161560200) (lf 128107668971721) (lf 16040730801) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 122610110881991) (lf 17114816747) (lf 125906229502117)) (node (lf 97318524526761) (lf 1826911) (lf 1572928) (lf 97318524526761))) (node (node (lf 10134659219) (lf 140200686117039) (lf 128108608659657) (lf 123158724870216)) (node (lf 14966595743) (lf 15906513101) (lf 811091) (lf 14966595743)) (node (lf 1035927981531652258) (lf 5973401625) (lf 141304358985919) (lf 1035927981531652258)) (node (lf 3959873587) (lf 53332690051105) (lf 117657945423896) (lf 3959873587))) (node (node (lf 99516071190661) (lf 17248559295) (lf 9224444023324234498218) (lf 126459138850916)) (node (lf 12953329817) (lf 15101206673) (lf 1859795) (lf 12953329817)) (node (lf 8560081976655523119240) (lf 123709622493337) (lf 141304291655872) (lf 8560081976655523119240)) (node (lf 4161200178) (lf 6913040483) (lf 139649252048936) (lf 4161200178)))) (node (node (node (lf 13221798021) (lf 106115288703145) (lf 9003056068993060733092) (lf 126455917625396)) (node (lf 5905784852) (lf 14362935495) (lf 17114718443) (lf 5905784852)) (node (lf 55528894341157) (lf 119311307415701) (lf 17114783959) (lf 55528894341157)) (node (lf 12819243183) (lf 6510321749) (lf 3178861) (lf 12819243183))) (node (node (lf 1302673) (lf 105565599989932) (lf 1908841) (lf 125356808634426)) (node (lf 14698111123) (lf 8560262142083443769480) (lf 1153052362330144944) (lf 14698111123)) (node (lf 8412526040113556504708) (lf 8191327264458147414166) (lf 16846119099) (lf 8412526040113556504708)) (node (lf 12953460911) (lf 123710025195735) (lf 1835104) (lf 12953460911))) (node (node (lf 1220629) (lf 140200551866551) (lf 128108608430249) (lf 117661971955796)) (node (lf 14966841503) (lf 15906611405) (lf 2023669) (lf 14966841503)) (node (lf 6979715113) (lf 5973385289) (lf 140204310257855) (lf 6979715113)) (node (lf 12148170899) (lf 123710025212065) (lf 139648178307096) (lf 12148170899))) (node (node (lf 14295408773) (lf 1613893) (lf 7315742765) (lf 14295408773)) (node (lf 15101075617) (lf 6107619411) (lf 16443547861) (lf 15101075617)) (node (lf 1400875) (lf 977398781112287384) (lf 3211553) (lf 1400875)) (node (lf 7919353911) (lf 15369789603) (lf 105564659515436) (lf 7919353911))))) (node (node (node (node (lf 1335429) (lf 9076653869361651925158) (lf 1876069) (lf 125355869110316)) (node (lf 118207768879251) (lf 125907840344261) (lf 15906726117) (lf 118207768879251)) (node (lf 11208532131) (lf 14430134419) (lf 1040503) (lf 11208532131)) (node (lf 129205167038635) (lf 6241869907) (lf 3277119) (lf 129205167038635))) (node (node (lf 110512261111941) (lf 864792845361676440) (lf 531485236149411938) (lf 116560447045686)) (node (lf 119307817394327) (lf 57180510822468) (lf 140203773485231) (lf 119307817394327)) (node (lf 125906229436579) (lf 9003002017000365523092) (lf 2056315) (lf 125906229436579)) (node (lf 12819226791) (lf 15101305051) (lf 3219847) (lf 12819226791))) (node (node (lf 10805715081) (lf 69823216705591) (lf 7047274537) (lf 117660629778496)) (node (lf 1220749) (lf 15705260236) (lf 1007735) (lf 1220749)) (node (lf 127005338443943) (lf 1777753) (lf 8188166236) (lf 127005338443943)) (node (lf 106114751733905) (lf 140202833862815) (lf 94568200896536) (lf 106114751733905))) (node (node (lf 117108257235091) (lf 7084410014100092207262) (lf 1049465172316979368) (lf 123159664394326)) (node (lf 10805829785) (lf 114912724066449) (lf 2056439) (lf 10805829785)) (node (lf 97318121824393) (lf 123709622509781) (lf 9445881521099197104318) (lf 97318121824393)) (node (lf 1482805) (lf 123709622460577) (lf 105564391079976) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 9076653868811560468630) (lf 486445941139456068) (lf 102266661453876)) (node (lf 100615985488019) (lf 125907571875973) (lf 15906676909) (lf 100615985488019)) (node (lf 11476983971) (lf 51132995624981) (lf 8523800679) (lf 11476983971)) (node (lf 1053944579064422562) (lf 16846151899) (lf 3195211) (lf 1053944579064422562))) (node (node (lf 110512261243017) (lf 1581243) (lf 131407143297191) (lf 126456051843126)) (node (lf 7969822190145161576596) (lf 110514274869385) (lf 17248936169) (lf 7969822190145161576596)) (node (lf 99517145063557) (lf 531476438982516818) (lf 1007675) (lf 99517145063557)) (node (lf 1450033) (lf 15101305037) (lf 1474612) (lf 1450033))) (node (node (lf 14027071633) (lf 106115691372719) (lf 57731139051561) (lf 139650862661696)) (node (lf 10805829787) (lf 7315628109) (lf 1007715) (lf 10805829787)) (node (lf 127005875364007) (lf 6510288983) (lf 572024230805094494) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 1144037465621479582) (lf 105563317338136) (lf 7084346957107568115856))) (node (node (lf 10268876933) (lf 4362584096) (lf 16040960235) (lf 125359358771296)) (node (lf 123705863954585) (lf 15101206729) (lf 2056419) (lf 123705863954585)) (node (lf 128104447385737) (lf 123709622509721) (lf 17249067201) (lf 128104447385737)) (node (lf 3557064724) (lf 9445746397716005126304) (lf 123156577386536) (lf 3557064724)))) (node (node (node (lf 13221601413) (lf 106115288719529) (lf 9003074085041039229124) (lf 117659824472116)) (node (lf 963857191877664914) (lf 1026932878649892996) (lf 1957999) (lf 963857191877664914)) (node (lf 29140078370853) (lf 396363501956268052) (lf 7986798647) (lf 29140078370853)) (node (lf 8707655931444491223180) (lf 1810525) (lf 3277149) (lf 8707655931444491223180))) (node (node (lf 9731940485) (lf 1581237) (lf 9076843046387410583718) (lf 116560715481146)) (node (lf 1269787) (lf 8560262142083443769540) (lf 17248886993) (lf 1269787)) (node (lf 125905692565637) (lf 119311441649815) (lf 17114816731) (lf 125905692565637)) (node (lf 11879702701) (lf 69825498701911) (lf 1638472) (lf 11879702701))) (node (node (lf 12013723795) (lf 140200686117023) (lf 128108608659625) (lf 125357748158536)) (node (lf 12819095707) (lf 14832738501) (lf 811059) (lf 12819095707)) (node (lf 1384489) (lf 53332287332425) (lf 140204578824415) (lf 1384489)) (node (lf 12282405043) (lf 123710025212121) (lf 123155503644696) (lf 12282405043))) (node (node (lf 117108257235077) (lf 141300197744817) (lf 1941613) (lf 139653278580836)) (node (lf 15100813465) (lf 1008921229187940496) (lf 1859763) (lf 15100813465)) (node (lf 8560118005452542083208) (lf 119311307448473) (lf 3285391) (lf 8560118005452542083208)) (node (lf 64875347238962) (lf 7181492323) (lf 98967589650476) (lf 64875347238962)))) (node (node (node (lf 92918464454789) (lf 101716973658265) (lf 9003074083391570215076) (lf 139650057355316)) (node (lf 5905842201) (lf 15436677319) (lf 17114718439) (lf 5905842201)) (node (lf 95119098552483) (lf 9003002018649834406084) (lf 17114783927) (lf 95119098552483)) (node (lf 16040468655) (lf 6510321741) (lf 3211631) (lf 16040468655))) (node (node (lf 1433745) (lf 1564735) (lf 7047274597) (lf 126456320278586)) (node (lf 14698373275) (lf 8560262142083443753096) (lf 1071986469257216176) (lf 14698373275)) (node (lf 96218610196643) (lf 9076798002144061571222) (lf 1144052309766652090) (lf 96218610196643)) (node (lf 97318390276241) (lf 140202833862875) (lf 1867876) (lf 97318390276241))) (node (node (lf 46732801155093) (lf 140200551866543) (lf 15638241481) (lf 123159530176596)) (node (lf 8191210140627843104918) (lf 14832738445) (lf 2056437) (lf 8191210140627843104918)) (node (lf 57177826205732) (lf 5973385241) (lf 140203773386943) (lf 57177826205732)) (node (lf 12550856883) (lf 123710025179345) (lf 94569274638376) (lf 12550856883))) (node (node (lf 14295670933) (lf 55531042054213) (lf 7315693645) (lf 14295670933)) (node (lf 106113677861009) (lf 14430150867) (lf 16443547829) (lf 106113677861009)) (node (lf 58827831877675) (lf 1008925627905540248) (lf 3277089) (lf 58827831877675)) (node (lf 100617327796375) (lf 15772475619) (lf 109962706092076) (lf 100617327796375))))) (node (node (node (node (lf 1335443) (lf 9076653869361651925142) (lf 59930162520101) (lf 126455380754476)) (node (lf 100615985504407) (lf 112713432342661) (lf 15906726061) (lf 100615985504407)) (node (lf 11476967587) (lf 14698569875) (lf 974951) (lf 11476967587)) (node (lf 129204361715875) (lf 14967087323) (lf 3350935) (lf 129204361715875))) (node (node (lf 92919001391241) (lf 1531963) (lf 64878166204514) (lf 117659958689846)) (node (lf 119307280507017) (lf 57180510879817) (lf 140203773452463) (lf 119307280507017)) (node (lf 99517413531813) (lf 9003002018649834291348) (lf 1040507) (lf 99517413531813)) (node (lf 16040452263) (lf 14832853205) (lf 1245208) (lf 16040452263))) (node (node (lf 11879456905) (lf 1432213954964701238) (lf 57731273269289) (lf 123158187999296)) (node (lf 1810581) (lf 6241787981) (lf 974947) (lf 1810581)) (node (lf 127005875314855) (lf 48934106603593) (lf 884828) (lf 127005875314855)) (node (lf 12953460905) (lf 140202699612375) (lf 98966247473176) (lf 12953460905))) (node (node (lf 12147925139) (lf 9371810785588751483038) (lf 1925227) (lf 125358687682646)) (node (lf 12953329823) (lf 15101206733) (lf 2023651) (lf 12953329823)) (node (lf 101716168335497) (lf 119311441764553) (lf 9445881518900173848766) (lf 101716168335497)) (node (lf 3557179428) (lf 9445746397716005191888) (lf 109962437656616) (lf 3557179428)))) (node (node (node (lf 11074084997) (lf 106115288719541) (lf 486445941139456036) (lf 105565196386356)) (node (lf 118209782145171) (lf 125908377247941) (lf 15906480301) (lf 118209782145171)) (node (lf 12013854883) (lf 51132995510293) (lf 8523800663) (lf 12013854883)) (node (lf 1417261) (lf 14698569883) (lf 3244363) (lf 1417261))) (node (node (lf 756688309946753156) (lf 12550840493) (lf 9076870068535266394310) (lf 139650191573046)) (node (lf 7969822186296669536392) (lf 119311039013063) (lf 16040927441) (lf 7969822186296669536392)) (node (lf 125906229469349) (lf 64877092331602) (lf 8523833403) (lf 125906229469349)) (node (lf 35737416605737) (lf 14832804045) (lf 1490998) (lf 35737416605737))) (node (node (lf 14027202705) (lf 106115691372703) (lf 7047028777) (lf 116561655005256)) (node (lf 10805829783) (lf 14027432133) (lf 1007699) (lf 10805829783)) (node (lf 819750800968704162) (lf 5973401673) (lf 572024230805094462) (lf 819750800968704162)) (node (lf 3691421747) (lf 1144036915530088606) (lf 109961363914776) (lf 3691421747))) (node (node (lf 12147957909) (lf 4362469408) (lf 15906726115) (lf 126458870415456)) (node (lf 123708011454623) (lf 123709085524113) (lf 2056403) (lf 123708011454623)) (node (lf 6789194545579406164104) (lf 119311441666201) (lf 141304358772929) (lf 6789194545579406164104)) (node (lf 9002839869819446395028) (lf 9445746397715736690848) (lf 125355600674856) (lf 9002839869819446395028)))) (node (node (node (lf 11074183301) (lf 106115288719513) (lf 9003074085041039229092) (lf 123157382692916)) (node (lf 963870386419851410) (lf 1026937276964839556) (lf 201218077835366) (lf 963870386419851410)) (node (lf 55528357437477) (lf 119311307530437) (lf 7986667575) (lf 55528357437477)) (node (lf 11879702699) (lf 6510321755) (lf 3211615) (lf 11879702699))) (node (node (lf 11611021453) (lf 1581229) (lf 9076870068535266164902) (lf 117660227125306)) (node (lf 10671579283) (lf 8560226109437932765320) (lf 17248886961) (lf 10671579283)) (node (lf 125906229436549) (lf 122609976533143) (lf 17114816699) (lf 125906229436549)) (node (lf 106114751783081) (lf 1576312652513886294) (lf 1736788) (lf 106114751783081))) (node (node (lf 14161207443) (lf 105015911309487) (lf 15638257865) (lf 126457259802696)) (node (lf 12819095703) (lf 15906480325) (lf 679987) (lf 12819095703)) (node (lf 3221561380) (lf 6510288981) (lf 140204578824383) (lf 3221561380)) (node (lf 12550840499) (lf 123710025212113) (lf 125354526933016) (lf 12550840499))) (node (node (lf 117110136316053) (lf 17248559281) (lf 7315742821) (lf 139653412798566)) (node (lf 12953329809) (lf 1728595) (lf 1728691) (lf 12953329809)) (node (lf 8560118009301034123400) (lf 123709622395033) (lf 3227925) (lf 8560118009301034123400)) (node (lf 64875347238962) (lf 15504023779) (lf 100067101294636) (lf 64875347238962)))) (node (node (node (lf 110510650499205) (lf 106115288604825) (lf 9003074085041038983332) (lf 102266795671606)) (node (lf 48380659310612) (lf 15436792007) (lf 16040911023) (lf 48380659310612)) (node (lf 99517145063587) (lf 8117540287063797563540) (lf 16577781975) (lf 99517145063587)) (node (lf 11745452199) (lf 6241820749) (lf 3285391) (lf 11745452199))) (node (node (lf 1433759) (lf 35738356244535) (lf 57731273498697) (lf 139650460008506)) (node (lf 120407194820755) (lf 181426532859980) (lf 1153052362329948336) (lf 120407194820755)) (node (lf 100616656707747) (lf 9076770979996205891734) (lf 8188166236) (lf 100616656707747)) (node (lf 11879686313) (lf 123710025195679) (lf 1884262) (lf 11879686313))) (node (node (lf 151738241974293) (lf 140200551866527) (lf 15638241449) (lf 125358553464916)) (node (lf 1318945) (lf 1712209) (lf 2007267) (lf 1318945)) (node (lf 97318121824421) (lf 6510288969) (lf 9445881521099734106334) (lf 97318121824421)) (node (lf 12282388643) (lf 123709890961617) (lf 98967321215016) (lf 12282388643))) (node (node (lf 117110136283269) (lf 1459212463857270853) (lf 7315693613) (lf 117110136283269)) (node (lf 123705863905425) (lf 14698586323) (lf 16443416757) (lf 123705863905425)) (node (lf 96218878664867) (lf 1008925627771322520) (lf 3326241) (lf 96218878664867)) (node (lf 105015642742935) (lf 15504007331) (lf 116559775957036) (lf 105015642742935))))) (node (node (node (node (lf 10872832132) (lf 9076626847213796245654) (lf 59930430971941) (lf 139649520484396)) (node (lf 118208171548823) (lf 125908377215173) (lf 130307900350637) (lf 118208171548823)) (node (lf 12013838499) (lf 1744981) (lf 974935) (lf 12013838499)) (node (lf 837765199746654370) (lf 16846135515) (lf 3227973) (lf 837765199746654370))) (node (node (lf 110511187435657) (lf 549473243359494186) (lf 64878568865895) (lf 123157516910646)) (node (lf 6789122479188201341064) (lf 468422745127460932) (lf 1144045712696983726) (lf 6789122479188201341064)) (node (lf 95119098552453) (lf 1761367) (lf 1007723) (lf 95119098552453)) (node (lf 16040583343) (lf 123709890928845) (lf 1376296) (lf 16040583343))) (node (node (lf 14026940553) (lf 106115691405495) (lf 7047258185) (lf 125357211287616)) (node (lf 1810573) (lf 6241755205) (lf 974931) (lf 1810573)) (node (lf 100617059360931) (lf 5973401685) (lf 2089087) (lf 100617059360931)) (node (lf 11879653521) (lf 140202699579551) (lf 100065759117336) (lf 11879653521))) (node (node (lf 14295408787) (lf 1581121) (lf 7449976939) (lf 126458199326806)) (node (lf 15100813471) (lf 123709085556881) (lf 2023635) (lf 15100813471)) (node (lf 97318121808009) (lf 119311441764505) (lf 9408965512754617893054) (lf 97318121808009)) (node (lf 3557179412) (lf 8302034753247350751392) (lf 116559507521576) (lf 3557179412)))) (node (node (node (lf 13221568645) (lf 101717107974313) (lf 468429893160960036) (lf 109963242962996)) (node (lf 118209782210711) (lf 125908377182341) (lf 130307497500845) (lf 118209782210711)) (node (lf 8338730055520019054755) (lf 414379549934633028) (lf 8523800631) (lf 8338730055520019054755)) (node (lf 59926672416805) (lf 16846119067) (lf 3260747) (lf 59926672416805))) (node (node (lf 900803498022609028) (lf 1532085) (lf 9076870068535266394278) (lf 105565599039546)) (node (lf 7969822190145161576584) (lf 119310502125705) (lf 16040927409) (lf 7969822190145161576584)) (node (lf 125905424130181) (lf 64877494992983) (lf 8255266875) (lf 125905424130181)) (node (lf 167129056116776) (lf 1008927827197329612) (lf 1523770) (lf 167129056116776))) (node (node (lf 7674638256168252833928) (lf 140200686117047) (lf 15638257893) (lf 117661166649416)) (node (lf 12819112095) (lf 14832771277) (lf 1007667) (lf 12819112095)) (node (lf 1035923583082487970) (lf 48934106505241) (lf 572024230804963390) (lf 1035923583082487970)) (node (lf 3959857203) (lf 1843297) (lf 116558433779736) (lf 3959857203))) (node (node (lf 14295441557) (lf 12953575601) (lf 16846282987) (lf 139653010145376)) (node (lf 10805780625) (lf 14027399313) (lf 2056371) (lf 10805780625)) (node (lf 8560118009301034123428) (lf 123709622493385) (lf 17248821441) (lf 8560118009301034123428)) (node (lf 1499191) (lf 9445746396616225063072) (lf 126455112319016) (lf 1499191)))) (node (node (node (lf 13221666949) (lf 101717107875993) (lf 8707908163813707907236) (lf 125356405981236)) (node (lf 1253401) (lf 127008023060679) (lf 16040943847) (lf 1253401)) (node (lf 55528894308389) (lf 121510330785989) (lf 17114783975) (lf 55528894308389)) (node (lf 11879702695) (lf 6241869909) (lf 3277151) (lf 11879702695))) (node (node (lf 13758505101) (lf 1482925) (lf 9076870067985174806694) (lf 123157785346106)) (node (lf 12550660251) (lf 8560262138234951729288) (lf 1153052362330144976) (lf 12550660251)) (node (lf 6641602578041397330052) (lf 9076798002144061571270) (lf 16846250171) (lf 6641602578041397330052)) (node (lf 11879702697) (lf 1576329145255452762) (lf 1753174) (lf 11879702697))) (node (node (lf 7748434236364146507923) (lf 105015911309471) (lf 15638257833) (lf 139651399532616)) (node (lf 14966579351) (lf 13758931085) (lf 549504032302579762) (lf 14966579351)) (node (lf 6979657764) (lf 53332287332377) (lf 140204578693311) (lf 6979657764)) (node (lf 12148170915) (lf 141302345490653) (lf 126454038577176) (lf 12148170915))) (node (node (lf 12147925125) (lf 9445602264933327044768) (lf 59930565189677) (lf 12147925125)) (node (lf 15100813457) (lf 5839167571) (lf 9224480056518695862450) (lf 15100813457)) (node (lf 8560118009301034107016) (lf 1008925627905638600) (lf 3326229) (lf 8560118009301034107016)) (node (lf 7919296562) (lf 15772459235) (lf 102266124582956) (lf 7919296562)))) (node (node (node (lf 92919001325701) (lf 864792845495992488) (lf 1892455) (lf 105565330604086)) (node (lf 84122774184073) (lf 1646665) (lf 17114718383) (lf 84122774184073)) (node (lf 125905424130211) (lf 9003002018649834406036) (lf 16577781943) (lf 125905424130211)) (node (lf 12819226795) (lf 12839366271999406669900) (lf 3252619) (lf 12819226795))) (node (node (lf 11678236816) (lf 69823350956091) (lf 57731273498665) (lf 109964048269376)) (node (lf 981886983952621714) (lf 1794253) (lf 1153052362061512880) (lf 981886983952621714)) (node (lf 127004935774371) (lf 9076798002144061472918) (lf 999532) (lf 127004935774371)) (node (lf 12953460909) (lf 140202833862871) (lf 2080894) (lf 12953460909))) (node (node (lf 10268876947) (lf 140200551833775) (lf 128108474212521) (lf 126458065109076)) (node (lf 53330676293657) (lf 123709085556937) (lf 2007251) (lf 53330676293657)) (node (lf 92919941079177) (lf 6510288921) (lf 9445881521099734106302) (lf 92919941079177)) (node (lf 12282388627) (lf 141302345474209) (lf 100066832859176) (lf 12282388627))) (node (node (lf 87421443301523) (lf 1459221260487196741) (lf 7315497005) (lf 87421443301523)) (node (lf 123708011454617) (lf 14295916691) (lf 134705476960436) (lf 123708011454617)) (node (lf 102815948431523) (lf 1794139) (lf 3260721) (lf 102815948431523)) (node (lf 135802505322647) (lf 15772442787) (lf 117659287601196) (lf 135802505322647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196a33bc2870635 0x194233cc6590696 0x193a33dc663069a 0x19ee33d834b06ba) (w 0x19f622b814502e9 0x19fe08e812b000d 0x1a0607b80e7007d 0x14c4341c5330585)) (q (w 0x1a1e295853e8d0b 0x1a2617881c7097d 0x5d40bb810302a1 0x1a36239853e8d17) (w 0x792347c1cd03cd 0x4242004691839e 0x1a4e08a840c8803 0xbc41f5469587e2))) (q (q (w 0x1a6606f826a8d2f 0x79234dc1cf03cd 0x122c20a469d822e 0x122c09884148d3f) (w 0xfc012868a8263 0x1a2e10e8253038a 0xfa350c11103c9 0x542351c0ed0202)) (q (w 0x4640f2410b8216 0x1a9e08981e48d4b 0x1512354c2350bf5 0x194a355c4730726) (w 0x110c32a46ad88ba 0x1ac611b85fa8d5f 0x1ace03182ff063d 0x193a35ac2fb066d)))) (q (q (q (w 0xe8c16146b786a2 0xe4235dc3ab0d73 0x77c00346bd81a6 0x1b061d8854a8d7f) (w 0x1b0e1fa8453085d 0x9a2362c2fb0679 0xc5420c46c78482 0x168c2c5431589e2)) (q (w 0x1b2e0e284be8d93 0x1b362f180ff0bd5 0x15a356c6ad0bc9 0x18c00346cf85fe) (w 0x1b4e17582b88da3 0x1b561b980630159 0xcea36bc0690d9d 0x1b4419046d98a32))) (q (q (w 0x1b4627c84f107f2 0xae415b82cd0529 0x1b6e17e831e852b 0x5dc0ba81030271) (w 0x1b760da803e8273 0x1b7e0da814102e9 0xfa370c24b0401 0x1b960cc86e3819e)) (q (w 0x1b9e09e81dd0401 0x92c274c4e90411 0x157a370c1410dc2 0x81a374c24f0a36) (w 0x1062375c13d03ba 0x1502376c4f9050e 0x4f400346ef8a56 0x149423e853e8de3))))) (q (q (q (q (w 0xa5c28e833c8de7 0x1bde0a281728deb 0x141c2eb82970ba1 0x98410246f98a0a) (w 0x6f40bb46fb8a36 0xfd420946fd824a 0x1c0608f81728dff 0x1c0e1ba80f3015d)) (q (w 0x81a382c141007d 0x91c1024707827a 0x5d40818176848f 0x944129803e8e13) (w 0xbac1ba83ee8e17 0xb7e16f83ee8e1b 0x1512387c4f1063d 0x964102471188fa))) (q (q (w 0x1c561d9854e8e27 0xcea38bc0f30151 0x77435f471989da 0xefc28c85608d7f) (w 0x1c7617583e68e37 0x81205bc0b701b5 0x4b40f640db8a36 0x1c862c582bc8e3f)) (q (w 0x104a391c3f90829 0x68c0ba4725850e 0x1ca61c983228e4f 0x1c5a395c4cf0a81) (w 0x90c0fa471786ea 0x6dc25f472d8a1e 0x104017472f893e 0x5bc0b882170012)))) (q (q (q (w 0x1cc617b832a8013 0xa5c37a84f10865 0x1cd6292853e8e67 0x1cde14e84590531) (w 0xcf239cc3f10819 0xfa39dc089052e 0x157a39ec1c90372 0x1d06216873f89d6)) (q (w 0x1d0e0108289056d 0x10ca3a2c0730641 0xfdc2094747828a 0xfa3a5c4830e93) (w 0x374135474d836e 0x1d46042803e8e9f 0xee43a9c301066d 0x125c1fd842c8eab))) (q (q (w 0x94c1e185648eaf 0x126c28b84bf0e7a 0x1d6e043833a8eb3 0x10b42ae83bf0531) (w 0x1d7624d85170d0a 0x13e4097828f0831 0xc7c1eb833a8ebf 0x1d8617d80630106)) (q (w 0xfd414384510831 0x1d9609781728ec7 0x3ec0e1821d04ed 0x1da602d81ea8ecf) (w 0x1dae20684cb0a7d 0x147414b84510865 0x224103476d87ea 0xb5400782908edf)))))) (q (q (q (q (q (w 0x4bc0b984150832 0x73c35347718ebe 0x1dd61b080988ee7 0x15ce15e85730b1d) (w 0x4f4101458f8b26 0x286050816c8b27 0x1a423bbc05b03d1 0x114c20a47798222)) (q (w 0x22410b82048ef7 0x1dfe28286748efb 0xc4a3c0c0890409 0xcf2189c40f09a2) (w 0x163415e47838112 0x18b6284862c8b1b 0x10523c2c08d040d 0x6b40ad4787889e))) (q (q (w 0xa0c22d84128f13 0x1e3617b83108f17 0x7ca3c7c1450405 0xc6a3c8c1d1047a) (w 0x13b426d83ef059a 0x1e560d6826c8f27 0x1e5e191805903cd 0xc423ccc51503e9)) (q (w 0x7340f2479b89aa 0xc461cc83108f3b 0x150a3cfc02b056d 0x137c19247a1899e) (w 0x13d4190431d863a 0x1b8a192c4fd03da 0x1b8e10382050346 0x1e8e10281650415)))) (q (q (q (w 0x15123d2c1cd03ed 0x11ac25f47a788e6 0x16462c882bc8f53 0xc8c18e82fb06f5) (w 0xcfc18083ca8f57 0x84c37047ad867a 0x145c24d842c8dc3 0x1ec601581748f5f)) (q (w 0x161a3d9c23b03e5 0x14942a745878b3e 0x136426e87468f6b 0x1ede39581e68e8f) (w 0x71c3dcc02902e9 0x50c24e842e8f77 0x43a0a1c4d909ba 0x1e6c0f3417f82fe))) (q (q (w 0xe4c3cdc35b00b6 0x1efe0e282768f7b 0xfd43d747c18426 0x1f1629285408f87) (w 0x1d923e3c4c903cd 0xe141e447658046 0x13bc04480850ac2 0xf2628d82030412)) (q (w 0x9dc0b180c5014d 0x50401f808501d2 0x87412787670792 0x87407887be8793) (w 0x189c28481cd0f66 0x18da1e4c56b0792 0xf242f5822b0ee6 0x116c16782f28793))))) (q (q (q (q (w 0xfc24f84b9097a 0x19141e485d2859f 0x1cac35343c98f7a 0x1f2639581e48f67) (w 0x1c24041812f000d 0x70c01280a702ee 0x1f3617b832c8f97 0x105e20e84dd082d)) (q (w 0x10762a084cd061d 0x191c3e7c1190f91 0x71412482768fa3 0x11f42f68639043a) (w 0x1ecc07886ef0a8a 0x17523e9c56b0726 0x1ef43e887d30f9e 0xe142b147cf8726))) (q (q (w 0x127c24483af0d0a 0x71401f82cf04a2 0x3d407280f10b82 0x1bbc2e442cf8ad6) (w 0xab414c43af8456 0xfd43d780b1009e 0xfc34587cb004a 0x9dc129824f04a2)) (q (w 0x15ac0e2845d043a 0x1782156c0c5018e 0x1ecc2d3468b8dde 0xb3c1d782ad0f97) (w 0xab618383930f66 0x44413c87a7082d 0x178c22e87c9083a 0xd543d987cf055a)))) (q (q (q (w 0xab63de83930792 0x10541ea84d90ab9 0x117424183f7096e 0x1e7435281110c8e) (w 0x126434281cd0ad2 0xab41d583a30586 0x1c2c13b42cf8c3e 0x126435c43af843a)) (q (w 0x1a1438585630793 0x15a417882e507aa 0x1e9e1d586848d73 0x158e2b284e30ac5) (w 0x11740f281190ba9 0x1f3e24c82c28acb 0xb641e447d185b2 0x7342b284c1097e))) (q (q (w 0x1ae40e285690b8e 0x1f4e012804e8acb 0x159407f80c7075e 0x15a416781c50d72) (w 0xfa167c2ad0f7a 0x15961f683af8786 0xcec07e84f50dc5 0xac1df8089015e)) (q (w 0xd641a3863f0c86 0x1ae610b851b0686 0x164044878d0c85 0xfa3c6c0b1015e) (w 0x1bc23eac25f04c2 0x1f5410282030102 0x146c012801f0d7e 0x21410246f1842e))))))) (q (q (q (q (q (q (w 0x158424f84ef007e 0x1f5e28d87d50ac6 0xb6c34283c90ab9 0xf4c3eb81c70fa6) (w 0x146c1c9878d07ba 0x1f5a16dc6f1042e 0x85c16d83d901fa 0x93c3df42db8d72)) (q (w 0xb6e10b82db01fe 0x9dc1e4c1c30db9 0x15821eec3d90786 0x93c10983dd0f4e) (w 0x146c2b482db0b96 0xb3e15687bd059e 0x126416dc3ab0585 0xe143d3855f07bb))) (q (q (w 0x1dcc2e446b98ada 0x1ae42b085350dbb 0x172c2e0856d049e 0x146c16782ad0f7a) (w 0x11406280b08d73 0xf541e9819b0aca 0x9dc28d85610abe 0x93c10a856d01fe)) (q (w 0x1dcc31740c58f4e 0xb3c2f185350337 0x157c1c283dc87a7 0x3141e9851b0ac2) (w 0x66a1e9c2ad0d72 0x3142f183d304b2 0x15a416782ad0d72 0x44c3ce40c5855a)))) (q (q (q (w 0x31416785e30c3e 0xfb41e1873c8337 0xf4e07f856d06ea 0xf7638583c30ac5) (w 0x17922b2c70b0ac5 0x11042f746af8d5e 0x1872357c6af089a 0x1dcc3ce86b98456)) (q (w 0x126435d46f18226 0xbc41ea85648e17 0x1aec2f68483096e 0x15962b686a70d4a) (w 0x92425b83d50ac5 0x73c2a1861d08e6 0xe4c2b284cf039a 0x1dcc35c45658ada))) (q (q (w 0x1cf425e478d8bbe 0x1e9e2b683d50786 0x9242f0852b044d 0x5e43d385630476) (w 0x14c424183f708e2 0x5e62b686a70d76 0x118c0bc81cd0f19 0x1d720bcc70b0aca)) (q (w 0x113c1fa875905ca 0x44c2f642278ada 0x1e840f244638232 0x118c3ce862908fa) (w 0x5e61c98179044e 0x12fc26083850fa1 0x116c1ba83d307da 0x44c23185c10d9a))))) (q (q (q (q (w 0x89e175856d079e 0xf4e0e681cf0d71 0x1ef40bc822703ca 0xab40cd80c5059e) (w 0x934125803e818b 0x66e24986c082f3 0x1532113c5030efd 0xb0a156c23b0926)) (q (w 0x12fc26082d908d6 0x11ae0a08202859f 0x18f22b2c081014d 0x21438245ed8456) (w 0x17b235cc2050406 0x1f122f6c3930dde 0x1f142f646c18726 0x1f1432545ed8726))) (q (q (w 0x3161c980c50bda 0x3142f6c2310bf1 0x17e61c986ef0c5e 0x1582366c11703d1) (w 0x14641df83690e32 0x115424d84be8e17 0x1d6624684bc8e33 0x18923aec1cd03e5)) (q (w 0x198a3bfc5070a12 0x17da3c6c355068e 0xe4c11a86ef0456 0x1e9e08b86028f43) (w 0x1ef61aa835b0ba5 0x1d02316c5030c59 0xa5c19f47418936 0x139c19f47bf8a3a)))) (q (q (q (w 0x1e842fc43398672 0xd5432840c5818a 0x126c25c433f86b2 0x122c20b45f98ad6) (w 0x1a3e02d868e8f43 0x1f462e081170ba9 0x1c0e01580890e05 0xce23ebc3930ddd)) (q (w 0x16c34d47d98112 0x148404782048fb7 0xd1c1ad85d08fbb 0x15fc2ce857a8fbf) (w 0x15fe1ba871c8af7 0x12542c585a30b35 0xec42a74495857a 0x166e1cc86ee8b17))) (q (q (w 0x1fe03f830500ad 0x6ce0e081b3007d 0x1202182c4d303d1 0xaf42c485a10b32) (w 0x162604682048903 0x10ba2ccc4d30819 0xfe4087459d89d6 0x1c362b4870c8b43)) (q (w 0x1b9238ec05b03cd 0x9ec20840498092 0x108e24984228dcb 0x16523f0c2350b61) (w 0xaf61da82bd0d92 0x10b2364c2970f3d 0xfa23cfc51d052e 0x1f962b687e3877e)))))) (q (q (q (q (q (w 0x1f9e127856b04ed 0x42a33cc78d0cf1 0x13e43b1410b833a 0x50e22b8142833b) (w 0x1b7a098c4fb0261 0x74439646df8426 0x1ce621d87388e5b 0x1eea3a1c3730e85)) (q (w 0x1474399476388c2 0x1e361d387928e67 0x1a523c9c3490e61 0xdc43b0443f887e) (w 0x1ae610b86b88d2b 0x15d22d1c5a30e41 0x16142bb45758b3e 0x15f62c2857c8aef))) (q (q (w 0x1e4a2c0c5850b01 0x139421a45158a2a 0x13d419144318862 0x13e420d458589c2) (w 0x167e00d804e8837 0x1c861138149000d 0x1d8616c82d50645 0x13da33bc4f90ced)) (q (w 0xa6a3c9c4f907ee 0x1eee19c833b0a3a 0x1fa61af835d0b99 0x1fa42e983610ca1) (w 0xd341b085d08fd7 0x1fb435b85cc8fdb 0x17641b086568d6f 0x1fbe29c83908fdb)))) (q (q (q (w 0x1c3a3f8c025007d 0x594055470f89ba 0x13b418f41658152 0x11242f547f389b6) (w 0x128421647f58cd6 0x4540ad47f78a2e 0x105416a829082b7 0x6b413442918832)) (q (w 0xcec18082c28ff3 0x1ff61f884248ff7 0x103a38ac50d0e29 0x9e420747ff84f6) (w 0x200e0d1814e9003 0xcda402c05509ed 0x201e19e808f0796 0x104a3d3c1130f4d))) (q (q (w 0x1fe2404c28308a2 0x1dc003480b847e 0x37c136407780ca 0x203e17583ea901b) (w 0xfaa408c5070e61 0x1f8c3ef481385ca 0x158a3dec3430f7a 0x1f7e1df86970faa)) (q (w 0x16b23f1c23f04d5 0x93c06d481583ee 0xe7e2c7839e81b7 0x15322c7c3610c99) (w 0x180240bc503047e 0x8dc3034819846e 0x119c40b88190ad2 0xaf240bc52b08f2))))) (q (q (q (q (w 0x140c11f854f065a 0xc2c2dc85690b7e 0xb2c1cb88170132 0x14ac29f85410732) (w 0x1ed215ec5b106b6 0x16aa185c503047e 0x206e2da88178fb6 0x10ba40ec3990f89)) (q (w 0x207e28f83fd0292 0x16a2406c1ad1019 0x6b40ac4821846e 0x209641085b11047) (w 0x262413c4d10849 0x8cc412482986b6 0x8d42fe481b9036 0x206c2d248258ee6))) (q (q (w 0x20ae1d887b49037 0x1f7a40dc81b0b5d 0xfd409847df8ad2 0xbac24d84b6905b) (w 0x10e432986710fea 0x20be14b87ae8feb 0x72a418c3990a81 0x12dc25c82f1032e)) (q (w 0x145c1fa849b085e 0x1fd42dc85bd032f 0x110c22684490872 0x202c2df41cb88e6) (w 0x66c25b47f58b52 0xbac407819b8a06 0x1fd431f864b0c8a 0x14ac22684390396)))) (q (q (q (w 0x20c42e941cb88e6 0x202c2ec46458ad2 0x172c29586450c97 0x1fd611d85628c8b) (w 0xbdc19487f90762 0x1ebc37c82970ba2 0x191432587bd0936 0x120c1dd82c28c8b)) (q (w 0x15a40cb880f0912 0x65c4058660832f 0xb0a0cbc5fd0c82 0x1d5415984970506) (w 0xbac1b48297085a 0x89c32b866907ea 0x192e28085030a0e 0x8dc15e81cb0a7d))) (q (q (w 0x8cc40d859b0a56 0x8cc32285ca8397 0x175c1fa81310b86 0x10e40e585d50b9a) (w 0x206c221844d0892 0x65c406865a8397 0x4c411985fd0c82 0x1974326865f07ea)) (q (w 0x112421c81cb0b9e 0x4c640d8443089a 0x16920cbc4df0825 0x4c609885b5102e) (w 0x72e24484830585 0xc42098c1310b5d 0xc0c37a42bd86ae 0xe5c2a04357811a)))))))) (q (q (q (q (q (q (q (w 0x1be60d2814c8c8b 0x153a349c47d0d25 0xc823dec2410a1e 0x1064407c4dd09e2) (w 0x1d6240bc4f9050e 0x1b120e0c1c105d2 0x81a174c5210112 0x1d423acc1d30422)) (q (w 0x5e410182050296 0xeec1f4481b842a 0x4340a648338742 0x20d60298094821b) (w 0x20de1d382e507dd 0xc6c18f80170525 0x20ee17582ba9073 0x45c1828117081d))) (q (q (w 0x91e0ed8246860b 0x18723a6c1c70e99 0xdcc190483d8a56 0x210627a831e907f) (w 0x1a421c3f50865 0x1062422c1210266 0x16c1824847802a 0x21261448744860b)) (q (w 0x1cc190800f0159 0x213626884209097 0x1f72427c2fb0635 0xcf43d684f501b2) (w 0x14404848518672 0x35e19e833701ae 0x126c2b4873f086d 0x1d4192473f8a2e)))) (q (q (q (w 0x214e1c98540864b 0x2156005801502e5 0x792182c27b0609 0xe4c18f48578b32) (w 0x132c205485980b2 0xb2c1ca858c90b7 0x150242ec5410a7e 0xc8242fc3950a52)) (q (w 0x143c3ae486189ce 0x13540fb450f8482 0x218e289834f065a 0x21660f388590a81) (w 0x219629384790a7d 0x18ba04ec0dd0139 0x12bc1ee48678466 0xeba1eec1c90e7a))) (q (q (w 0xebe25e856305e2 0x157a257c8270651 0x126c28b855d01b2 0x1c9627c872490d3) (w 0x21ae1df85690ab9 0x14fa174c29705d1 0x113c3e1485b90b6 0x396072803e8f87)) (q (w 0x21b624b83fb085d 0x21be24b83fb0f3d 0x20b2072c0f501c9 0x134c34e40f5889e) (w 0x147c10b8202905b 0x3343a64871828a 0x5140ba80b1015a 0x3340564873842e))))) (q (q (q (q (w 0x85c33e48758162 0x85c04280ae90ef 0x1bde10b86f690f3 0x21ee25282510abd) (w 0x14fa40dc51f1035 0x46423e81e5099e 0x21ee28b887a90fb 0x22429083670d89)) (q (w 0x220604086d490ff 0x5e401f80850411 0x82610e81c3036a 0x220e23e811910ad) (w 0x221629384750a7d 0xc4618884cd1061 0x147422c82970869 0x53428f814e886b))) (q (q (w 0x8062748200910f 0x1a157c2af0531 0x222609784e9823e 0x5ca3c2c1df0f09) (w 0xc12445c16f008a 0x77400343058896 0x223e001814e911b 0x2246055800b015d)) (q (w 0x81a449c031015d 0x158244ac1dd0292 0x5da44bc3bb0a66 0xac0bb48998052) (w 0xfc04582049137 0x157a44ec1df02f2 0xada44fc251093e 0x16042c848a1852e)))) (q (q (q (w 0x228e09781768b03 0xcb2452c145040d 0x1441914827904e 0x13c419148a785fe) (w 0x164e0ee85929153 0x5d2455c12702ed 0x80a456c16f001a 0x7b2457c14104be)) (q (w 0xa4a032c1d900ca 0xb4e190831f05a6 0x22c61d683a50585 0xbfc33f84f503d9) (w 0x22d611a85f49167 0x22de29a82590abd 0x12fc168804b05e5 0x354101404b8972))) (q (q (w 0x133419448b9840e 0x22f6442885c9177 0xd0245fc43d0ff9 0x11a2460c303011a) (w 0x6c0bb417b82f6 0x144003401b8386 0x14618d831f002e 0x76c0a082550405)) (q (w 0x222c017817288d3 0x5e43ee803e9187 0xec01786de8fbb 0xbc006816e805f) (w 0xbe36f8141036a 0x210a462c2790541 0x19c003484388a6 0x117c3a448c780f2)))))) (q (q (q (q (q (w 0x117c3b24749850e 0x51428f88428ecb 0x139426c84149087 0x2136426832c9193) (w 0xf2e06c83890795 0x10361f8843d0819 0xb0a465c3990f35 0x233e1d088cd874e)) (q (w 0xb2468c2870641 0x10c01848d3808e 0x235e43a809491ab 0x1c446cc12b03d9) (w 0x1364272829091b7 0xfc421e87fe8523 0x67c0d38470887b 0x237627184e50fff))) (q (q (w 0x21ba3fbc3fb0fed 0x1484460486f88aa 0x1e1629087849183 0x2042390c7210c59) (w 0x12243c548df868e 0x20261fa88088f17 0x1e0a3c3c3f50f0d 0x146443547838a42)) (q (w 0x22be28d88ae90d7 0x1d2244fc56b113d 0x14a4322474989f2 0x1d0628b87408c8b) (w 0x1cea017c213005d 0x1d943b8473b86da 0x1dc629088068ecb 0x1421eec4b507b9)))) (q (q (q (w 0x1444426405189e2 0xebe2b483ae896b 0x1cea403c45710e5 0x1374028473b8a42) (w 0x87401280a680a3 0xa1c1b9880e909b 0x203c20948738e4a 0x13c40cb48e189f2)) (q (w 0x2ee05d87ee832f 0x7841fe811b02fd 0x78610a820482ff 0xff4374887b0299) (w 0x145c218842d09d6 0x43c0cf8264829b 0x15120cfc8b90406 0x1052132c47b0736))) (q (q (w 0x126c2b147ef8906 0x238e239873490f7 0x12e2472c29b0681 0x1612473c4bf05a2) (w 0x13bc44f48e9851e 0x23b6166831c91d7 0xc82477c4c30a7d 0xb0a478c28900f2)) (q (w 0x5fa247c487091e 0x13140f9417f827e 0x11401641f389a6 0x7e426481f0805b) (w 0x19c408b861883e3 0x134e1cc854483f3 0x186645c8469007d 0x1b1a479c1190e71))))) (q (q (q (q (w 0x98c2b346c7835a 0x12460c6849091eb 0x107247bc47d0e71 0x139408748f984f6) (w 0x1e06290878091f7 0x7b247ec081040d 0x1a47fc1d30422 0x48c09a890185fe)) (q (w 0x104613c84109207 0x1df629081db0ef9 0x1ad43b8838500a1 0x13c414b83650dea) (w 0xa1c18e46f587fa 0x115417582b2920b 0x45c2648776920f 0xe8c18080ba8eef))) (q (q (w 0x231646284129213 0x13da485c3650ced 0x1d94461438b8716 0xc7a461c3f51112) (w 0x230a486c31b002e 0x2c18e48c388a6 0x3e0938171001e 0xaea487c2790639)) (q (w 0x7600e828505c6 0x8e01182851141 0xa161fa848b0e49 0xea4171c2fb1215) (w 0x4a41fa869e9143 0x105423988ee8d3f 0x1052094c4eb0252 0x1e9c2ed491188e6)))) (q (q (q (w 0x132442c446388c6 0x126c21745db8986 0x216608987888f4f 0x2442489c5110cd1) (w 0x8ec13549118222 0x19d64898674922b 0x17c433983050cc1 0x244e02d87c6860b)) (q (w 0x195a48bc68107d1 0x232c2da4305860a 0xf1c24f803e9233 0x246e3ea85610abe) (w 0x16fa366c4c90d99 0x1c74330491d8a06 0x248634e8664923f 0x1c920fcc1f903c9))) (q (q (w 0x130c22883f50d1a 0xe4c02c87b69247 0xb0a3dbc90b0642 0xd7c04d4925851a) (w 0x37c04d492781be 0xacc47888d28137 0x11441b28297056e 0x234e17d84f9050e)) (q (w 0x23c608884730f0d 0x1924494c1e511de 0x13e428284c9124e 0xa2418e492b8b72) (w 0x20be22a882e925b 0x249c497c69d0cd5 0x191a498c92b0992 0x132449589310d3a))))))) (q (q (q (q (q (q (w 0x132427c89288c8f 0x191e32385a69253 0x1c7432d49199232 0x191e26486471232) (w 0x113c25b82dd0549 0x3401649198936 0xa72016c19d0e32 0xaec159802d1142)) (q (w 0xdbc14382eb08b6 0x1f0c333402d8cb2 0x126c32f492b8532 0x132401689209263) (w 0xf92016c5070ad2 0xefc1b4893390a6 0x130c2b482eb005a 0x13244958920926b))) (q (q (w 0x176a49bc5070a0a 0x24e617d836309f2 0x1f542fe81c10585 0x158c42c85310a66) (w 0x193424d844d10d6 0x141449c865f0c46 0x7061df85690a12 0x24e643584db0bb5)) (q (w 0x1ad414d893b8936 0xefc28082fb06c6 0x24fe34e865c927b 0x24d449b81c1127a) (w 0x191c48e80970992 0x243c15141c19226 0x11343ba80590752 0xb9c1d383e48eeb)))) (q (q (q (w 0xa5c3ba863e921f 0x192428083630d6a 0x141c32183bf0a0a 0x1c4e0ed87128eeb) (w 0x31424d809d0fbd 0x187c3ba864100b6 0x24740e086490c86 0x142428385050c8e)) (q (w 0x15a41758932813b 0x25c261802d077e 0x191c04e835b0686 0xbec49d402d923a) (w 0xb4326864f0caa 0x141c2828647123a 0x2741b0835b0686 0x1f5448782c2805b))) (q (q (w 0x21ac2b185310a66 0x17bc1b185690936 0xefc28485df0a0a 0x2474283802d0bd2) (w 0x126c435409d8c8e 0x27438e85e68383 0xb3a016c4c9005a 0x53204ec1c905de)) (q (w 0x15ac14b849b08aa 0x10bc374810c829b 0xfd424d844f09ee 0x1eaa086c89f0ad6) (w 0x1bbc14780790726 0x77c0ee863d000e 0x24b231ec4f703b6 0xe94366872100b2))))) (q (q (q (q (w 0xd5c3b886730866 0xd9414b88d308aa 0x89c31685010dea 0x141c33482fb012e) (w 0xfd431e46418a06 0x1a74339463d89f2 0x132428086410c7a 0xbec04b82270c5a)) (q (w 0x18f628185070cd2 0x13240f288f10a7d 0x191e11386418986 0x112444182350c0d) (w 0x18f426d86470ce6 0x18f601685030cc2 0x1ba2086c2fb0219 0x126c37446478942))) (q (q (w 0x43449546498ad6 0x141401685011246 0x246a086c4f90a0e 0xbec485845b013a) (w 0x93c2b58561078a 0x44c11a8604813b 0xb0a37ac4c903d2 0x16449287ab075a)) (q (w 0x12641e2809d0dea 0x93c2b586e90ac2 0x1404086862b0cce 0x141c282802d012e) (w 0x27627c863d0a12 0xb2086c6490efd 0x1924016414d829a 0x112444188b48deb)))) (q (q (q (w 0x142401686f50c52 0x13240fc809d0c7a 0x27604e850503c6 0x27432f86490c45) (w 0x18f42848505005a 0x104c24482c2813b 0x16439446f58872 0x13b426d869b0dde)) (q (w 0x15ac0e589188e43 0xb437a87210c62 0x249429a84db09d6 0x248c1af85310a66) (w 0x1bd439086368deb 0x14c429989250a6a 0x18ea37ac63d013a 0x141449286f50e42))) (q (q (w 0x27429985310a6a 0x132449046f58c7a 0x194a0a6c14d0a0e 0x12f2394c44d0892) (w 0x11cc15381bf05ba 0x126c29f82790c06 0x194c39087730ad6 0x1ca429a84c30c72)) (q (w 0x1a76264869c8ee3 0xb41af814d0ee2 0x18f404e84c9125e 0x1a74338414d8dea) (w 0x53628286f5029a 0x14d40a688250c65 0x244c016863d013a 0x16c26382bc813b)))))) (q (q (q (q (q (w 0x225c25082c2829b 0x1dfc333824f0dd2 0x15b428385050a02 0x23c214820a857b) (w 0xb44166803f0dfe 0x9e448342d185ce 0xd6c189829706d2 0xc16330830500b6)) (q (w 0xfb2189c10d0ccd 0xd8c3c6436986d2 0xa3c42383208853 0x77c0ee844f000e) (w 0x13e417d836309ee 0x89c1fa862d0a02 0x18f628185070cd2 0xbb4374c14b007d))) (q (q (w 0x120c46242ed8eda 0xbb432b844d089e 0xb741e083b90586 0xfd431683ef07d2) (w 0x140c2838669044e 0x18f4489866085db 0xbb237ac503013a 0x22841d484290fda)) (q (w 0x136c2b7809701f2 0x140c283866906c6 0x140c26486f5123e 0xb7a176c09d005a) (w 0x233237ac3a706de 0x14c3f288330f26 0x94c12880910d46 0x1b642b6871b049e)))) (q (q (q (w 0xe42029c363077e 0x1ba421b40918602 0xf0c2a982e70532 0x13ac1f483ef05be) (w 0x15b438d831285bf 0x14a189c5070a0a 0xbb2029c62305f6 0xc4e016809d0626)) (q (w 0xefc3518697007d 0x93c12982510efe 0xbb42b683130723 0x1962189c02d013a) (w 0x141c15e86e9874e 0x1c6c1278052857b 0x140418980c5057a 0xbb42b68267012e))) (q (q (w 0x14e284802d013a 0x249418d836f1255 0xb7c3c58378857b 0x25c28082bd01f2) (w 0x13ac016809d0ada 0x199c3bf84ed09b6 0x14cc29882c30a0a 0xaf628382ed00a6)) (q (w 0xb0c15e80c50dd1 0x141c04e802d04ce 0xbb402985330a62 0xd8c492884e857b) (w 0xb4435183ea85bf 0x197c31182c3094a 0xb7c2b683bf0ac6 0xc4e34d863a85a3))))) (q (q (q (q (w 0x1404168805b0936 0x136c27785090a0a 0x14c29985310a6a 0x15b415e83bf0ac6) (w 0xb6c016809d05da 0x14c2998531013a 0x3141f542bd85da 0x1a8c21482e70c46)) (q (w 0x9443bf82c3007e 0xaf42ab824f04a6 0x142402985310a66 0xb413382ed0ada) (w 0x200418e4053813a 0x13240f484c500b2 0x19a41b18449022e 0x2720f4c5030a0e))) (q (q (w 0x112408b8227060a 0x141c33480530ce6 0xea40f442bd8a06 0x2742818673057a) (w 0x14c432341e980a6 0xf740a583ae857b 0x126c3a0873f0ec2 0xa6408684db09da)) (q (w 0x1b3402c80f90dea 0x199c33282bd0586 0x15b428088970efe 0x1f92086c5070a0a) (w 0xb46086836301f2 0x141c33287770cb1 0xb9e1df887a85b7 0x15b402982d105b6)))) (q (q (q (w 0xbb604e802d03d2 0xb6c38d85350626 0x7a428282d10ada 0xb6e016809d00a6) (w 0xb6c02d82ed0cbd 0x7a4029850505a2 0x15b41c8802d013a 0xb46016809d03d2)) (q (w 0x436283810d0cb1 0x158c29888cd1261 0x225c08683bf0e36 0x314282856d0a02) (w 0x12842ae410d84ce 0xefc1d088cd0a62 0x93c3bf862b0c46 0x141428480c5021a))) (q (q (w 0x14c0f4856d05a2 0xb41338501013a 0x14c0a685ea80a7 0xb5416684bc813b) (w 0x1784161873d0e42 0x158c29a8533078e 0x15ac24d8649057a 0x14142f7809d0bce)) (q (w 0x177c12785070bd2 0x14c2f8802d0a12 0x15b4173409d8a06 0x17a42ef824f013a) (w 0x141428385090bde 0x140c01680530be2 0x249429c8188805b 0x222408784190342))))))))) (q (q (q (q (q (q (q (q (w 0x11bc0468129000e 0x1d7c35f84f7085e 0x18b4016814508a6 0x140411383f509f2) (w 0x140c283866905f6 0x27648a820a80a7 0x1062086c30309ed 0xb1c1504129924a)) (q (w 0x6863528604829b 0x22c418f82a90645 0x10bc14c84dd09e2 0x126c02c886d0862) (w 0x1dfc0a287c708ae 0x7a648e802d0a02 0xff400380230585 0xcdc21987f7078a))) (q (q (w 0xd941ab829708b2 0x272011c14505f6 0x140406f85db0666 0x1024151409d85f6) (w 0x111c0f2853f01bf 0xfd404e86510cd6 0x10c43f584dd09e6 0x14040a28023085e)) (q (w 0x7a404b84c30992 0x247424d802d08ae 0x35c458870e8047 0xd9443782970f3e) (w 0x8c2d6409d85f6 0xa1c3db40238a12 0x35e27c82fb06ca 0x8e28280230b79)))) (q (q (q (w 0xaa622983f50f4d 0x1afa011c0230b61 0x192215ec145115a 0x93c109820309de) (w 0xf1416142d1828a 0xb428082d085ab 0x794488853e85a3 0x157216dc4c30992)) (q (w 0x239c241868305aa 0x15ac0e2849b0bf2 0x220a16ac50108a6 0x27445a8621088e) (w 0xb5431484570936 0xb404b850105a2 0x14240f48023123a 0x14142838666813b))) (q (q (w 0x117401780e483d3 0x25c06b81c50fce 0x18ac10981e9123a 0x141401680230a12) (w 0x8d40d040d7813a 0x27428280d70ce2 0x16d2011c4c90046 0x142011c0231226)) (q (w 0xfec1fe82c3074e 0xa5c39984330eaa 0x23ba04ec36308b2 0x19cc22381e501be) (w 0xea416f40d78992 0x11bc3dd83b901bf 0x18f427c8053085e 0x1fb406b845307ea))))) (q (q (q (q (w 0xd8c17d809d0cae 0x51401180970a02 0x140c2838669005a 0x14e28184c9123e) (w 0x21a4344872f007d 0x1674435409d85d6 0x13ac2b4809c81af 0x126c22c8501085e)) (q (w 0x115c24d8430813b 0x27604e81a18532 0x207c1fd88cf00a1 0x140422b8363085e) (w 0x126c011802d028a 0xefc1b182fb0db2 0xb40a28023013a 0x1cdc217405180a6))) (q (q (w 0x1c7432c409d886e 0x35a168c5070992 0xd6c2c740d788ae 0x8c06b82d085ab) (w 0x51424d8501005a 0x1460298051005a 0x1ad417d842b1271 0x1dfc1df850106c6)) (q (w 0x35e24d80d680a7 0xb4280877f00a6 0x14e028862d0046 0x14c284871d0c45) (w 0x197a028c4c900a2 0xe8416740538e3a 0x1184175874d07ca 0xcec14d808f0ad2)))) (q (q (q (w 0x14041b182fb0d6a 0x89c0f483bf005a 0x1414284862b0046 0x144282805300a2) (w 0x143433340238992 0x103a016c6750a16 0x146262827b0896 0x1d92029c4670929)) (q (w 0x12405342d188a6 0x80410382bd10aa 0xb7e00f8217028a 0x131c13d8353061d) (w 0xbb607780b085cf 0xbb2182c027007d 0x1e4c49242ed804e 0xc4e09e8700861f))) (q (q (w 0xb9a18dc7d50d71 0x52421942e78732 0xd4e02684b88667 0x246c17580fd07d9) (w 0xce414d833b09da 0xe46044836b077e 0xfc27984a50139 0x19f21eec1450636)) (q (w 0x130c41844298e9a 0x2c404387f08897 0x10ac47a446f8156 0x6ee0dd81710462) (w 0x3bc0dd833502c9 0x23b20b2c039004a 0x1bc0b282f3075a 0x136026803e82cb)))))) (q (q (q (q (q (w 0x6ee29983c50ab9 0xcc62ae83310859 0xa9a123c089048d 0x45c02842a785ba) (w 0x3ec074803e80a3 0xa3c099841a81d3 0x10ae0a282088267 0x1d12262c0850df5)) (q (w 0x51410044c7851e 0x1afc103458f842e 0x1e1444682068b3b 0x191e27c82da8c7b) (w 0x140c323844b0cc1 0x1672323c44f07ea 0x85c0a2859d85be 0x199e48680068c93))) (q (q (w 0x19d617d83d70d2a 0x12e40a5804d096d 0xb0c24b886d0906 0xf041dc8675106e) (w 0x22417d84f90676 0xc34151404d889e 0x13241ac81e70a82 0x21b406f46758986)) (q (w 0x13419d81490772 0x19d433082fb09f2 0x191c337864b089a 0x140422786490be2) (w 0x141c334862d0112 0x13628180230bb2 0x19ca06fc4c903c9 0x19d6281864b8d3a)))) (q (q (q (w 0x85c0a284570b39 0x22428086750be2 0x176428386690c5a 0x192a2cec5030046) (w 0x18f2026c503009a 0x51416fc45705be 0x19ba31ec089042e 0xd9c1b586610896)) (q (w 0x140431e85f1009a 0x19a401185d90c5a 0x19ba026c5030a0e 0x3cc2ce85030c8e) (w 0x140c01185d9009a 0x167601185a4809b 0x24aa2ecc7d101bd 0x141c28286591246))) (q (q (w 0x13e4263462d809a 0x13e417d85da898f 0x191e15384ba8c7b 0x11cc3d081b304f2) (w 0x1a9c29f81110bfa 0xd7424d844f03ca 0xcec32683c7089a 0x22432084df0e76)) (q (w 0x18b431e86230cb6 0x142426184c90a02 0x198a316c59d009a 0xb0a31ec5070896) (w 0xf1c003803f003a 0x1fdc180814b0292 0xd5c228876d0f7e 0x7604482970e76))))) (q (q (q (q (w 0x11cc1e381b30c8d 0x14fc19d8601061a 0xb6c26f86a70a82 0x11340f3849b089e) (w 0x74225833f0ca2 0x130c26485010112 0x18f41fa859d009a 0x112c313401d8c5a)) (q (w 0x763168509003a 0x13240f281170b75 0xd5e264893e867f 0x1c5a00ec01d067d) (w 0xaac003808100be 0x121c40f84170516 0xaae22884a10fee 0xaac35d80f30e19))) (q (q (w 0x44c2ff892b0efe 0x13428280df0222 0x141c26489210a0e 0x1b6427681c081bf) (w 0x13406f83bf0112 0x14242ce801d0b5a 0x19641b9892a803b 0x8c2e885050c7a)) (q (w 0x2484026801d0a0e 0x199206fc5070992 0x196432780511256 0x174406f837106ea) (w 0x13428385050046 0x8c2ec40df803a 0x14432842ab82a6 0x19ac1b3836d0cb6)))) (q (q (q (w 0xdf2028c0230ba6 0x740268929105e 0x16d219fc3f501be 0xcfc06f83670896) (w 0x188a19fc5b9003a 0x112c1ab437d8896 0xcfc02882ab06ce 0x18ba028c0df003a)) (q (w 0xdac2d242ab8bda 0x8c00e80df00a2 0x11643bc86f6803b 0xb4435f40518056) (w 0x37e27084f3028a 0x2241b3884b000d 0x1c00f842885a3 0xf143a9433f83ba))) (q (q (w 0x1fdc15c82cd0586 0xa5c01584590d92 0x94214435786da 0x14042c7808507ba) (w 0x742f48217009a 0xf1601185070ba2 0x96431a80510341 0x8c2e8804d078a)) (q (w 0x141c00e85e9028a 0x68600e85a680a3 0xaa602685010551 0xcd62b383350415) (w 0x44423980090325 0x71c0f2853f0316 0x1f542e1825904be 0x13cc2238883066a))))))) (q (q (q (q (q (q (w 0x207c21785cd09d6 0x115c43684350862 0x140415485d50936 0x13401184c30992) (w 0x260d0814500a2 0x1e141038261067d 0x2404482170b1e 0x514028804d0a02)) (q (w 0x13e41be40098342 0xfd4229850905b6 0x24313801d0bbe 0x59425d40518a12) (w 0x44423987af085e 0x14fc26e84db0286 0x115c0de85db03ca 0x17d41b382fb0936))) (q (q (w 0x111c17388830c46 0xd5c31084c30992 0x8c2e3801d0bbe 0x189c280804d0efe) (w 0x18a20b2c5090012 0x1424004816500a2 0xcc400a846e82cb 0x121412881770272)) (q (w 0xbcc023853107f6 0x12fc0dd82c304ee 0x115c2fc88e70096 0x1442b5849b038a) (w 0x177c1ab8165043a 0x1404004877f0b8e 0x134284802303c6 0x1d6c01f404b803a)))) (q (q (q (w 0x1a242b184ed0346 0x115c2b481c101ae 0x177c1b583bf0936 0x12c004877f0b8e) (w 0x8c280804d003a 0x1bc19040098a12 0x21fc27c829b050e 0x175c0f4836705f6)) (q (w 0x1424004862b0046 0x20c432f401d8a0a 0x2428284c3003a 0x78c26485ef03f2) (w 0x1a00ec5050012 0x2b403986bf0e0e 0xa6c015804b8daa 0x85c044836710fe))) (q (q (w 0x134225865e809b 0x175c284862b003a 0x2428081e90046 0x15a41c8401d8a0a) (w 0x175c0f485090c56 0x19b411385010046 0x260048505003a 0x76034807d000d)) (q (w 0x67a011c3fd0665 0x5140e983fd023a 0x4ac169404d841e 0x82a028c4fd03da) (w 0x35e28f814b04aa 0x17c09cc06b000d 0x62e24a854a82cb 0x10a20cfc81d0bcd))))) (q (q (q (q (w 0x13cc10388b9014a 0x51428f84570866 0x3401841a1842e 0xe406780a70347) (w 0x71e28f88948377 0x8fc3f183d10f69 0x89e3e685b683f3 0x272154c3b30e61)) (q (w 0x8ec249820309e6 0x51428f87150a96 0xa640d0409d8766 0xecc45d809c8343) (w 0x147c04482de813b 0x153216dc217028a 0x1fe430342df8a4a 0x7b2173c5f1046e))) (q (q (w 0xecc46f41bb8376 0x18403880068663 0xcd63fc85fe8667 0x17f219fc81d0b7d) (w 0xcfc2da43578462 0xecc197433f86ce 0xcfc1a185b706fb 0x2074308433f8b7e)) (q (w 0xcfe19f85b88723 0x17821e2c3d104d5 0x200c3ac43c7845e 0xff62c081ae87bb) (w 0x29a214c7050401 0x18d221ac02501de 0x1146266852d0656 0x8fc237c32f0c69)))) (q (q (q (w 0x16da228c4510a9e 0x17fa228c4510766 0x38c01f44878462 0x7c0358435014e) (w 0x12ba261c007092b 0x13ec0f644af8882 0x152421344c9825a 0x82c447803089bb)) (q (w 0xe407183cb0152 0x1eb419c84f5007a 0x224290829b0f06 0x38e3f1860a8153) (w 0xce60d6811302a9 0x8c422188590b51 0x140611885a88797 0x13e4468454f90b2))) (q (q (w 0x16ac1e585a68acf 0x7e42d743cb8422 0xf2e1e581f98f8a 0x21ca2c0c06f0b69) (w 0xf2c2d8458f88b6 0x2ac02186e28797 0x10e2908089015a 0x2b42cec0210d7d)) (q (w 0x2a604480a90086 0xd5405482a90b6d 0x2a62da841f067e 0x2a2154c81d0b69) (w 0x20742c040a98796 0x184a054c0a90b03 0xdf4221854f8a9e 0x174619f81db0086)))))) (q (q (q (q (q (w 0x10c2e8834b0a9d 0x8bc221833f03b6 0xaca1e5c3cb0b4e 0x20aa2a7c28708b6) (w 0x1bc1e545d18476 0x2a62d881f90152 0x10c056859d0535 0xf2e290808910a2)) (q (w 0x103a054c0a90b71 0x118c394840f905a 0xc7c27c82310c06 0x1b1417d8279052e) (w 0x1f141c98357063a 0x2242de8339103a 0x2a42db833f0a42 0xd5e11885f28153))) (q (q (w 0xcba054c0a90b55 0x8bc05483b30696 0x118e1ae85b28153 0x1a054c0a903f1) (w 0x2a42d341f98246 0x2a62dc85b10b02 0x1606040805f0159 0x2241e586eb0271)) (q (w 0x1c240034139842e 0xa1c22f82b68b3b 0x1d0c2ce45d38056 0x167601584610e9a) (w 0x85c1e5805f0271 0x114c44486f68273 0x175603980068797 0x2a419f85210271)))) (q (q (q (w 0x175e40e86588273 0x1afc37145d986fa 0x2b40558435003e 0x11422edc06f042e) (w 0x3bc228c03f08d2 0x21403782170162 0x9422845ed8bb6 0x17642ed80850bda)) (q (w 0x4e40548217067e 0x176609c85d888a3 0x176403786c1063d 0xcfc22884d909ce) (w 0x160443a859c88a3 0x19e433d806f0056 0x2a410b833f08a2 0x175a09cc139053a))) (q (q (w 0x114610b8679013a 0x18d204ec09d0b6d 0xfc06e84690fc6 0x19ec01582ed0162) (w 0x176c042809d0696 0x114428f821700de 0x2a419f813905b6 0x2b204ec5b90b62)) (q (w 0x7b2054c0610102 0xa2c003413980da 0xadc14a82170626 0x1a145c2170152) (w 0x13f40f688db023a 0x2404169429580ea 0x7b408e812d056f 0xac00f807509fa))))) (q (q (q (q (w 0xb6c054829485b7 0x1a054c1d3042e 0x2742df42db8102 0x9b60d5826c813b) (w 0xbb616980190641 0xc4e120823f0c39 0x1be219fc13503f1 0x1146219842d0206)) (q (w 0x109a009c0130525 0xf143de44278886 0xf1629282410f8a 0x1752234c1d7000d) (w 0x4643ce458180c6 0x7b409680508b3b 0x1d414a82ff00a3 0x2741e285ac852b))) (q (q (w 0xf1627e88b2813b 0x7b204ec09d0b61 0x5c22eac1d900c2 0x7b209fc11b027e) (w 0x2742dc417189e6 0x175e03986d0813b 0xa1c0ce89030641 0x27604e85be8bb3)) (q (w 0x12022edc81d0b71 0x12ea2f6c1170226 0x11ec29e45f188b6 0xc0c046833a8be7) (w 0x180609187228bf3 0x2e00580171075 0x137200bc51f0f1d 0x13761a384af0882)))) (q (q (q (w 0xbde17b83450651 0xa741a2c4610da5 0x194c37986b08c07 0x10c37583328c53) (w 0x74c1b585210112 0x1bcc11b86048667 0xac1a246058ce2 0xccc32a829d06ea)) (q (w 0x94058462b8bb6 0x2b4044829c8c5b 0xd161ba802b068a 0x5ba0d0c36b0341) (w 0x226401f463d827a 0x15a320c4610e9a 0x5ba05ac08b016a 0x11843a686410282))) (q (q (w 0x191e18681ea8c83 0x1dba325c22d0be9 0xe742f946518a42 0x196e3e683b48be7) (w 0x1cc20d8c1b1007d 0xfa2a4c3470a92 0xb5c009465f811e 0x8e28f80228027)) (q (w 0x35a16bc51b0e25 0x13ec30040d783b6 0x17e629085f88c03 0x2132331c0090eb9) (w 0x113c142466d81f6 0x19be227869e850b 0xc52123c215048d 0xd94174431589f2)))))))) (q (q (q (q (q (q (q (w 0x19c628888be85d3 0xbda33ac3731091 0x77c05a42f78a22 0x19e600487a4816b) (w 0x4c2215c51f0855 0x114c324413182a6 0x19ee28d891a8c93 0x132168c2fb05a1)) (q (w 0x86c14a404d8a3e 0x176627c85d8852b 0x682199c2110665 0x13f402841a186ea) (w 0x2a6054828a80a3 0xc420ddc0d50375 0x1484123428b86aa 0xc4628d831a848f))) (q (q (w 0x192218dc1db0c31 0x13f414a46198a3e 0x192622386e4852b 0x109a054c02b0151) (w 0x147c45244278a26 0x83c00b4513841e 0x147c0a2820a8d07 0x15c27386e28417)) (q (w 0x1a5611785c88d13 0x140c22187fd0b75 0x17dc08887888d3b 0x8fc036823703da) (w 0x1fe42d4469f83a6 0x13ec117869f046e 0x2a234ec4430d3a 0xd141ba84610016)))) (q (q (q (w 0x18a41ac82268017 0x10ec32940a98a06 0x2c05443458882 0x107c2d38333053a) (w 0x4e2005c69d0bb6 0x2c27d85a7025a 0x2e2d2869d03a6 0x2082054c1ad02a9)) (q (w 0x2a20aac5bb0de6 0x1b42d481ed0222 0x55427d85bd01ea 0x7b2054c5a503a6) (w 0x17ba0aac071026a 0x132430243338c56 0x13260e985ef00da 0x51440380250635))) (q (q (w 0x8941e3851f0342 0x13416d422580da 0x6842898807003e 0x1b42ed81d30b4e) (w 0xb4a026c2670a8e 0x2da0d0c02b003e 0x5c30140b7810a 0xdd410b802b0efa)) (q (w 0xc6e00c800685b7 0x113c3c384130046 0x1cc18e43c787ea 0x175c40b4073851e) (w 0xa1c22f85d78dda 0x180e1fb87ee8bdf 0xbe61c082f90651 0x13da302c5391249))))) (q (q (q (q (w 0x122420945398a72 0x11fc23c85908c53 0x2194165839e8c57 0x14a34ec7350f8a) (w 0x1cd43e282cb0702 0xd5e117835680a7 0xe5c34fc39d0901 0x1a9623384808d47)) (q (w 0x1782358c22f0c69 0x8b42fe46c58d06 0x195443885e4845b 0x76c21d8449088e) (w 0x172411885c28cab 0x17ea2e1c6f3047e 0x19543fe46c98462 0x1f3232ac5030476))) (q (q (w 0x19540c583b5068e 0x17cc1cb85a30b2a 0xf3c29288850f8a 0x45c20743b58a06) (w 0x170c1da85ae881f 0x17d21dac5b5047e 0x17ce18982318462 0x16ec12086f3076a)) (q (w 0xccc11786c4876b 0x74c108800b0152 0x192a199c23f0476 0x90419983130de6) (w 0x11f41164333853e 0x8fc19986330a7e 0x8b629283b50b86 0x103a16dc1db05b5)))) (q (q (q (w 0x1c0a199c1170c8e 0x15242f08635042e 0x140c2a587c50666 0x6f43d845498a4a) (w 0x18ec2f08145042e 0x152421c843b0892 0x182c079857f0762 0x1bcc11f85010bee)) (q (w 0xc4c37982308a93 0x170c2da82410a92 0x2a2116c22d076a 0x16ea054c2110016) (w 0x176c2e7422d845a 0x140c2a38267013a 0xed4360822c876b 0x2c11284c8845b))) (q (q (w 0x16941da82110152 0xccc3e242258b56 0x15ec07043338892 0x6be134826b035e) (w 0x894199c3330de6 0x89611683b5079e 0x2c108804d0991 0xccc2d582110152)) (q (w 0x8b41da83cf044a 0x12fa005c5bb0b4a 0xe4c05d404d88c2 0x2e00585ac8153) (w 0x16d4005822d03e1 0x16cc26e85bc8017 0x1df416d80170b6e 0x16b42d781db042e)))))) (q (q (q (q (q (w 0x8fc120823b0a06 0x1afa05dc3b50b4a 0x168c2bc4225803e 0xe74135886501c2) (w 0xed41e787c5072e 0xf3c0d7422d8176 0x8b405d8153076a 0x15f407087948177)) (q (w 0xed41e7862b0b4e 0x1cd43e283970176 0x38622181588177 0x65a0d7c5030f99) (w 0xec419d87fb0506 0x11cc23284670a96 0x2242908481032f 0x8c42818403045b))) (q (q (w 0x9041ba8525090e 0xc4c11686348507 0xe7439a81af0506 0x149420187c5072e) (w 0x2c281845b06ea 0x8fc05d85a5076a 0xe5c1ce8282845b 0xa0e22d87350f8a)) (q (w 0x14fc0cb86a30f89 0xc4c31a80890a42 0x100c11683470506 0x140c22d83750a4a) (w 0x2ec2d283b50016 0x3742bf4197847e 0xe4c3da826b0762 0x1cd2116c5030f8a)))) (q (q (q (w 0x2c201854d0d4a 0xe741cb85250a06 0x65c11642838f8a 0x18c20cbc3b50b4a) (w 0x35c01f422d8d92 0x1f641f3829b05e2 0x3cc044836b016e 0xec4352854a816f)) (q (w 0x14942438403016e 0x137c3c340b78a06 0x1f6419d88450536 0x119c2a583b10bf2) (w 0x12041b580890a42 0x100c05b85f70c6a 0x140c292823f0476 0x1cd40d785f308e6))) (q (q (w 0x1f141c98397073a 0x65c2d2800b076a 0x8b205bc2410176 0x65c11f80b706b2) (w 0x2de05d82830176 0x190205dc2eb0be1 0x16c2d540d7841e 0x8bc1ad81978132)) (q (w 0x6bc11f85ae835f 0xa6c19b82268507 0x10543c383e109e2 0x4b446484b90976) (w 0x6ac05d84fb08ba 0x16ec2d385030bb6 0x119c09883fd0de6 0xe7423983b10926))))) (q (q (q (q (w 0x1ed42a68393072e 0x25c29287c50e6a 0x37413481af060e 0x140c1ad828304d6) (w 0x1c6a05dc35b032e 0xb242b941978ad2 0x15042a2841d0a4e 0x146c31241af8c8a)) (q (w 0xa0e2b4886b0abe 0x89a16dc47f0a89 0xed619383338a0e 0x89a0cbc23b032d) (w 0x65e1ad81970efe 0x189a1fec22f0b5d 0xff4232c23d0b36 0x6bc2c14197832e))) (q (q (w 0xe641ad80bb048a 0x89a233c637048b 0x1c6c2af849b03d2 0x7a628d835b0ad2) (w 0x14ac2a083990b71 0x65c1fe81e9044f 0x2ec2df41978476 0x23920cbc19703d3)) (q (w 0xefc27184ed0e16 0x1a041d586968903 0xfac24f8680890f 0xb941d584c98ac6) (w 0x13b62b483bf09bb 0x18d428a83b109b9 0x15a430e868509da 0x14cc27682c28a2b)))) (q (q (q (w 0x8f42d645498a62 0x65c117823b0a2a 0x152e1d888de8a2b 0xbc429188530991) (w 0x127c24d84810cbe 0x12062b483bf0ac6 0xf0c2a9874d075d 0x13262b484c8875f)) (q (w 0x13241758379122d 0x14fc1c98473075e 0x25c10788af0a82 0x15a42778523060e) (w 0x132634684bc875f 0x14fc239826d0979 0x237c2f4813101ba 0xeac26e83b10aa6))) (q (q (w 0x15a42918307012e 0xb0c24082e5075e 0x8ec2988533045e 0x18da136c515032e) (w 0x8bc23285231062 0x8bc2334197832e 0x89c136819703de 0x189a0cbc1e904da)) (q (w 0xb0a113c6091196 0x139c24c81af0152 0x15842b1859709ba 0x184c46f83b1076e) (w 0x182c29a85690e36 0x2ec11e868f0c8a 0xf3c1ad81970476 0x1a3c2d540a98b5a))))))) (q (q (q (q (q (q (w 0x2a60cb80a9044e 0x158430983b11021 0x146c11d85690e36 0x6be1ad81970152) (w 0x13b426e854b0c25 0x14cc29882c30ad2 0x6be0cb823b035e 0x20a2136c3490f99)) (q (w 0x91202dc1af00b6 0x16c30a80a903de 0x16c30a859b032e 0x232c2dc40a9832e) (w 0x7a402d80a9032f 0x2a6111820480b7 0x1a5c1d184870f9d 0xeac40941af8d02))) (q (q (w 0x157424c82c303d3 0x91602d86988447 0x7a435d80910585 0xd2602d826a8123) (w 0x7a417280490979 0x126161853f08e6 0x4c21dbc05b03e1 0x148c2a0446590a6)) (q (w 0x1a5c1c983a30446 0x97c28d87d50d02 0x119e2a4871a8447 0x98c34080d30121) (w 0x99c4358499093e 0x122048c467077e 0x148c29985310aaa 0x15a41df84670122)))) (q (q (q (w 0x9141db86268093 0x24402485b68123 0x2461ad83b5045e 0x98e244845b096d) (w 0xefc11185490ac1 0x18dc35883b78ad2 0x119e11782450a36 0x1c6c26e85310585)) (q (w 0x15a428d8897077e 0x13dc09684008903 0xf0c049805500ca 0xa0c2b082050932) (w 0x17a41d7820f0d06 0x146c0f780970902 0x132202ac56903a6 0x156c17885e90e9a))) (q (q (w 0x98411187d5077e 0x1da02ac56900aa 0x4b422e81ed0c02 0x14fc239847d0cd6) (w 0x83c40c82450a56 0x119c29580550bd6 0xd6c1da824503a6 0x19602d87f880ab)) (q (w 0x146c03283b71031 0x16c11b8335048a 0x2441ad8055076a 0x24243e7886a80ab) (w 0x7a402483bf0a6a 0x15a41df834901ba 0x184c34786248093 0x1943bf826c80cb))))) (q (q (q (q (w 0x1a3c11340498092 0x15402482450c2a 0x150434f853e8093 0x191426583f107e6) (w 0x1f542a4867a80cb 0x3741c986970ad2 0x15a402d826b0f36 0x9b203bc5b7077e)) (q (w 0x1de2d580770012 0x15a417583bf06d1 0x24e1ab860a8123 0x1da0f4c26d0b6d) (w 0x1852024c04900aa 0x1540248245032e 0xa601482b48093 0x1560e681cf0c39))) (q (q (w 0xd0406a81af007d 0x127c1df85690536 0x1dc3a7809080ef 0x1de2b4886b0e36) (w 0x1da048c2450b71 0x136c26c805b0382 0x126048804909be 0x141c0f4405b8b6e)) (q (w 0x2ec2df805b0092 0x11f408c840c8093 0x1634294885c80b7 0x24608f816e80ef) (w 0xcba05dc9250c51 0x6c40b740d58762 0x77c2c441979116 0x6c602485b4835f)))) (q (q (q (w 0x27607e80e90139 0x6720e0c47d0d0d 0x83c46c41e9867e 0x6b40ad422383a6) (w 0x89e0e085e082b7 0x8de08a844902ad 0x14ac29f847d0b75 0x98646b80ac848b)) (q (w 0x9b60e9820f0e3d 0x1532141c8a90835 0x149428187b500a6 0x12fa15ac23f00a7) (w 0x14dc302433585de 0xd2622281588683 0x135a1abc49b116d 0x141c309435b8a56))) (q (q (w 0x1d7c27443698012 0xb0a1d7c5ef08be 0x224444943b58502 0xc0c041833c876f) (w 0x115c15e80168107 0x6e097801a867b 0x12a1f9c3930f91 0xd9c10b85210112)) (q (w 0xfd43bd404b8056 0x10141c184d68803 0x103629f82cb073e 0x73c00486ef110a) (w 0x119e0e7871d0a56 0x1206015845902e5 0x1c92243c47d10ad 0x12405b44c988b6)))))) (q (q (q (q (q (w 0x74428481f4816f 0xf7410241f5847a 0x8440e980050102 0x1376030856487bb) (w 0x14f2274c47d10b5 0x1b5a276c529072a 0xdcc2eb450783b2 0xd9c18f4515850e)) (q (w 0x4f4048454985f6 0x152e00f88a28123 0x1d9c07488eb0621 0x7142b587e70a36) (w 0xdcc2e945538426 0x3a405186e08aab 0xcae1a6832a8147 0x16f22b2c483096d))) (q (q (w 0x19f42de444f889e 0xa6e20f829a8ae7 0xa72253c41f094d 0xfd42de429d883e) (w 0xfee1fd85bc87eb 0x16f224dc49b0b79 0x10cc2de442d885a 0x10be21785bc8867)) (q (w 0x16f2218c4310b79 0x107c0a84437886e 0x53e20f814e82a3 0x16f2085c41f0215) (w 0x147c2de445588aa 0x116622c85bc8a3f 0x16f2229c4530b79 0x14742de445788ae)))) (q (q (q (w 0x145e28b85bc8a3b 0x16f20a2c1450b79 0x12842de4497892e 0x129625285bc8943) (w 0x16f224ec49d0b79 0x5242de4297852e 0x52e0a585bc8293 0x16f20cec19d0b79)) (q (w 0x1c642de45798e8e 0x15f620f86ae8af7 0x16f20a1c1430b79 0x20242de457f903e) (w 0x162640d85bc8b07 0x16f22cbc7c30b79 0x21bc2de45c38f0e 0x3d607a85bc8ba7))) (q (q (w 0x16f22ebc73b0b79 0x230c2de417f82fe 0xa1614285bc8bb7 0x16f22f5c6190b79) (w 0x1bfc2de40238046 0xb620f802c8be3 0x16f22f9c66f0b79 0x37c2de42bd857a)) (q (w 0x17d636185bc81bf 0x16f2215c42b0b79 0xba42de41c7838e 0x114622885bc85d3) (w 0x16f21e5c3cb0b79 0x17642de413f827e 0x17de42185bc8bb3 0x16f200bc0170b79))))) (q (q (q (q (w 0x144c2de46018d06 0xf1e1e385bc8a27 0x16f2105c20b0b79 0x21dc2de46058eae) (w 0x7a60f485bc8c2b 0x16f219ec33d0b79 0x10042de44818902 0xd5e1ab85bc8803)) (q (w 0xa21eec41f07b9 0xcda014c46105de 0x8c430e42ef86ca 0xcde08a86488463) (w 0x107e17d851d09ed 0x80a2dec0750a91 0x51424042ad855a 0x85c00b4481842e))) (q (q (w 0x189e04282008c33 0x9ce10e82730792 0x9da2a9c24f0aa5 0x940bc462982f2) (w 0xa6c43f462b867a 0x11c3e9404b8096 0x5e438480e90082 0x4f42c982090496)) (q (w 0xdcc1d74041843a 0xebe22b84308413 0x10a218c49b0ab9 0x74c0aa404386ce) (w 0xa5c04141558422 0x7a403485d88b27 0x145c24d855e80d3 0x205c18a83228c6f)))) (q (q (q (w 0x1ec218ac4f9050e 0x18c190463b843a 0x4bc14e800705f6 0x13e42f78555023e) (w 0x5e419e4555850e 0x51410981c50ec6 0x17be23e88f2867b 0xa52320c165014d)) (q (w 0xdcc2ec429586ce 0x3ee07d862c8bb3 0x14a1adc1d106b5 0x83c0f6462d8482) (w 0xfd4264464783a6 0x119e23386908993 0x226a324c1df11f9 0x20416b464b88c2))) (q (q (w 0x15ca32ac21705af 0x28437045738c56 0x2182050c0e90282 0xdcc368462b89b2) (w 0xd84152465f850e 0x18ee0e2863a854b 0x16e2152c44d0549 0x3e42dc436f86de)) (q (w 0x15b62b685b881f3 0x16e21b8c3710b71 0x3dc2dc456f8ade 0x3ce07985b881ef) (w 0x16e21d4c3a90b71 0xeac2dc45698ad2 0xe9e1d385b88757 0x16e2172c2e50b71)))))))))) (q (q (q (w 0xefc2dc43d787ae 0xeee1dd85b8877f 0x16e21dec3bd0b71 0xf042dc43c38786) (w 0xf561ea85b88783 0x16e21ecc3d90b71 0xf842dc42eb85d6 0xbc617885b887c3)) (q (w 0x16e21f1c3e30b71 0xdd42dc43db87b6 0xdae1b585b886eb 0x16e21b1c3630b71) (w 0xe842dc40ff81fe 0xf7e1ef85b88743 0x16e21d1c3a30b71 0x3b42dc43b98772))) (w 0x1db 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,974901),(5,1026937271796375576),(7,4706063786954326470570747131904133),(9,125357748953229),(11,7010591510958326489190),(13,70126147015730145602445445),(14,117110136389781),(17,1044943977483362406),(20,905332389907341457),(22,139652338999399),(23,70125077104573321095487640),(32,74357498064845240215560345),(33,64987621946024667106189460),(36,5704785945),(37,7933059319032393703527),(38,9445804936813304217769),(40,4381527900321481439729077982666900),(41,8523661374),(42,102266795630643),(45,463926291855745069),(50,56631493304364),(52,8449581680389965389926),(57,8449599696438547390597),(59,217710416633932),(63,66195256380948201331654803),(65,9076770979995400216723),(72,70126146975197199670255779),(73,98959939239980),(77,53332220059673),(78,9371729704300569567350),(80,477900472504160116484951253145),(81,8006756223334684565657),(84,4989948188904125261088249311592598),(90,945856537733267603),(91,116556756066369),(93,604185469892033728732838142157),(98,121501739647029),(106,122603466063959),(107,7416415375880193605790),(109,9408708773487305965718),(111,8449437548707738624102),(112,6912606249),(113,6862999513176230756384),(114,12953436321),(116,106114550341785),(118,106113677910112),(121,10805780576),(122,125906229502054),(123,10805715040),(124,12953329760),(125,65289115531157677758644369),(127,106113677860960),(133,100067035111527),(134,75566940623001156840734867),(148,604185469892033728732838142116),(152,8117522257818525302825),(153,8707894651364685750405),(156,9002839869819446395033),(159,70124191570778093102628966),(161,134701919838310),(162,100616656707686),(164,100616522457190),(165,100617059360870),(166,3837341650480813154377),(167,783718705347706983),(168,819750800901554279),(170,9003042532902390931589),(173,468429890946179113),(178,10872889493),(184,9003033526252892094612),(188,106115691372688),(189,36876296268389996135145517),(191,842268249416818790),(197,314473646569893875051563532364),(203,70124486718683272657010846),(205,77379960363496781145694330),(206,1031441426146426982),(207,954855488502898728),(208,4949472509238775234862699766775945),(209,900812295524974729),(215,9076766462650938220691),(216,14227611673),(217,11879686302),(221,40545510826309376730891530528487579796),(224,6778478637),(227,828762947690086502),(229,15906676954),(240,74356059205296692592320662),(244,8449568162992671047782),(248,507959),(249,6644285495),(250,4362559543),(252,1031423831544316036),(256,855785096552431766),(260,69219342060636069860417682),(261,7010587004609315913830),(273,9002835366219214913669),(274,824257149442138249),(275,837761896446009384),(278,109955995090988),(280,100059450884140),(283,6778363945),(290,15301304365),(291,968380035307593881),(304,534854781291855219797137703048),(305,9445804948358646309065),(306,6778789965),(310,9003042532902391062676),(313,77680605177708426292412569),(321,604186074244222532060219474068),(322,1031441426146500710),(325,6510256148),(328,74659729681894429093560452),(330,64987622018081161632620697),(331,118210990497894),(333,13423403111),(334,14362927207),(338,43985364394009),(339,941309502631256132),(340,14228119649),(341,105557411708972),(342,4990064553454429348398346990993526),(343,119311374540937),(346,69825834000443),(347,604183655912936424538922713220),(350,70124486763724767159984230),(359,9445777922363506688176),(360,604179726793211598816805068946),(361,604183655912936430039030988932),(362,116561655046169),(363,9408681751889541537939),(365,6174646317),(367,69826908110910),(369,1031445275377049801),(370,14027432032),(371,9371761233344439263294),(372,7933059328928937877606),(373,14027399264),(374,604183655912936430039031128212),(375,74357129229059453252870342),(376,14026940512),(379,463922444504834121),(380,531475889428037719),(386,905319193217540233),(389,69825297129531),(391,619044377030187124733630783666),(392,9408663734191557648528),(393,837769594772398143),(394,70126147137343280607690900),(397,108312969625746),(398,990910679573102740),(402,65289853454972069885542553),(405,531476438915366985),(408,69825498636373),(409,117653650464853),(410,9445804950007443751057),(411,3984951630217771065385),(412,35737685041193),(414,905329640255856742),(415,125906229436562),(416,1130529414847176891),(418,125357748199527),(420,56629748170793),(425,9445804952208547651729),(427,9445881518896750977126),(429,531478637602889783),(433,119311441764448),(436,14362771575),(437,119311441272928),(439,119311307448416),(440,119311307055200),(442,119310501748832),(446,572022030372372567),(453,74357940935343790536409266),(456,954862085572665396),(463,3911142140323983687756),(464,121510733455456),(465,14832853088),(467,121510330736736),(468,14832803936),(469,14832738400),(471,1071965574308085862),(474,1053962173867958469),(475,534850550051423522048869318800),(476,122610245099616),(477,140202699612256),(478,122610244640864),(479,140202699579488),(480,122609976205408),(481,140202699120736),(482,7859263336088862007444),(483,73753182891128349166551142),(484,106114751733918),(485,69217755442460957411967078),(489,106115086327859),(490,122610379268192),(491,141302211256416),(492,122610378874976),(493,122610110832736),(494,74355690229874573739974759),(495,141302076547168),(496,141301808504928),(497,119311038685280),(505,14831493156),(506,15369789542),(509,15772442726),(510,1482810),(512,9003074083387744747622),(518,2474746157535036035953700465164325),(519,468429891147571241),(520,887268507200036900),(523,1062977070777794724),(525,8707894651364685938852),(526,50583441154116),(527,75566866754954021261688934),(529,1076425189107753058),(531,60480052191273),(532,57430765657765662059315344),(533,7121267468501817434214),(534,9076870068534930620518),(535,9076870068534930358374),(536,9445881521099733975142),(537,9076843043636752203878),(538,6789163011584847675537),(539,9076870065234516426854),(542,463926292661215268),(543,486445391383207977),(549,7986749525),(551,15638241382),(552,609136625364764877852272533606),(553,128108473950310),(554,15638012006),(555,15637749862),(556,128106594902118),(561,13422567513),(562,7822257244754672566313),(563,454916342882410521),(564,99517815996548),(565,74355948497810652570968233),(567,7896044197955873996858),(576,7416415369282788204646),(579,468429890140872740),(583,130307497607341),(584,1067481769849749549),(586,6789185538379278893189),(587,16040943718),(589,17114718310),(590,16040452198),(592,140203773485158),(594,140203772993638),(595,1144045712696524903),(599,4353895523840026140745),(602,495453140528332887),(609,55617007930408000696795282),(610,9408668240540568117401),(611,8449581680390569140357),(612,1062975420436652134),(617,7248552021),(622,55617340025843423485517960),(628,57181383196717),(630,7248552027),(640,1531948),(643,959366236768223379),(647,69823350890549),(649,6752323580378127450214),(650,8560320691627378376857),(651,17114783846),(654,16577650790),(655,16577388646),(668,74357940935341590908985522),(676,9003002018100078125204),(677,70126146975193350909665413),(679,8449581680390435315910),(681,1148524020133863577),(682,69218973125754595669385319),(689,1153061708313116862),(690,9445804951658792001744),(691,8449581680390569533588),(692,17249067104),(694,141304358510688),(695,17248559200),(697,58337460022480482969264230),(698,3252501),(699,3350805),(700,9039949540095163703398),(701,9445881498006969516134),(702,109962437927015),(703,1071984266945257574),(704,117108861247637),(705,9003074083390160969830),(706,990909029164671124),(707,3252549),(708,7121267469050499432550),(709,1004372544080232510),(710,217710416576588),(711,8707894644217054699668),(712,224307486343244),(713,74356907868123967842836582),(715,140203102093414),(716,486445941139071012),(717,6510256187),(718,55529028624429),(719,62870636635070970534658181),(720,8449410519962276364451),(721,216061149134924),(734,9003002018100078354585),(737,1099008066819752038),(744,122608365330550),(745,129207046316134),(746,9002839869818506780819),(747,7933045818130055766118),(748,69218862391235961693569126),(749,4949474980282080431359223655448678),(757,8449433037409784873062),(758,32947139699608022897991717),(759,56631627259949),(760,9003074085041038983270),(761,1099004214770999398),(762,9076870066881837711462),(763,1031433178601300070),(764,999917878961954963),(768,7010587006259187490918),(769,1099007517265797284),(770,1108014716520284262),(778,6752301057431114416230),(780,7010587004609315938406),(787,7010591510957521100953),(788,77378373727311667630702736),(789,1112507869512106132),(790,69825834000439),(795,1153061709118160998),(797,8560194579840548257945),(798,70124486763723117422739619),(800,6789131490235948122248),(802,745557),(803,9002835366219215044756),(804,9076626847212990832787),(805,7416419876731041906841),(808,7932928714643804045465),(810,9408681751338846199955),(813,105785363080279245311377493),(815,8449631219985866236036),(817,4161200181),(819,73752592536779443454361746),(822,7121204404911619604625),(824,56631627538505),(826,9002970490153102155909),(827,8449599696438547857609),(828,450613),(831,99517145063570),(835,884795),(836,3732416506929425325266455986593936),(837,102265856426024),(838,1941626),(840,3959857188),(841,468429893160771625),(842,99516003336216),(844,53330676531225),(845,3959857172),(846,572009935274672173),(848,11073396786),(851,29140413947945),(852,109964115378220),(853,1941725),(854,1049448671051579432),(857,9003002018649833939091),(858,9076798002144061595846),(859,117661167190105),(860,74355948493304303560368272),(862,75566055071195379099230367),(863,12282388612),(864,1810559),(867,571992890495311913),(869,9445804950007913652393),(871,7859114700806403817619),(872,69219378967641615043338372),(877,9003002020299303198868),(878,6862873371703391887384),(879,8560158545546373832840),(880,869295345141883030),(883,7010591510957722460310),(885,9076626847213192241302),(886,8560320698775009566884),(887,753723),(888,869294787197771817),(889,8523653165),(893,9408668240540568117398),(894,8560118012050081652872),(898,824251651749822608),(900,8560118009301034098824),(903,1022438076189417620),(904,6778748973),(910,46732801359897),(915,70124745022643749386526856),(917,753715),(918,8523309111),(922,1040492),(924,59380540940324),(926,12953460894),(929,8560248627436069265541),(932,8707921674611717644457),(933,1099007517265797316),(934,11879653534),(936,824254399589310608),(943,8560320698775009304709),(947,9445602264932320223377),(948,46732801245209),(949,59380608049188),(953,32439150157865),(956,11073445941),(960,7932955736791659724953),(962,968375087236694163),(965,1099004218328064201),(968,64875548598327),(970,35737148137504),(971,73752592523266994364391474),(972,47832917008434),(974,3691421732),(976,1044961020786090148),(977,74355948493304303560343689),(980,9445800448059164459184),(985,50581092016169),(986,69826907979838),(988,70125113957525223174881425),(992,9445602264933259878560),(994,1040476),(997,92365151182893),(998,64877092331605),(1001,62870636635070971071570060),(1003,1810491),(1004,8191327264457341984921),(1005,46733204037657),(1006,64986884076261718724296848),(1008,1417280),(1012,109961364119641),(1017,1130524467246309524),(1018,1153061708313116735),(1020,35738289020969),(1022,64878166204517),(1023,9224435015574619676847),(1026,75566940623001154357485715),(1029,571992890763747369),(1030,436884901003075609),(1031,1022435876964696212),(1034,12214779954),(1038,8523620437),(1040,1482796),(1041,57178967089193),(1043,531481937547296855),(1048,8188076117),(1050,963870387829194903),(1052,604183656060523895077528502472),(1054,102266796204086),(1055,73752334255334215747051668),(1056,9003002018649834152084),(1058,125905692565650),(1063,9003002018649968648388),(1067,486445941139087396),(1068,468410098931572777),(1069,59380608049220),(1071,794715),(1073,463918595274367001),(1074,876589),(1075,102266728611898),(1084,65288746528717261757423752),(1086,6778429485),(1087,968391031162069145),(1088,64382716314359581811826824),(1089,57181383073837),(1090,876645),(1091,1112484776747786402),(1096,7969822190145161576581),(1102,74356059178275094559613072),(1107,9003002016999425630355),(1109,70124486732196270763475077),(1111,9408668240540568248489),(1116,9076626847213796245663),(1118,217711490408545),(1120,999917328065290387),(1123,14295515285),(1125,53332018634777),(1130,900812295256481924),(1134,1112518866104737967),(1136,71335183677956398759051412),(1137,1941631),(1139,1153052362061488304),(1140,8449599694786998206597),(1145,486445391383273517),(1147,56631627194404),(1148,454914145805574217),(1149,9113493306615820222627),(1151,9002835366218879410324),(1152,117112149655684),(1153,1031441426817654949),(1154,8449599696438547783828),(1170,1053968221517553861),(1171,6510092313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e2075c0eb0b71 0x4042dc40e781ce 0x3f607e85b88203 0x16e21f7c3ef0b71) (w 0xfa42dc43e587ca 0xfae1f585b887d3 0x16e21f3c3e70b71 0xf3c17943ed87da)) (q (w 0xdee1e7837a85e7 0x15c21bbc3cf06ed 0xec04e43cf879e 0x98e1708262813b) (w 0x3ea170c36d0b25 0x118431d40fb843a 0xdf6286837c86db 0x1552194c5110651))) (q (q (w 0x8742b9450d86e6 0x28610e80a08aab 0xcaa05dc2bf0175 0x142c25742bf8a22) (w 0xdd407f83ee8657 0x1cf424e84be895f 0x3440808571807e 0x13022b9c3e507de)) (q (w 0xdbc034459385d6 0xb3e39e82ce80d3 0xa5c2e983b50565 0xee6175836f0772) (w 0x1752207c449081d 0x20f441845b9825a 0xe341c784f68ba7 0xe261c4838a871b)))) (q (q (q (w 0xa621c5c1450be9 0x17562fb81450f0a 0x17d60008005026d 0x53a31dc2e507dd) (w 0xf0c3fa466b8206 0x15a40d581b304d2 0x19ee2c3858c8cdf 0x145c218427d84fa)) (q (w 0x159624b85648863 0x19f60e9851f09ed 0xa5c17784550771 0xb0a177c2fb0a3a) (w 0x1d2c1dcc3a70742 0x19da28ec28705c6 0x4a233bc2fd0742 0x15c2094c4f90c06))) (q (q (w 0x15c62b7810101da 0xe2a340c6f30bf9 0x11842c9438b8a3e 0x1a0e1d183ea8b27) (w 0xf8e17883e30c51 0xae2342c2f107d9 0x40401f42b985d6 0x6cc25e40ed81da)) (q (w 0x1a5e28187b48d1f 0x51422b81bd02dd 0x10b234fc125041e 0xecc19546a38532) (w 0x74c262432b869a 0x13161dd84308767 0xb3620982cd096d 0xfa352c3ab0585))))) (q (q (q (q (w 0x2041e546af81ee 0x86c2dc43cb8bd6 0x2d401f45b989f6 0x2d6040805f086a) (w 0x5540b981b702a1 0x86c001801f0a96 0xaea001c12d09f6 0x180a0b9c46105d6)) (q (w 0x15bc1f142bb825a 0x5e423587dc87c7 0x117c37644358a42 0x17ae1b384c688d7) (w 0x1822086c1d90219 0x3fc13b46b18466 0xdcc05846bb8ade 0xfd420a46c38056))) (q (q (w 0x6d60da80e88d8b 0x90c364c22b0c15 0x1b360f882410c1a 0x904369c22f10cd) (w 0x19e436681f10486 0x1b5617584b68d9b 0xfaa36bc56f07d9 0xb941f546d98ae2)) (q (w 0x1b9617583ee8dc7 0x3ac01f46e986de 0x117c18a40eb81fa 0x2840128628862b) (w 0x155237ac21702da 0x7740b2442b8856 0x5b405081fb014e 0x7ee10b8225038a)))) (q (q (q (w 0x7c00382170169 0x1b9c37080a3014e 0x85c0fd820509ce 0x9c4373858104e2) (w 0xddc35d4225842e 0x9c43c08275044a 0x17ea112c1fb042e 0x155632986570de6)) (q (w 0x12cc3e98033000d 0x5dc0a0813d007e 0x20404280a502da 0x85c13a80a3044a) (w 0xce10b82750c96 0x209a112c32b0add 0xb43348657069a 0x896112842a805b))) (q (q (w 0x5f42fd86f30d59 0x54c1128007021e 0x204042803f005a 0x5e435c84e50402) (w 0xac00f80250622 0x9cc0b7843902da 0x10ac0fd82170ca2 0x1bcc22e8664844b)) (q (w 0x1c087817d0bfe 0x21401f802d044a 0x1ae410084e50102 0x7c012831102f2) (w 0x19440b684390056 0x10ac10b827302de 0x1d44055402d83f6 0x3ee074821701f6)))))) (q (q (q (q (q (w 0x3ec0b2c13d02c9 0xb6019802d0282 0xac01284350c9d 0x14144134033842e) (w 0xd34112c44103f7 0x2860da80a084e7 0x2140fe8767007d 0xf241378626836b)) (q (w 0xb410b86f504eb 0x50401681b48967 0x58c31441b58966 0x2840168217004a) (w 0x4f40da86410966 0xb610b80a10966 0x57c01281790401 0x1f4a050c02d042e))) (q (q (w 0x28405383e30186 0x70c37080e9042e 0x3a405341b582f2 0x1aa20e1c2170dc2) (w 0x194c2a986570de6 0x20403181c28967 0xb408f84b28b03 0x1c09784b28bf7)) (q (w 0xb432685810bf6 0x3fc1b880b08967 0x199437985fe8bf7 0xa6c43f832b0bff) (w 0x10ac016812f024e 0x19cc02d86068c53 0x4bc2a981270c52 0x186a314c42b005a)))) (q (q (q (w 0x17ec31486130656 0x85c09580150aa6 0xa6c43f84b3005a 0xcac215412b8856) (w 0x15bc34281788c53 0x17ea320c0ff0d76 0x17ee10b862900de 0x1c08d811f0bfd)) (q (w 0x21fc259802d0bf6 0x4ac2c0842b0536 0x19cc02d861a8bf7 0x47c08e85530c0e) (w 0x1c215802d0236 0x12cc2c0812b0bf6 0x2bc19581b480b7 0x36c32c80e90cc2))) (q (q (w 0x2043c286e10402 0x36e215821703be 0x19742a986f30cc1 0x1c08d811f0bfa) (w 0xf8c3e9412b805a 0x3fc35d80b102f2 0x22433086590656 0x5400881c30aa6)) (q (w 0x12cc02d80db0256 0x5840b4842b042e 0x1c2202dc461005a 0x1d0c43c80070792) (w 0x1b7c074821706e6 0x10ac025829d0b02 0x4ae2c0800681b7 0x1c220b0c24d0c4d))))) (q (q (q (q (w 0xb410b810304ea 0x5a613985548207 0x154c0b485ff0cd1 0x36c095812f024e) (w 0x40c016842b0096 0xa601483768097 0x167c0fe876707c2 0xf2401f829d02ea)) (q (w 0x70c07d80850112 0x85c00c80150022 0x1b7c074802d0856 0x70a00cc05b0096) (w 0x64003808100be 0x70a00cc05b0206 0xa435d404b82ca 0x46008859e8053))) (q (q (w 0x3ec02dc015000d 0x504025813d0102 0xfc14e8029005a 0x21404481fd0636) (w 0x4f40ae804b0102 0xb421582170282 0xbc2014c019060e 0x4600882b106ee)) (q (w 0x5e435d846106ed 0xc1c01680070022 0x5841e481750032 0x460518029042e) (w 0x13fc1f583890799 0x5e40ff87d3018e 0x1aec1f181b50ade 0x4241b6855306ee)))) (q (q (q (w 0xb4083811f023a 0x5841e48019060e 0x12e0518029042e 0xc1c1b683770369) (w 0x20401482010032 0x460258011042e 0xe140bc82f107dd 0x190435d856f079a)) (q (w 0x5841e480ff0aa6 0x12e0088029042e 0x2c202fc0590515 0x12c008805f01e2) (w 0x16a008c2170032 0x14843c281c30dd6 0x85c01480110112 0x340034011805a))) (q (q (w 0xb400880a10102 0x19743408660801b 0xa61a384b48033 0xa4019843d0cc9) (w 0x4140d484930222 0x29426c82ed0032 0x22bc0b5804109ce 0x47c0af8161007e)) (q (w 0x5e400681070236 0x27c0168167004a 0x4401580a10112 0x47c1a282170856) (w 0xb4008802b001a 0x180c0c4400d8856 0x22e410084d904ae 0x6543a681bd010a))))))) (q (q (q (q (q (q (w 0x4f408f85a10122 0x15a008c21703ba 0x34c273829100c6 0x85c3a681631172) (w 0x6604081df003e 0x5ba014c0b70c99 0x85c00c80d30e0a 0x2f40944019804a)) (q (w 0x643d1842909ca 0x9410b80630d9e 0x18fc014808103be 0x77c1888657001a) (w 0x9400f8011000e 0x73c29682288033 0x34c01f82550c62 0xa403186cf0166))) (q (q (w 0x640af82010476 0x20430783110cae 0x9400385b903be 0x3431f8217003e) (w 0x195404e40198022 0x504348803f0c62 0x1d340bb81750222 0x18c36780a70196)) (q (w 0x10e400c8505042e 0x16e4307808103be 0xb6220843b0ca6 0x18c43a6877902ed) (w 0xa432b82d70df6 0x77c040860f005a 0x64006863f0b72 0x10ec32982170872)))) (q (q (q (w 0x21424a40198882 0x1c2a5874d036e 0x10ec32980110032 0x4610b84390882) (w 0x88a00cc01f1155 0x50405a402989fa 0x77c10b86510606 0xce27e8646805b)) (q (w 0x130a020c00d0b61 0x50429081af0dd6 0x16dc04482170402 0x36414d87d88097) (w 0x19440a08145007e 0x224401580250d7e 0x16dc0448217015e 0x9ac02040258096))) (q (q (w 0x12c01280dd0476 0x16e0e98512804b 0x5b4097800b0b7d 0x25c0a0825f0332) (w 0xd9c0258041042e 0x12542db801f004a 0x1c2db8089042e 0x22429082170dd6)) (q (w 0xb42db40258b6e 0xdd415c4025804a 0x32c344402d8056 0x34c10040418072) (w 0xf4273888700ae 0x2dc2da4005800a 0x81411d82e700bf 0x2ac0188373000a))))) (q (q (q (q (w 0x40308041014e 0xecc042803903a6 0xecc2df40058422 0x19ac28f40418422) (w 0x2a030c201040a 0x2ac010837303f2 0x25c0f681bb014e 0x14042821103a6)) (q (w 0x1603680cf0082 0x27627e84fb0015 0x27400280610271 0x8440e980970082) (w 0x192a002c085007a 0x11840164041837a 0x2761fd8470805b 0x9340bc83c90f71))) (q (q (w 0xec41f640a18426 0x29607c82768147 0x2be2b780ed04ed 0xcb2051c0a305ed) (w 0x15a431b40b3869e 0x31e1fc846a816b 0x2d2065c5690af5 0xd8c42740b58a6a)) (q (w 0x1641c98282819f 0x1a4434d86ef0222 0x3e41d486e881a7 0x15bc2c940d98ade) (w 0x51422c80a081b7 0x336066803e8143 0xf9a07dc44d02ad 0x14a42c641038762)))) (q (q (q (w 0x138442041078a4e 0x13e434680d28213 0x12400540d38a56 0x2fe00080be8017) (w 0x46e03a821b0d85 0xc7a093c36f0ced 0x252095c2fb06c6 0xdea09cc2ff05f6)) (q (w 0x506191831d05f6 0x17720aec7730c65 0x47c063415f887e 0x2ac46a80ac818f) (w 0x58e1a982f2815b 0x1712073c0e70d5d 0x141421241658d2a 0x17a20b3c3f1088e))) (q (q (w 0x179a0b4c02510fe 0x5ae2f485c110fe 0x9fa0b7c3630d69 0x6fc2d441778cf6) (w 0x17540a285da832b 0x6a63d085a88333 0x183a0dac39b05b5 0xfb20ddc617088e)) (q (w 0x37408141bf81d6 0x51406f82ac81bb 0x5a081c38b0a3e 0x1c240a8401781be) (w 0xbf416c82c281bf 0x16a20a8c567120a 0xef439e41218242 0x15bc2b884c107d6)))))) (q (q (q (q (q (w 0x7e617584ae8387 0xfb20fec6870da5 0xdd42b881f9070a 0xbac0df41ff85d6) (w 0x80624585a8837f 0x10c2111c381073d 0xb32114c569077e 0x956227824d8912)) (q (w 0x13da00bc0a1002d 0x197a050c90103be 0x95e27c84f10cea 0x9d628481ef1029) (w 0xa0e175845b0981 0xa2e28481d103ed 0x17211ac2350b51 0x1acc33342918aee))) (q (q (w 0x43a156c36705f6 0x4ee1ff813b030a 0x14fa0c2c35911f1 0x56607d8159031e) (w 0x16a20c7c18d0471 0x6f42d44125824a 0x8e624685a8837b 0x16a2158c4850b51)) (q (w 0x6340c441938326 0x61e0c681868313 0x16a209bc18d026d 0x60c2d441818302) (w 0x6460c885a88307 0x16a20bec17d0b51 0x1bf42d44035806a 0x6ce0d985a88573)))) (q (q (q (w 0x16a2166c7e10b51 0x123c2d442d7908a 0x3e00785a885b3 0x16a216dc5f30b51) (w 0xa142d44197832e 0x3d607a85a8850b 0x16a20bfc17f0b51 0x6342fa413f827e)) (q (w 0xb9e33785a8831b 0x16a2179c69f0b51 0x1a3c2d441338266 0x10602085a885ef) (w 0x105200cc0190b51 0x1242e342d985b2 0x180a181c61f0c46 0x604238431188ba))) (q (q (w 0x10ec3fe418187fe 0x16b402585a6868b 0x37c0ba404b8b4a 0x1734024864c81bf) (w 0xd3e222842082eb 0x104c47080150da1 0x41a0d4c2010352 0x1472083c8bd04ca)) (q (w 0x12242c1426589f2 0x9943a582c3053a 0x116c143854f024e 0x49e1b782eb09f2) (w 0x1174109802f015d 0x9e41534265838a 0x33e1b180cf07de 0x150a153c2371041))))) (q (q (q (q (w 0x11f420584d70612 0xc26282843b07e2 0x13720fcc56f03f1 0xc3439543538422) (w 0x15bc47184b8861b 0x153411d80ae86db 0x140c2928493093a 0xdb622b836d06ef)) (q (w 0x7e038801f0161 0x532038c2010b85 0x53617c839f058a 0x9f2162c2c7073d) (w 0x126a17cc2c710ca 0xe409c43b38876 0x5f42d040318062 0xea418f4039828e))) (q (q (w 0x18c17f883e8273 0x5f627c82870412 0x8261c9806f0639 0x32a1f0c4c50b7d) (w 0x1bcc2df40cb85d6 0x10ec13481ab0196 0x1782134c4470bca 0x90411e85bf016a)) (q (w 0x16742ee40b58476 0x177c05a826887c7 0xd5c11340b58876 0x147c37985bf0ad2) (w 0x7b205ac43b016a 0x1aea134c4fb067e 0xabc053433f8e7a 0xd942b340a78156)))) (q (q (q (w 0x20405642af85f6 0x159c481851486af 0xe8c352436580ea 0x8140a580cc87f7) (w 0x82c05440cd8406 0x57c30b40a98a3e 0x8161de86bc82bf 0x4aa105c49d0971)) (q (w 0x10ba1ffc0590752 0x84c21a44158296 0x10a61e0803e8843 0x137c18081cb078d) (w 0x147c14b82e10bae 0xbf43a582c28397 0xa5e14384df0f16 0x4c2170c1db0a71))) (q (q (w 0x1cb436943018d82 0x8cc2d8442b8c3e 0x10d634685c28863 0x8842718205015d) (w 0xe3402b420588a2 0x147c35f83c70116 0xd8c18c8299040a 0xfc1de83e906e2)) (q (w 0xe840e182f10962 0x125c076892505fa 0xa3c36283f5093a 0x22e2b784f90be2) (w 0xe2402b83190bf1 0x70e04682fb071a 0x8161fc81230dd9 0x5e413782f10981)))))))) (q (q (q (q (q (q (q (w 0x5ee23b817a8443 0xbf41b883a1063d 0x58e0b184b68633 0xe761ce847f0a79) (w 0x16da1dec3bf0b7d 0x16d419784f907fe 0x10342a0432f8012 0xcb42db43bf910a)) (q (w 0x101c212822907f3 0x32c11642298012 0x111c21d83b305ce 0x15141cf82c70816) (w 0x149429485bf0452 0xefc29184cb099a 0x21f4233804903ca 0x16ba065c009110a))) (q (q (w 0x32c0e7887d0a02 0x16d417785b68197 0xd441b085b3068a 0x12400489270196) (w 0x2a60ed80a88197 0x16ca114c1270b65 0x49c1ff85b704e6 0x1f141c0832e845b)) (q (w 0x8b42cb85bf0d3a 0xffc35b82990092 0x1c2116c097024e 0xcb413984d50d42) (w 0x8b400485b70b66 0x25c09383ff0d6e 0xb9e2b485be845b 0x88a04ec1830139)))) (q (q (q (w 0x115c00c418387a2 0x217c17c4019837a 0x16fa111c4e90e22 0x17b402542ef8936) (w 0x20543e681e504b2 0xb240fb85ab0b5e 0x134c20e84cf0a4e 0x1242cd854110be)) (q (w 0x2dc2df839906aa 0x12e2da844b0b6a 0x10ba05bc6790b59 0xb2622783f7092e) (w 0x2ee27c82c10175 0xcea065c0cb0b75 0x23e290808f0782 0x16d41b0835f0451))) (q (q (w 0x16fa114c0cb0092 0x8b404c42c18776 0x1242da80cb09f2 0x8a404d40998452) (w 0x18c1ab40998132 0x17dc19382988197 0x95c0be4229804a 0x25441a880482fb)) (q (w 0x8b60fa85e0812b 0x13641ea83db1071 0x2c2da425789ce 0xbe61b085b28017) (w 0x6ba197c1d30c01 0x13ec13641af8a42 0x55627d815484db 0x582014c07d0051))))) (q (q (q (q (w 0x13f42de407d842a 0xbe006802e82c3 0x159215dc45d0575 0x71406d4351889e) (w 0x46008857c81b7 0x7a00bc213002d 0x48401c401f8436 0xd561b983648073)) (q (w 0xa04ec5370139 0x48416c400388ba 0x6fe1ba81be85b3 0x2d212ac3f504a9) (w 0x14441a740b58892 0x33628f80cc869f 0x1420bdc52f02f5 0x8a40cc4051878a))) (q (q (w 0x7fe2b781fe8333 0x6a2132c00d04c9 0x13c414b41a989f2 0xd5e2b786d8852f) (w 0x32a110c2710441 0x77c0e140018002 0x2ce28880b28197 0x16fa0e1c5350b7d)) (q (w 0x14642df41df8a36 0xd8629885be84e3 0x16fa1b2c5330b7d 0x15442df43818a2e) (w 0xeee2b585be8767 0x16fa12cc2590b7d 0x12642df43d18ab6 0xffe24f85be87b7)))) (q (q (q (w 0x16fa206c5570b7d 0x93c2df441d8ab2 0x92612485be849f 0x16fa217c4a50b7d) (w 0x9442df425f84be 0x94e12985be84a3 0x16fa12ec25d0b7d 0x128c2df425b84b6)) (q (w 0x111625085be887b 0x16fa225c56d0b7d 0x158c2df43c38786 0x11662af85be88a3) (w 0x16fa233c5610b7d 0x151c1e6446b8aba 0x11de2a384a6879b 0xf3a242c5470a75))) (q (q (w 0x1ea41da43cf8a8e 0xf9406882c10e9a 0x34617586e908c2 0xbda1ffc3ff08b1) (w 0x1d34026448b8562 0x3de07b8682809b 0x2c201ac035009d 0xc72010c02100d6)) (q (w 0x1162027c06f0752 0xe9436d406b84b2 0x12361d086da84b3 0x4e2247c06f0a91) (w 0x1b5209cc37100de 0x115419a449588aa 0x82e0dc820a866b 0x1fe16180bd00fd)))))) (q (q (q (q (q (w 0x2f62e086dd0b89 0x12661b283610585 0x126e0ef824f08cd 0x9bc1788477097d) (w 0x19f2125c1790496 0x11aa137c4fb07ea 0xb0a23bc2e703be 0xf86173849907c2)) (q (w 0x1184175856f0d95 0x94c128803e893f 0xf14176832484a3 0x1732176c07509fa) (w 0x1aa16ac2d506b2 0x9c40b7406b83be 0x9c4235416f877a 0x97c22c4325877a))) (q (q (w 0x6c42d2435983be 0xe141e683d08363 0xe1635583ed097a 0xc7a1e6c11d0c79) (w 0x2a430444a18182 0x2a6133823b0482 0x11620edc1db0c31 0x9da120c2ef0776)) (q (w 0xa62251c1c90776 0x16aa252c42d064a 0x111c42d44a78132 0x914318863908fa) (w 0x1614144827911d2 0x1c02485b5003a 0x129c0ea81d703b2 0x129a0eac4a71042)))) (q (q (q (w 0xea42da42459042 0x7560ea89270092 0x902257c3bd08cd 0x12ce1c082510932) (w 0x48409980a105ad 0x1afc18740a187ee 0x1b5a16bc317051e 0x3cc1f3430f81fe)) (q (w 0x1824396860a862f 0xef43cc861287cf 0x182c30483eb03a2 0x944124824f05e2) (w 0xda406a44b58476 0x11441de8613069a 0xac411c82c281ab 0x115425e847302be))) (q (q (w 0x183c093846105d6 0xf0c39e82c101aa 0x354307415f88a2 0x1cf40af84bf05d6) (w 0x16ba06ac4510786 0x125c379809d056a 0x16c42dd873508e6 0x64447d88b8813b)) (q (w 0x7409e83cd032e 0x13f40e9820f0c8e 0x304084401d824a 0x97c066401f803e) (w 0xc12060c0ef007e 0x84432483530296 0x35e04780d6819b 0x12fc47382f10965))))) (q (q (q (q (w 0x109c17740ef85de 0x1aac25e413d8926 0xcfa0c8c3eb02bf 0x65e1dd84510786) (w 0xf0404381bf076d 0xe141f7408786d6 0x11602281a28473 0x3ba0d1c2c10935)) (q (w 0x71422b80ef8896 0x3e412787c084bf 0xf0c0df42b18896 0xe1610a86ba86d3) (w 0x12ca1e0c6ab07c9 0xeec22a833511ce 0x70c12d83fe866b 0x69c12e803e84b7))) (q (q (w 0x976410860c834f 0x1ba21acc3db06b1 0x45c2d543cd85ce 0x1ae0e1806a87ff) (w 0x103a213c1f50125 0x16ac0f281eb061a 0xc3641085bb07fe 0xd61828035007d)) (q (w 0xbda186c30d0b4d 0xeac35582c307b6 0xfb41f783c30582 0xbde1ba82e705d6) (w 0xb0428080bf0191 0xfa400982930786 0x3cc17386e90c76 0xdc4027806f0752)))) (q (q (q (w 0x32618685b5017f 0x169a13dc27b09d1 0x16c406480b502b6 0x96c01f40b58b76) (w 0xfa417883c304ae 0x326173863b07de 0x16ec08b86910555 0x2642d2415b84ba)) (q (w 0x208412dc5ab04af 0x8dc05a815b04bb 0x1b9205ac5a70b76 0xf41b4415b86ea) (w 0xf0c1ea848a807b 0xf6c192429387b6 0xe9c18e42ab86c2 0xdbc24682c3076a))) (q (q (w 0x14ac1df8690861b 0xda6004862f039e 0x70c19281a708cd 0x1320d3c3bd04e2) (w 0xeae17582ef007a 0x208405b84270c11 0xbde07982f6876b 0xed401283470665)) (q (w 0x16d402485a50b6a 0xed617b85b28667 0xefe17583c10b25 0x61207ec0fd0d09) (w 0x3cc1da83e90726 0xb9c2da83bd06d6 0x16ec05a85b10666 0xbba0c2c5b10362))))))) (q (q (q (q (q (q (w 0xf4016804d053a 0x111c13d433385d6 0xb9c19985b304f7 0xeaa199c5bb016a) (w 0x70431843ab85ce 0xefc0db81be876b 0xb9c07e81a7076a 0xdac1de85bb04f6)) (q (w 0x6142da80b50666 0x34207ec5b10362 0x3f2068c36f0d56 0x3240c740bf817e) (w 0xdc407983a90dd2 0x2372064c2e701fa 0x10f4228846b0d56 0x3ac1ef83d906c2))) (q (q (w 0x68418f80b10772 0x13f410d8075078a 0x61607e8371016a 0x16940c280c9017d) (w 0xea403d831e817f 0x208421340c989fa 0xb1427441858132 0x14fc294871110ca)) (q (w 0x8bc1da418f88fa 0x16ac183818f088e 0x16c404c85bb030a 0x39c1e6418581fa) (w 0x19fc14480070276 0xc34064831d05fe 0xea403d818506de 0x2d42d584fd03aa)))) (q (q (q (w 0x4ee07e85b10132 0x13435583c307c9 0xbac17382ef092a 0x4ee09d80be809b) (w 0x2fa0c2c8210b55 0x1320d3c5b1048a 0x63c21d81bb06de 0x16ec07e8307016a)) (q (w 0x69c2d880bf0132 0x18840358630809b 0x63c21d844705de 0x2fe173847d0d0e) (w 0x139c06887ff08b1 0x1fcc38780e707b6 0x1ba418680c9063a 0x1ec27e83a906de))) (q (q (w 0x69c02680bf05ce 0x3f418380b50b76 0x2d611a804d8276 0xe041b0844508b1) (w 0x32608a879c817f 0xbac39e815f02b5 0xcdc307813d007a 0x13422580c90b6a)) (q (w 0x13a068c5bb08fa 0x8cc06883710822 0x16ec08a844908fa 0x1712068c04d01f2) (w 0x34406480e78466 0x3262dd80b5009a 0x16ec064823307c5 0x782064c0b5009a))))) (q (q (q (q (w 0x21403e814f03ba 0x93c42b860880fb 0x11f4064804d0466 0x16ec05a81150892) (w 0x454224848681a3 0x184a09dc5bb01fb 0x21c177860f0ce2 0x128c0cb81b9007a)) (q (w 0x85413b8233067e 0x324225813b0d62 0x16ec05a804d01fe 0x1702043c5a701a2) (w 0x16ec04380e701fa 0x1882043c0b5009a 0x1a4c19a80fb03e6 0x454224847d087e))) (q (q (w 0x1cf412783d10476 0x1cf40c840c984a6 0x32421f82f105de 0x112c12982510202) (w 0x166413a40c988fa 0x34608a844908fa 0xbbc19a80fb0c41 0xf0c39e80d1087e)) (q (w 0x16ec026811508fa 0x114421f82ee81a3 0x11f422580d101cf 0x3462dd804d0192) (w 0x124406a83790c75 0x83425e88570d56 0x3b401f80af05e2 0x13ac14c84370296)))) (q (q (q (w 0x3bc177824108aa 0xef439e843f017e 0x11f404b844b0786 0x13406481150892) (w 0x2d406881df0b76 0x112c06480e7010e 0x16ec05a847d009a 0x10e421d80ee810f)) (q (w 0x21e04385a6815f 0x1244336846d0129 0xde43e980370186 0xde11a83c909fe) (w 0xdc425a859d0b8d 0x12f411c86ab006e 0x93c2dd82f1093e 0xf4420e83bd0202))) (q (q (w 0x94c1e48233081a 0x9442258087046a 0xde411c4037809a 0x4041e482f1093e) (w 0x23cc25a4095812e 0x944080844b04be 0xdc04a83a908fa 0x94c2dd8233046a)) (q (w 0x112c04383bd07a2 0x1a9201bc04d04a2 0x6441f580f707b6 0x94c1e4844b05e2) (w 0x1341288101010e 0x124c0bd4037806e 0xe0c2da839f01aa 0xd6c2a18309058e)))))) (q (q (q (q (q (w 0x1824205852b03a2 0x112c39c81190c16 0xfc428281c5015e 0x11f410c822b04be) (w 0x1340438037016a 0x112c0e280a50b76 0xac401b8087009a 0x12ba01bc087009a)) (q (w 0x12c2d8404d84e2 0x25615385ba810f 0x8dc052c8210095 0x2be2d880370b76) (w 0x2d6117859b0bc1 0x12a061c47d09a5 0x16d401b80af016a 0xa442c840af8b62))) (q (q (w 0x11ec0f5885f016b 0x112408b876b08ea 0x16ec18385ab0193 0x169c04a80af006e) (w 0x16c44938036812b 0x1c2418d4095812a 0x192c4408209015f 0x3461b9802b08c2)) (q (w 0x2d2073c4d30b69 0x133c0f3839b09da 0x151404988850a7e 0x2d64108687060e) (w 0xa8c02e840903d5 0x3be1ae81070aea 0x208405a83070b56 0x149c13e840a816b)))) (q (q (q (w 0x14fc1cd83950996 0x102080c3070a8a 0x140430e8631042e 0x17602e81ea822b) (w 0x2dc2d984250901 0x15d402e8111080a 0x16ac02ec009020e 0x2d408083071042)) (q (w 0x45205ac0a50b4a 0x14fc26781e50222 0x16ca080c6790d0e 0x1cac118821701a2) (w 0x101c3ce81e50d22 0x16ac22381bd0202 0x29405a85a51042 0x16c404a80370b76))) (q (q (w 0xb4a052c5b1048a 0x1b41b38295003e 0xdcc250401f89fa 0x11f40fe40b58236) (w 0x2942dd887d0c1a 0x40643e85aa81a3 0xbbc216811102e1 0xa643b5838108ae)) (q (w 0xed400f844702ce 0xf1411784fd08fa 0x1b410d80c30b6a 0x16ec01b80a50202) (w 0x13f41e280b5012a 0x86c03680c30b6a 0x16ec01b80a50202 0x21f42e2401f812a))))) (q (q (q (q (w 0x133c0fb40b5894e 0x30e284847d0a7e 0x4062da827b02e9 0x13a41c982790281) (w 0x41e08084470e22 0x23dc003808d00b5 0x144088811d06f6 0x75410780290066)) (q (w 0x1ec08385cd0c42 0x592014c10109fa 0x16b2019c1e30d0e 0xcc34c823b065e) (w 0xcc21d82228067 0xa414f80e7060e 0x7c23e80b50186 0x25401b85bb01a2))) (q (q (w 0x1c9c06f401f814a 0x7141dd846104ee 0x128c03e803e8053 0x85412781df01d2) (w 0xde119801e8067 0x1b22028c1b904ed 0x7c2dd85ef0382 0x343114037806e)) (q (w 0xcd42d9405b8bce 0xe0412082530e7a 0x714113407d85de 0x162204ac2ef066a) (w 0x7142f240a589de 0x70c24c809511ce 0xeec21c844700fa 0xdc00f888305de)))) (q (q (q (w 0x924120407d8b76 0x3f403e40958386 0x1a1c305407d8b76 0x25430540b58456) (w 0x7c2dd81c1012b 0x8cc03e80370702 0x7e00f8235003e 0x16ec23e80378e6a)) (q (w 0x1d41e281a080fb 0x34640e801e8187 0x230206fc07d0469 0x1832073c1af0ba2) (w 0x2641b440e381c6 0x16ea074c5a50b76 0x3f600f8503068a 0x2342fc80a90b15))) (q (q (w 0x3e1d4800f000e 0x1832054c50101d1 0x3a4080c60b047e 0x1f42804107803e) (w 0x182c0bf800e822b 0x149403e860d056a 0xd8c0a2801f0a06 0x115c0de83070152)) (q (w 0x41a007c07d05e6 0xebc24982df0a02 0xbcc0a2800f0532 0x140c03e830701fa) (w 0x1832007c01f01be 0x3a4305860903ea 0x3f6396862e81d3 0x140407441078c3e))))))))) (q (q (q (q (q (q (q (q (w 0x3c410807d060e 0xc2a007c0df00fa 0x140430580e301ba 0x1f42d880990752) (w 0xdbc175801f0b4a 0x37409280d681bb 0x35e1b7807d05f6 0x102c23984230975)) (q (w 0x10ec14e82b304f2 0x7c28185bb07e2 0xbcc054860c81bb 0x1f40de830701ba) (w 0x35c230836f05d6 0x24a054c0df001e 0x26400e80dd056a 0x1f40de80d70152))) (q (q (w 0xbac00f80df0b4a 0x3e007846106de 0x187c39681150c5d 0x1f4007825d003e) (w 0x19c42d9400f81be 0xada00ec0250b76 0x8c15e8207013e 0x18540a280190af2)) (q (w 0xa6400e84570a3e 0x85c03e8371037a 0x660078025064e 0x10444080af02e5) (w 0x85c00c84610056 0x3c1b8807d037a 0x7606f85b08033 0x7c2d5850f0b59)))) (q (q (q (w 0x64c08584568047 0x4c15c816d0d56 0xbb406183c5063e 0x13f403a81250436) (w 0x1f40de801d0046 0x4e00c800f06e2 0x50c03f80eb0069 0xb0c1d086db0212)) (q (w 0x4fc0038063013a 0x5cc1408289068a 0x4c17584610056 0x37c281800f06e2) (w 0x1f400f85bb037a 0x11ec0c1826a801f 0x1a1c11f830b0f8a 0x169a009c01f0b76))) (q (q (w 0x4c305400f801e 0x1f44108501110a 0x16ec00e830704ae 0x38c0c186968027) (w 0x1f14442847b0202 0x9e42808735081e 0x4c1b8804f1042 0xc1c03e801f0b76)) (q (w 0x72007c0df001e 0x2e00f800f0016 0x1f40c2400f81a2 0x16ba00cc0b70027) (w 0x14c11d85a703b6 0x264064801f056a 0x7e2dd800b001e 0x1694077805d0b4d))))) (q (q (q (q (w 0x2c00780990192 0x10ec00f400b8b76 0x7404c85a50016 0xdc00c85bb0026) (w 0x40e382d08017 0x8541b382e90112 0x100c0054001801a 0x4e11985aa801f)) (q (w 0x8040ca808b0971 0x2c093856f089e 0x7607a800a8033 0x7e04b825b0c19) (w 0x8e2f1862d0bbd 0x8c096868d0801 0x8e005852509f2 0x1fe201ac80d0b61))) (q (q (w 0x8c11781070626 0x8e009801f003a 0x11cc11786870b5d 0x2c27c812d0802) (w 0x18141f040378b4e 0xe041fa844f0176 0x1a409582990016 0x208401b80350752)) (q (w 0x8c00584f900f6 0x180a00fc013003e 0x7a2011c00b089e 0x107c27b829905fe) (w 0xbbc05d8499085a 0xe041fa84f9089e 0xa1400540378016 0x14e23481ec8083)))) (q (q (q (w 0x17600580f50b55 0x86c09685b900a5 0xfd427c84530ebe 0x16c2029c00b00ea) (w 0x16b402985a70d8e 0x7c00985a500ba 0x17ac00340538b56 0x13d40ec81d70532)) (q (w 0xbbc01b8355085a 0x2c1c083f5089e 0x2c03a85d880bb 0x1694029805c80d3) (w 0x66200fc01f0b56 0x5e00580170426 0x502029c2fd05c1 0x68a02ec00b09f2))) (q (q (w 0xb0a03ec44b06ca 0x18c04086cf071a 0x4cc1e386bf0c0a 0x2ec14282010532) (w 0x147c1fa84f9089e 0x1fe00080638016 0x13241b9874b02a1 0x2c22784f9050e)) (q (w 0x27627c800a8127 0x2a04fc45f0015 0x13ec00540a9850e 0x30e096800a815f) (w 0x2a064c45d0015 0xfdc00540d18402 0x37620b800a81af 0x2a06fc4130015)))))) (q (q (q (q (q (w 0xa3400540e3851e 0x3be244800a81d3 0x2a07ac00f04fd 0x48c005410188b6) (w 0x42e09a800a820f 0x2a08ac12f0015 0x10640054117823e 0x46e241800a8233)) (q (w 0x2a08ec75f0015 0x1d24005411f8836 0x496171800a8247 0x2a096c9250015) (w 0x163c005412f898e 0x1ce039800a826b 0x2a09dc2630015 0xd04005401b8036))) (q (q (w 0x506136800a827f 0x2a0a1c3c70015 0x113c00541458b86 0x246048800a8297) (w 0x2a0a7c9050015 0xfd4005415f833a 0x5560aa800a82cb 0x2a0b3c74b0015)) (q (w 0xf2c005416d8a1a 0x5ce2dc800a82e3 0x2a0bac3150015 0xd44005417b8576) (w 0x4a6094800a82ff 0x2a0c2c38b0015 0x93400540038006 0x34e069800a831f)))) (q (q (q (w 0x2a007c00f02ed 0x31c00541778992 0x40e081800a818f 0x2a0c8c2db0015) (w 0x159c00541938332 0x5460a8800a832f 0x2a090c1210015 0x954005419985b2)) (q (w 0x4ce099800a833b 0x2a0d0c2830015 0x99400540398072 0x69e157800a8347) (w 0x2a0d4c1a90015 0x9a4005417d82fa 0x1c6038800a835f 0x2a0dbc3110015))) (q (q (w 0x8a400541b9840a 0x6f60e5800a8377 0x2a0dfc2c90015 0xa5c005408b8116) (w 0x49e093800a8383 0x2a05dc0bb0015 0x28400541c7886a 0x72e137800a8143)) (q (w 0x141a005c2d70015 0x5541c780070102 0x38c085811883a3 0x229c283410b813a) (w 0x72c1c68007070e 0x6e40b389010586 0x74c28f809d0152 0x5940a5810b0176))))) (q (q (q (q (w 0x6e610785a68233 0x2740dc81930b4d 0xb0a01ac5a5006a 0xa64302869d06fe) (w 0xc1c03d83a90256 0x59405d801d013a 0x46401a851f0296 0x14c0c44035803a)) (q (w 0x43c0118129093a 0x27408381490afe 0x52c0e9851f02ca 0x8bc242401d803a) (w 0x10c0e882990c0a 0x72c03a80690422 0x42c00e8901006a 0x74c28f81650296))) (q (q (w 0x16ac00981d3006e 0xbc42144013803e 0x15bc0a5857307d2 0x2740c88018803b) (w 0x7e36685ac8033 0xa8a011c0b70025 0x238c0bb4035889a 0x178407d8630806f)) (q (w 0x37c088813f0d22 0x107c00b814b00e2 0x59404e81330d7e 0x14e065812c8087) (w 0x37c09084970636 0x52c05d807102c6 0x1a628f809d02ca 0x8c00980370085)))) (q (q (q (w 0xb0c03382588087 0x52c05d86050286 0xa6428f809d02ca 0xdc011804306f6) (w 0x38c03c805c8087 0x10e068804280bb 0x11fc42f800f0069 0x1cd42d385b308f2)) (q (w 0xc1c00b8043001f 0xdc3f48023013a 0xd600980990b62 0x24042e4813f09ed) (w 0x37c08881210d22 0x4cc04e814b00e2 0x59409986bf02ca 0xd42d240438a3e))) (q (q (w 0x16c40f18018806b 0x660098099006a 0x37c2bf818d0635 0x52c04581c700cf) (w 0x27400b81e302ca 0x1e6471852502ee 0x5dc06f80530531 0x14e28f809d02ca)) (q (w 0x6404c80790b61 0x169401a80130046 0x22c03381448033 0x5dc04e81650296) (w 0x4c04c82cc806b 0x16cc09283f880cf 0x79407d839309aa 0x242d381130f66))))))) (q (q (q (q (q (q (w 0x19c009800986be 0x1e604e8023002e 0x27400b81e30069 0x2fc16180ef0046) (w 0x6403e824f0896 0x19c00980790046 0xd61778184802f 0x4c04c80170b61)) (q (w 0x3440218022802f 0x1262021c0170026 0xeec1778241033a 0x8a033c51f049e) (w 0x170201ac019006a 0x19c2e580350672 0x8c04e80170086 0x1fc00bc0130032))) (q (q (w 0x50a00cc01f013a 0xa6401ac145031a 0x5c000800d02ee 0x6447181e3013a) (w 0x1a2000c01f0026 0x5c03180d10082 0x6000801f079e 0xab41eb83d50981)) (q (w 0x23c090833b0366 0x344038808905f6 0x147c04e814b00c6 0x7c000801706e2) (w 0x5c0be81ba8003 0xa6423980348033 0x2741b380358e6a 0x10600c81e3002e)))) (q (q (q (w 0xb0c09b8149037d 0x4bc35f83890252 0x27404482fb0676 0x2ec00c851f002e) (w 0xd4021c14b02ca 0x78c04e80370082 0x7c00080130032 0x5600a81368003)) (q (w 0x4cc0508053000d 0x1c42bf842d0932 0xbbc0a580bb01a2 0x41c0809d02ca) (w 0xd9c021401f8046 0x540494035802e 0x10b401a829902be 0x594177814b0afe))) (q (q (w 0x78c00c8381002e 0x4011801f0026 0x98401880ac8003 0x4e039809d063e) (w 0xe4c06286ef0c65 0x5e00082a8802b 0x25200cc05f0c3d 0xe0400086110b36)) (q (w 0x12ca00fc017016e 0xeec19a813b0392 0x8cc00f402385de 0x7c0008086803f) (w 0x14243c883fc8063 0x7e00f85b10062 0x16d400f822f0ba5 0x36a00fc0310002))))) (q (q (q (q (w 0x16c2018c01f11c6 0x4018803580be 0xde38e85a48063 0xda020c0310045) (w 0x42da8303039a 0x16d2021c3ab0b56 0x14e02a8001006e 0x7c01880410085)) (q (w 0x8ac02983e68063 0x71410e836c8083 0xd2020c01f0082 0x10602080438002) (w 0x59417782e70949 0x63c24c40538702 0x136c0b282ef05ce 0xc4020805380a6))) (q (q (w 0x1302018c01f08ae 0x15bc175819501a2 0x7fc0bf86a48083 0x11542b781f905d6) (w 0x18e11583e680ab 0x16b40e686a70b4d 0xd40188063046a 0x8c02940318002)) (q (w 0x14a033c01f0296 0xc403340698296 0x56c355849480cf 0x1242d282ef05ce) (w 0x1a400085b50b62 0x16c402485a501e6 0x7c01880670b6a 0x5fc1f040318002)))) (q (q (q (w 0xb9c02982eb0276 0x3f2024c2ef0296 0x8cc000822f00be 0x8cc00c40538062) (w 0x124018800100a6 0xdac00e4019803e 0xe8c1f4401d81da 0x84c081401f8582)) (q (w 0x62c2ca865a8063 0xb2c23c83970b46 0x149428187350f8a 0x179c00a813080a7) (w 0x5600081b10c22 0x8ac00083010bb9 0x1782033c0f9067a 0x31409885c10fb6))) (q (q (w 0x5403380010362 0x3e400c833d0456 0xc42f34015802e 0x43e283930262) (w 0x8d2018c5250a06 0x401882d500a6 0x6407c80150456 0x40d885b1002e)) (q (w 0x182c0e18240802b 0x1844127851f0b36 0x169200bc0490002 0x42da80319196) (w 0x6400a8049002e 0x5942178414802f 0x5c04340538a3e 0x5600a80490002)))))) (q (q (q (q (q (w 0x18440de83310c25 0x15400a80190002 0xd2c1be4017802a 0x6f4033c0010cb2) (w 0x1ecc0cf40698032 0xe640068001046a 0x5c00a801900d2 0x5e011801500aa)) (q (w 0x1a8a011c0010721 0xd5c1c2801d0962 0xe4c1d882210416 0x1914432818b08e6) (w 0x8d41ce87350f8a 0x147c0b2814b0ade 0x140c00086110a4a 0x5c00a80190046))) (q (q (w 0x73c12386328047 0x402d86a700ce 0x8d440e801903de 0x16a02ac023002a) (w 0xec1db406782ba 0x34044836b003a 0x13840a1401d842a 0x7242548589113a)) (q (w 0x10cc21681a5042a 0xddc0a5851f02ca 0x31400e8299085a 0x5940a5822b00ce) (w 0x99c28f81ef0002 0x15411a80f1042a 0x5c00a80190046 0x90425180a4802f)))) (q (q (q (w 0x5c12782150a3e 0x5600c801501e2 0x5e0dd802b02e1 0x12200ec0150085) (w 0x740008015010e 0x40d88430802b 0x8cc01a401d802a 0x12fa000c0150002)) (q (w 0x114023810d0766 0x3341a98061014e 0x10b401f80070102 0x304177814b00a6) (w 0x147c0b285b1000a 0x554108800103a6 0x8cc47f8107002e 0x2bc00c801d00da))) (q (q (w 0x4544804001802a 0x2a404e81750646 0x11cc05a4005818e 0xeb41d282c30246) (w 0x1606388c7000a 0x14069822b0b5d 0x2dc2d540058152 0x1824145860a802b)) (q (w 0x8ac00480bc802f 0x8cc00282350b56 0xe643e540058b6a 0x20c426788148033) (w 0x182a00ec0010a0a 0xc4002822b0b36 0x542002c233000a 0xdcc037813502ce))))) (q (q (q (q (w 0x198a011c09d0152 0x188c31980290486 0x5f410e802b0c22 0x179a014c00101e2) (w 0x8ac08080290046 0x51c0bc82028053 0x24040428027060a 0x8405580b109ea)) (q (w 0xdcc037883f0c56 0x85402d809d0152 0x86078802903de 0x1842011c1010045) (w 0x8ac011802782ba 0x5a010c2350042 0xeec02840178456 0x93c10a800d0066))) (q (q (w 0x7440e80298002 0x8cc002802101e2 0xb0c03182c0800b 0x1aac08d80ef07d6) (w 0x3e406d82eb0ade 0x9da00ec0050bba 0x15bc0e2811b0496 0x4109809f01b6)) (q (w 0x177400e80218562 0xb0200ec00501f2 0x3bc1f582c30e6a 0x15bc23986ab0236) (w 0xae07c80db05d6 0xae01580d90bcd 0xae01583d3006d 0x82018c1010081)))) (q (q (q (w 0x7401585a701f2 0x14ac232401d800a 0x3e4093822b0c16 0x9a010c005003a) (w 0x1692013c1270456 0x8408980270ed2 0x76002801d0062 0xdbc1d4807b029d)) (q (w 0x76119801c8043 0x40418786ab0335 0xdd40fc82eb0ade 0xf416740278a4a) (w 0x112c0fc82eb0202 0x3e4013844b003e 0x16002801d06ea 0xdcc05481010351))) (q (q (w 0x7e05b8062803b 0x6c08e84f30841 0xcac30980e7000e 0x142c002829b0c1e) (w 0x32410981c50122 0x2e402b401b8002 0x1afc003808d0586 0x27402e879701d2)) (q (w 0x4440db87d705f6 0x73c34d81e500b2 0x8ac2db85af013a 0x7142d9832b0122) (w 0x3400d82130192 0x16d4000801f000a 0x143f4800e801b 0x184a006c235001a)))))))) (q (q (q (q (q (q (w 0x3e000860f0656 0x18d200dc0050b65 0xcac0b487730456 0x4002829b10fe) (w 0xa6c43f800f0036 0x3411a8001000a 0xd3a006c5b5003e 0x3e000832909a2)) (q (w 0x5a006c81d0019 0xbc0724017816e 0x84c06481c504ee 0x642da401b800a) (w 0x8ac00d80bd0012 0x16ac006824f0776 0xa2004c017046a 0x34004801701e2))) (q (q (w 0x2741d4848e8013 0x92c08d8220801b 0x15bc00281a30002 0xbe416a85ce8033) (w 0x32400c80148037 0x33a00cc5a70012 0x42218465013a 0x15041c986310c6a)) (q (w 0x9e0898156803f 0x16aa015c1fb0001 0x42218235004e 0xbc407b40198032) (w 0x13415582510586 0x9e24c844b077a 0xa6c35b816f0035 0xac400a401b8002)))) (q (q (q (w 0xbe2d380190012 0x126417280ef0979 0xd2430983250356 0x17143048863027a) (w 0x8d2018c0010c1e 0xbc22580310de2 0xc600280090032 0xaac01383fb0dc5)) (q (w 0x9e07c844b077a 0xfac24983b1001d 0x183c22583a901aa 0x9c30980f9000a) (w 0x18441bc80a2801f 0x184c15282dd001e 0x6c22580f9004e 0x1430780090032))) (q (q (w 0x93c01780010b8a 0x7a007c0190062 0x8ac05e86310166 0x1dcc35384cf09aa) (w 0x6c0a9844b046a 0xbc00080f9000a 0x1600780190012 0x5a007c2730001)) (q (w 0x6400280ff0052 0x16c4002c2330012 0x16c200bc25b0013 0x50421540198362) (w 0x2200fc00500f6 0x9e2d2835f0136 0x5a014c821002d 0x564014401f803e))))) (q (q (q (q (w 0x1494220801f0bc6 0x401381270c7e 0xdfc1cf401f800a 0x11cc23f80dd025a) (w 0xa43e2873510ca 0x3240618027060e 0xbe00b80af02f6 0xc62f2814d0bd1)) (q (w 0x1e54405818308dd 0x1ec095822f0062 0xea418380af0a16 0x1cd423f88650f8a) (w 0x42d282f90afa 0x49c01780170052 0x1400c801f004e 0x7e08281868033))) (q (q (w 0xbe1ed836108ed 0x240f8823d0b5d 0x18940a685408067 0x42208505107a) (w 0xc1c0a085b30066 0x2194057807b0256 0x8bc00c80210036 0x5c01480270752)) (q (w 0x1414018868a8067 0x16ca018c0010afa 0xcc01881ad0692 0x1ec095830710ca) (w 0x64010801b015e 0xa401383a9045e 0x6c40008009002e 0x6604b80178012)))) (q (q (q (w 0xe4c247837d0b6d 0x6e00b809d0f8a 0x4b41ed83610301 0x20c12c8321000e) (w 0x9c417d8367025e 0x7414d80d1013a 0x16ca010c001002e 0x16dc1128017003a)) (q (w 0x6e00d80010042 0x1dc2c380f50545 0xc1c2d98441036a 0x5c00088650046) (w 0x5b42d9401d8036 0x86000801706ba 0x842f281a70bd1 0x7600e834b06ba))) (q (q (w 0x110c2d888590b55 0x7400d80050002 0x65c08081c08037 0x1bc00d834308c6) (w 0x8b42ef401b802e 0x86c23481ae803b 0x400b81730006 0x8603a85a70007)) (q (w 0x2082011c0170036 0x2400084431046 0x6da00dc01b0046 0x1cc0968007022e) (w 0x4e41d4804f05fe 0x27418c83710bc6 0x8e00b80050036 0x6dc094812d101d)))))) (q (q (q (q (q (w 0x6c04e831906e2 0x8a013c0c9002e 0x4a011c01700de 0x3409c83a905fe) (w 0x5c00d8371013a 0x1acc0958012801b 0x5c00d8371013a 0x54c0f7800c8027)) (q (w 0x8c0a981ef043e 0xa6002801b024e 0xafc16e83b1062d 0xc7c13c82f50542) (w 0x6c04e8371063a 0xc600b8001069a 0x11c4149801f023d 0x35c03583590016))) (q (q (w 0x77c1b083db005e 0xe9c3e282c305ce 0x190c01883930d56 0x18fc014861f10fe) (w 0x8c22181270536 0x1400d809d0632 0x5c0378001002e 0x24041f9831e8017)) (q (w 0x44408b81150b56 0x6c04e8371004e 0x87c006401f802e 0x1400d812703de) (w 0x6c1d48030801b 0x179400685df02d6 0x49c14d801f0afa 0x400c801b060e)))) (q (q (q (w 0x184c1a6832c801b 0x4ac09385050c1e 0x6c1b8831f05ea 0x660008017013a) (w 0x4e002821f0025 0x3ac25584ad07dd 0x27401c81990302 0x5c08d801b06e2)) (q (w 0x4b400c80130672 0xc74084870f000e 0xdc435980730fe6 0x54c04e83190016) (w 0x5c00d8127001a 0x5c037801b0752 0x3600b80210017 0x532009c8210015))) (q (q (w 0xe4c0b08643069a 0x141418387c510ca 0x4c221801b0016 0x18fc00b8001000a) (w 0x2e002801b024e 0x2c0b7800f0c85 0x6c093863f0536 0x160068001000a)) (q (w 0x400681ad01c1 0x16d4002c0050026 0x36002805e8017 0x4428280650849) (w 0x3e00b800b0002 0x3e00782f7002d 0xb41f283bd0539 0x417382eb06ea))))) (q (q (q (w 0x1aac0d04013802e 0xb9c01e80130e9a 0xce42d34013802e 0x12c02f800e8033) (w 0xd1c008802a801f 0x400580250026 0x16ac02f8019002e 0x5400780088017)) (q (w 0x12c00a800b000a 0x2002c0050012 0xf74000400b8886 0x55400b4001802e) (w 0x4647f8016801f 0x12009c06d002d 0x4c00140159042 0x8bc0024003800a))) (q (w 0x66001801c802f 0x5c00c800b1045 0x1a005c009002a 0x41c00681df0002) (w 0x24005800f0022 0xc00280af0026 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h33 h56 h58 h60 h62 h64 h94 h120 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u78 := (R (R u3 Z3897 3) u14 14)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1388,(R Z2537 u97 97),Z4010⟩,⟨Z522,Z1749,(R Z2776 u56 56),Z522⟩,⟨Z804,(R u121 Z2102 121),Z2999,Z804⟩,⟨Z1056,(R u37 Z2278 37),Z3551,Z1056⟩⟩,⟨⟨Z182,(R Z1444 u124 124),(R (R Z2615 u35 35) u179 179),Z4038⟩,⟨Z577,(R (R Z1839 u35 35) u164 164),Z2843,Z577⟩,⟨Z897,Z2167,(R u121 Z3041 121),Z897⟩,⟨(R u71 Z1171 71),Z2356,Z3866,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1560,(R u60 Z2655 60),Z4070⟩,⟨(R u94 (R u78 Z694 78) 94),(R u101 Z1892 101),(R u120 Z2911 120),(R u94 (R u78 Z694 78) 94)⟩,⟨Z948,Z2222,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z948⟩,⟨(R u120 Z1224 120),Z2415,Z3940,(R u120 Z1224 120)⟩⟩,⟨⟨Z469,Z1598,(R u120 Z2692 120),Z4139⟩,⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R u120 Z2049 120),(R u121 Z2934 121),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1000,(R u60 Z2243 60),Z3260,Z1000⟩,⟨(R u121 Z1279 121),Z2478,Z3983,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1392,Z2560,Z4017⟩,⟨Z529,Z1753,(R u120 Z2791 120),Z529⟩,⟨(R u65 Z847 65),Z2122,(R u60 (R u57 Z3003 57) 60),(R u65 Z847 65)⟩,⟨(R Z1073 u69 69),(R u101 Z2313 101),Z3661,(R Z1073 u69 69)⟩⟩,⟨⟨Z186,(R (R Z1470 u30 30) u157 157),Z2627,Z4044⟩,⟨Z594,Z1846,(R u120 Z2889 120),Z594⟩,⟨Z903,(R (R Z2191 u35 35) u171 171),(R u62 (R u57 Z3111 57) 62),Z903⟩,⟨Z1177,(R u78 Z2368 78),(R u3 Z3901 3),Z1177⟩⟩,⟨⟨(R u71 Z368 71),Z1583,(R u60 Z2662 60),Z4074⟩,⟨(R u78 Z700 78),(R u37 Z1911 37),(R u57 Z2922 57),(R u78 Z700 78)⟩,⟨Z958,Z2227,Z3231,Z958⟩,⟨(R u120 Z1228 120),(R Z2430 u103 103),Z3944,(R u120 Z1228 120)⟩⟩,⟨⟨Z476,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2722 u181 181),Z4146⟩,⟨Z790,(R u120 Z2053 120),(R u121 Z2938 121),Z790⟩,⟨Z1009,Z2254,(R u120 Z3298 120),Z1009⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2484,Z3991,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1423,(R (R Z2567 u58 58) u178 178),Z4025⟩,⟨(R Z540 u67 67),(R Z1760 u97 97),(R Z2804 u126 126),(R Z540 u67 67)⟩,⟨Z864,(R (R Z2140 u58 58) u170 170),(R u57 Z3013 57),Z864⟩,⟨(R u94 Z1104 94),Z2325,Z3670,(R u94 Z1104 94)⟩⟩,⟨⟨(R Z190 u67 67),(R u94 (R u78 Z1534 78) 94),Z2643,Z4053⟩,⟨Z598,Z1861,(R u120 Z2895 120),Z598⟩,⟨Z908,Z2201,(R u121 Z3142 121),Z908⟩,⟨Z1209,Z2382,(R u3 Z3909 3),Z1209⟩⟩,⟨⟨(R u65 Z415 65),Z1588,Z2676,Z4107⟩,⟨(R u71 Z740 71),(R u101 Z1934 101),(R u57 Z2926 57),(R u71 Z740 71)⟩,⟨(R Z969 u67 67),(R u60 Z2233 60),Z3241,(R Z969 u67 67)⟩,⟨(R u57 Z1248 57),Z2439,Z3952,(R u57 Z1248 57)⟩⟩,⟨⟨Z480,(R u94 Z1636 94),Z2748,Z4153⟩,⟨(R u78 Z796 78),(R u120 Z2057 120),(R u121 Z2942 121),(R u78 Z796 78)⟩,⟨Z1019,Z2262,(R (R Z3313 u124 124) u126 126),Z1019⟩,⟨(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R u57 Z2490 57),Z3998,(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1431,Z2591,Z4029⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2834 120),(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z882,Z2158,(R u121 Z3037 121),Z882⟩,⟨(R u71 Z1163 71),(R u62 Z2341 62),Z3810,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u94 Z1548 94) u126 126),Z2647,Z4059⟩,⟨(R u78 Z632 78),Z1869,(R u120 Z2907 120),(R u78 Z632 78)⟩,⟨Z915,Z2218,(R u121 Z3150 121),Z915⟩,⟨(R u120 Z1217 120),Z2409,(R u3 Z3925 3),(R u120 Z1217 120)⟩⟩,⟨⟨Z440,Z1592,Z2683,Z4132⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),(R u121 Z2930 121),(R u71 Z751 71)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u60 Z2237 60),Z3256,(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 Z1271 121),Z2465,Z3959,(R u121 Z1271 121)⟩⟩,⟨⟨(R u78 Z484 78),Z1712,(R u62 Z2762 62),(R u78 Z484 78)⟩,⟨(R u78 Z800 78),(R u57 Z2076 57),(R u121 Z2980 121),(R u78 Z800 78)⟩,⟨Z1023,(R Z2273 u124 124),Z3470,Z1023⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R u121 Z2523 121),Z4002,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1389,Z2541,Z4011⟩,⟨Z523,Z1750,(R u120 Z2780 120),Z523⟩,⟨(R u65 Z840 65),(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60),(R u65 Z840 65)⟩,⟨Z1058,(R u37 Z2281 37),Z3610,Z1058⟩⟩,⟨⟨Z183,(R Z1446 u124 124),(R (R Z2616 u19 19) u179 179),Z4041⟩,⟨Z579,(R (R (R Z1842 u4 4) u35 35) u164 164),Z2847,Z579⟩,⟨Z899,Z2168,Z3105,Z899⟩,⟨(R u71 Z1172 71),(R u78 Z2359 78),Z3868,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1566,(R u60 Z2656 60),Z4071⟩,⟨(R u94 (R u78 Z695 78) 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2919 57),(R u94 (R u78 Z695 78) 94)⟩,⟨Z950,Z2223,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z950⟩,⟨Z1225,Z2418,Z3941,Z1225⟩⟩,⟨⟨Z470,Z1600,(R Z2697 u124 124),Z4140⟩,⟨(R u78 Z785 78),Z2050,(R u121 Z2935 121),(R u78 Z785 78)⟩,⟨Z1002,Z2250,Z3261,Z1002⟩,⟨Z1288,Z2479,Z3984,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1393,(R (R Z2562 u58 58) u178 178),Z4018⟩,⟨Z531,Z1754,(R u120 Z2792 120),Z531⟩,⟨(R u65 Z849 65),Z2124,(R u57 Z3010 57),(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),(R u101 Z2316 101),Z3663,(R Z1075 u69 69)⟩⟩,⟨⟨Z187,(R u94 (R u78 Z1529 78) 94),Z2639,Z4045⟩,⟨Z595,Z1848,(R u120 Z2890 120),Z595⟩,⟨Z904,(R (R Z2193 u11 11) u171 171),(R u62 (R u57 Z3112 57) 62),Z904⟩,⟨Z1182,(R u78 Z2370 78),(R u3 Z3903 3),Z1182⟩⟩,⟨⟨(R u71 Z369 71),Z1584,Z2663,Z4078⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),(R u57 Z2923 57),(R u71 Z733 71)⟩,⟨Z961,(R u60 Z2229 60),(R (R Z3232 u64 64) u191 191),Z961⟩,⟨Z1229,(R Z2432 u103 103),Z3945,Z1229⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),Z4147⟩,⟨Z791,(R u120 Z2054 120),(R u121 Z2939 121),Z791⟩,⟨Z1012,Z2256,(R u120 Z3299 120),Z1012⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2485,Z3992,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1425,Z2588,Z4026⟩,⟨(R Z541 u67 67),(R Z1761 u97 97),Z2806,(R Z541 u67 67)⟩,⟨Z875,(R (R Z2141 u58 58) u170 170),(R u57 Z3014 57),Z875⟩,⟨Z1125,Z2329,Z3746,Z1125⟩⟩,⟨⟨(R u78 Z284 78),(R u94 (R u78 Z1538 78) 94),Z2644,Z4056⟩,⟨Z599,Z1865,(R u120 Z2902 120),Z599⟩,⟨Z909,Z2205,(R u121 Z3143 121),Z909⟩,⟨(R u120 Z1212 120),Z2388,(R u3 Z3915 3),(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z427 65),Z1589,Z2677,Z4108⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),(R u57 Z2927 57),(R u71 Z745 71)⟩,⟨Z970,Z2234,Z3251,Z970⟩,⟨(R u121 Z1265 121),Z2462,Z3953,(R u121 Z1265 121)⟩⟩,⟨⟨Z481,Z1641,Z2753,Z4157⟩,⟨(R u78 Z797 78),(R Z2059 u103 103),(R u121 Z2943 121),(R u78 Z797 78)⟩,⟨Z1020,Z2264,Z3324,Z1020⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),(R u57 Z2499 57),Z3999,(R (R (R Z1363 u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z179,Z1434,Z2592,Z4033⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2837 120),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z891,Z2164,(R u121 Z3038 121),Z891⟩,⟨(R u71 Z1165 71),(R u62 Z2343 62),Z3820,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1553,(R u60 Z2649 60),Z4060⟩,⟨(R u78 Z635 78),Z1870,(R u120 Z2908 120),(R u78 Z635 78)⟩,⟨Z944,Z2219,(R Z3155 u126 126),Z944⟩,⟨Z1220,Z2411,(R u3 Z3927 3),Z1220⟩⟩,⟨⟨Z456,Z1594,(R u120 Z2685 120),Z4133⟩,⟨Z754,(R u101 Z1940 101),(R u121 Z2931 121),Z754⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u60 Z2239 60),Z3257,(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨(R u121 Z1274 121),Z2466,Z3980,(R u121 Z1274 121)⟩⟩,⟨⟨(R u78 Z485 78),Z1726,(R u62 Z2770 62),(R u78 Z485 78)⟩,⟨Z801,(R u121 Z2093 121),(R u121 Z2981 121),Z801⟩,⟨Z1032,(R Z2274 u124 124),Z3472,Z1032⟩,⟨Z1381,(R u121 Z2525 121),Z4005,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1390,Z2548,Z4012⟩,⟨Z525,Z1751,(R u120 Z2783 120),Z525⟩,⟨(R u65 Z843 65),(R u121 Z2109 121),(R u60 (R u57 Z3001 57) 60),(R u65 Z843 65)⟩,⟨Z1062,(R u101 Z2304 101),Z3613,Z1062⟩⟩,⟨⟨Z184,Z1447,(R (R (R Z2618 u19 19) u35 35) u179 179),Z4042⟩,⟨Z581,(R (R (R Z1843 u4 4) u35 35) u164 164),Z2850,Z581⟩,⟨Z901,Z2169,(R u62 (R u57 Z3106 57) 62),Z901⟩,⟨(R u71 Z1174 71),(R u78 Z2362 78),(R u3 Z3895 3),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1579 u15 15) u23 23),Z2657,Z4072⟩,⟨(R u94 (R u78 Z697 78) 94),(R u37 Z1907 37),(R u57 Z2920 57),(R u94 (R u78 Z697 78) 94)⟩,⟨Z952,Z2225,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z952⟩,⟨(R u120 Z1226 120),Z2420,Z3942,(R u120 Z1226 120)⟩⟩,⟨⟨(R u78 Z472 78),Z1603,Z2700,Z4141⟩,⟨(R u78 Z787 78),(R u120 Z2051 120),(R u121 Z2936 121),(R u78 Z787 78)⟩,⟨Z1004,Z2251,Z3262,Z1004⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2482,Z3987,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1421,(R (R Z2563 u58 58) u178 178),Z4019⟩,⟨Z535,Z1755,(R u120 Z2795 120),Z535⟩,⟨(R u65 Z851 65),Z2135,(R u57 Z3011 57),(R u65 Z851 65)⟩,⟨Z1076,(R u101 Z2320 101),Z3665,Z1076⟩⟩,⟨⟨(R Z188 u67 67),(R u94 Z1531 94),Z2641,Z4049⟩,⟨Z596,Z1849,(R u120 Z2891 120),Z596⟩,⟨Z905,(R (R (R Z2194 u11 11) u35 35) u171 171),(R u57 Z3118 57),Z905⟩,⟨Z1193,(R u78 Z2373 78),(R u3 Z3905 3),Z1193⟩⟩,⟨⟨(R u71 Z370 71),Z1585,(R u60 Z2667 60),Z4105⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),(R u57 Z2924 57),(R u71 Z736 71)⟩,⟨(R Z964 u67 67),(R u60 Z2231 60),(R (R Z3233 u64 64) u191 191),(R Z964 u67 67)⟩,⟨(R u57 Z1239 57),(R Z2434 u103 103),Z3948,(R u57 Z1239 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2732 101),Z4148⟩,⟨Z794,Z2055,(R u121 Z2940 121),Z794⟩,⟨Z1017,Z2258,Z3300,Z1017⟩,⟨Z1338,Z2486,Z3993,Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1426,Z2589,Z4027⟩,⟨(R Z545 u67 67),(R Z1763 u97 97),(R (R (R Z2829 u23 23) u39 39) u56 56),(R Z545 u67 67)⟩,⟨Z877,Z2145,(R u57 Z3015 57),Z877⟩,⟨(R u71 Z1158 71),(R u62 Z2332 62),Z3752,(R u71 Z1158 71)⟩⟩,⟨⟨(R u78 Z287 78),(R u94 (R u78 Z1540 78) 94),Z2645,Z4057⟩,⟨(R u78 Z626 78),Z1867,(R u120 Z2903 120),(R u78 Z626 78)⟩,⟨Z910,Z2214,(R u121 Z3144 121),Z910⟩,⟨Z1213,(R (R Z2404 u15 15) u39 39),(R u3 Z3921 3),Z1213⟩⟩,⟨⟨(R u65 Z428 65),Z1590,(R u120 Z2679 120),Z4109⟩,⟨(R u71 Z748 71),(R u101 Z1937 101),(R u57 Z2928 57),(R u71 Z748 71)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u60 Z2235 60),Z3252,(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 Z1268 121),Z2463,Z3954,(R u121 Z1268 121)⟩⟩,⟨⟨Z482,(R u94 Z1647 94),(R u62 Z2758 62),Z4161⟩,⟨(R u78 Z798 78),Z2064,(R u121 Z2944 121),(R u78 Z798 78)⟩,⟨Z1021,Z2267,Z3415,Z1021⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),(R u121 Z2516 121),Z4000,(R (R (R Z1364 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z180,Z1437,Z2593,Z4034⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2839 120),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,⟨Z892,Z2165,(R u121 Z3039 121),Z892⟩,⟨(R u71 Z1167 71),(R u62 Z2346 62),Z3823,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1554,Z2650,Z4064⟩,⟨Z638,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2909 120),Z638⟩,⟨Z945,Z2220,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z945⟩,⟨(R u120 Z1221 120),Z2412,(R u3 Z3929 3),(R u120 Z1221 120)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u14 14),Z1595,(R u120 Z2686 120),Z4134⟩,⟨Z758,Z2011,(R u121 Z2932 121),Z758⟩,⟨Z997,(R u60 Z2240 60),Z3258,Z997⟩,⟨(R u121 Z1276 121),Z2472,Z3981,(R u121 Z1276 121)⟩⟩,⟨⟨Z486,(R (R Z1734 u2 2) u33 33),(R u62 Z2771 62),Z486⟩,⟨Z802,(R u121 Z2096 121),(R u121 Z2982 121),Z802⟩,⟨Z1050,(R Z2275 u124 124),Z3475,Z1050⟩,⟨Z1384,(R u121 Z2529 121),Z4008,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1391,Z2554,Z4016⟩,⟨Z526,Z1752,Z2786,Z526⟩,⟨(R u65 Z845 65),Z2117,(R u60 (R u57 Z3002 57) 60),(R u65 Z845 65)⟩,⟨(R Z1070 u69 69),(R u101 Z2310 101),Z3635,(R Z1070 u69 69)⟩⟩,⟨⟨Z185,(R (R Z1469 u30 30) u157 157),(R (R (R Z2619 u19 19) u35 35) u179 179),Z4043⟩,⟨Z593,(R (R Z1844 u4 4) u164 164),(R Z2858 u103 103),Z593⟩,⟨Z902,Z2170,(R u62 (R u57 Z3110 57) 62),Z902⟩,⟨(R u71 Z1175 71),Z2366,(R u3 Z3899 3),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1580,(R u60 Z2661 60),Z4073⟩,⟨(R u94 (R u78 Z698 78) 94),(R u37 Z1910 37),(R u57 Z2921 57),(R u94 (R u78 Z698 78) 94)⟩,⟨Z954,(R u60 Z2226 60),Z3211,Z954⟩,⟨(R u120 Z1227 120),Z2427,Z3943,(R u120 Z1227 120)⟩⟩,⟨⟨(R u78 Z473 78),Z1606,(R u37 Z2703 37),Z4142⟩,⟨(R u78 Z788 78),Z2052,(R u121 Z2937 121),(R u78 Z788 78)⟩,⟨Z1008,Z2253,Z3263,Z1008⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2483,Z3990,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1422,(R (R Z2565 u58 58) u178 178),Z4022⟩,⟨Z538,Z1758,Z2798,Z538⟩,⟨Z859,(R (R Z2138 u58 58) u170 170),(R u57 Z3012 57),Z859⟩,⟨Z1089,(R u101 Z2322 101),Z3666,Z1089⟩⟩,⟨⟨(R Z189 u67 67),(R u94 (R u78 Z1532 78) 94),Z2642,Z4050⟩,⟨Z597,Z1853,(R u120 Z2892 120),Z597⟩,⟨Z906,(R (R (R Z2195 u11 11) u35 35) u171 171),(R u57 Z3123 57),Z906⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R Z2376 u126 126),(R u3 Z3907 3),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩⟩,⟨⟨Z386,Z1586,(R u120 Z2674 120),Z4106⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),(R u57 Z2925 57),(R u71 Z739 71)⟩,⟨(R Z966 u67 67),Z2232,(R (R Z3234 u64 64) u191 191),(R Z966 u67 67)⟩,⟨(R u57 Z1242 57),Z2435,Z3951,(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z479 78),(R u94 Z1634 94),(R u101 Z2740 101),Z4152⟩,⟨(R u78 Z795 78),(R u120 Z2056 120),(R u121 Z2941 121),(R u78 Z795 78)⟩,⟨Z1018,Z2260,(R u120 Z3310 120),Z1018⟩,⟨Z1341,Z2487,Z3994,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1428,Z2590,Z4028⟩,⟨Z546,Z1799,(R u120 Z2833 120),Z546⟩,⟨Z879,Z2148,(R u121 Z3036 121),Z879⟩,⟨(R u71 Z1161 71),(R u62 Z2335 62),Z3754,(R u71 Z1161 71)⟩⟩,⟨⟨(R u78 Z288 78),(R u94 (R u78 Z1543 78) 94),Z2646,Z4058⟩,⟨(R u78 Z628 78),Z1868,(R u120 Z2906 120),(R u78 Z628 78)⟩,⟨Z911,Z2217,(R u121 Z3149 121),Z911⟩,⟨(R u120 Z1215 120),(R (R Z2406 u15 15) u39 39),(R u3 Z3923 3),(R u120 Z1215 120)⟩⟩,⟨⟨Z436,Z1591,(R u120 Z2680 120),Z4113⟩,⟨(R u71 Z749 71),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z749 71)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2236,Z3253,(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 Z1270 121),Z2464,Z3955,(R u121 Z1270 121)⟩⟩,⟨⟨(R u78 Z483 78),Z1657,Z2760,(R u78 Z483 78)⟩,⟨(R u78 Z799 78),(R u57 Z2067 57),(R u121 Z2945 121),(R u78 Z799 78)⟩,⟨Z1022,(R Z2270 u124 124),Z3420,Z1022⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u121 Z2519 121),Z4001,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z181,(R Z1442 u124 124),Z2594,Z4035⟩,⟨Z574,Z1818,(R u120 Z2841 120),Z574⟩,⟨Z894,Z2166,(R u121 Z3040 121),Z894⟩,⟨(R u71 Z1169 71),(R Z2351 u14 14),Z3854,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1557,Z2651,Z4067⟩,⟨(R Z651 u69 69),(R u101 Z1891 101),(R u120 Z2910 120),(R Z651 u69 69)⟩,⟨Z947,Z2221,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z947⟩,⟨(R u120 Z1223 120),Z2414,(R u3 Z3937 3),(R u120 Z1223 120)⟩⟩,⟨⟨(R u78 Z467 78),Z1597,Z2689,Z4135⟩,⟨Z777,Z2048,(R u121 Z2933 121),Z777⟩,⟨Z999,(R u60 Z2242 60),Z3259,Z999⟩,⟨(R u121 Z1277 121),Z2477,Z3982,(R u121 Z1277 121)⟩⟩,⟨⟨Z520,(R (R Z1737 u2 2) u33 33),(R u62 Z2773 62),Z520⟩,⟨Z803,(R u121 Z2100 121),(R (R Z2998 u124 124) u126 126),Z803⟩,⟨Z1054,Z2276,Z3548,Z1054⟩,⟨Z1386,(R u121 Z2532 121),Z4009,Z1386⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
