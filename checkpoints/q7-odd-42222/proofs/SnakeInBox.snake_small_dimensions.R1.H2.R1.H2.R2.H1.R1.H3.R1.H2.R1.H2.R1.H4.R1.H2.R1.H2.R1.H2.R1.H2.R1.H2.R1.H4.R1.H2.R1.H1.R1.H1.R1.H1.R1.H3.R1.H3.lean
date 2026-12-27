import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 1728595) (lf 8121147495)) (node (node (lf 82209907429036952849055752) (lf 116558433779736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 101717107957927) (lf 6241869851) (lf 17114800369)) (node (node (lf 120409073885339) (lf 105565196386356) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956063) (lf 59930162274341) (lf 3326247)) (node (node (lf 55528088969221) (lf 14362001475) (lf 55528088969221) (lf 55528088969221)) (lf 44535120437257) (lf 130307900350637) (lf 3375445))) (node (node (node (lf 78582687194285503361908741) (lf 10470088732) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695639569) (lf 1531274456545771588) (lf 16577781975)) (node (node (lf 46732801122309) (lf 13087506460) (lf 46732801122309) (lf 46732801122309)) (lf 101717107875993) (lf 53332555767885) (lf 1144050660901912768)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 108203214755541699262988326) (lf 3424565)) (node (node (lf 127005875364007) (lf 13422420040) (lf 127005875364007) (lf 127005875364007)) (lf 630851) (lf 69826572574827) (lf 3342687))) (node (node (node (lf 40134925950981) (lf 13422362631) (lf 40134925950981) (lf 40134925950981)) (lf 132503030800529) (lf 1761367) (lf 8523833435)) (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124557991190806554) (lf 1826911) (lf 3547567)) (node (node (lf 53328528793625) (lf 13087752250) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 66528037642341) (lf 3375425)) (node (node (lf 10920940888539839889416) (lf 15435874383) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315529805) (lf 62129856946225) (lf 3424615))) (node (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (lf 3557072917) (lf 136904298930391) (lf 69826975227999)) (node (node (lf 1261025489527685128) (lf 102266124582956) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362510365) (lf 53332689952801) (lf 3424537)) (node (node (lf 106113677861009) (lf 12885549120) (lf 106113677861009) (lf 106113677861009)) (lf 125908377247941) (lf 16040960235) (lf 3457353)) (node (node (lf 128654538801323) (lf 136353804124246) (lf 128654538801323) (lf 128654538801323)) (lf 1695943) (lf 1007715) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 6107619411) (lf 8523800663)) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (lf 9076653869361651925158) (lf 14967087323) (lf 17114603713)) (node (node (lf 2214830101) (lf 12080242740) (lf 2214830101) (lf 2214830101)) (lf 69823216705583) (lf 13134568224772871192612) (lf 3457321)) (node (node (lf 1368103) (lf 15301640259) (lf 1368103) (lf 1368103)) (lf 12101532530700077023240) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 8121139304)) (node (node (lf 117110136348821) (lf 117658213859356) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184565) (lf 53332555702301) (lf 3219847)) (node (node (lf 4228112407) (lf 12214460470) (lf 4228112407) (lf 4228112407)) (lf 9371810785588483047582) (lf 130857387475110) (lf 3359031)) (node (node (lf 1384489) (lf 125357748158536) (lf 1384489) (lf 1384489)) (lf 876611) (lf 69826572574767) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 3959857203) (lf 12618104422856248573974) (lf 16980599003)) (node (node (lf 100615985504407) (lf 11274936360) (lf 100615985504407) (lf 100615985504407)) (lf 1126004372998013082) (lf 53332690001951) (lf 3162383)) (node (node (lf 53330676293661) (lf 116560715481146) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 57731139051561) (lf 3506497)) (node (node (lf 101166882300070) (lf 117661971955796) (lf 101166882300070) (lf 101166882300070)) (lf 7315628109) (lf 13577312605488510992464) (lf 3211625))) (node (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 101167217918100) (lf 136904298930389) (lf 14093884496544902529118)) (node (node (lf 119309428007061) (lf 109962706092076) (lf 119309428007061) (lf 119309428007061)) (lf 8389140509) (lf 12986944728738600452128) (lf 3195163)) (node (node (lf 2885984291) (lf 125357211287616) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 68726792478821) (lf 3195211)) (node (node (lf 96768634470540) (lf 126458870415456) (lf 96768634470540) (lf 96768634470540)) (lf 53331750395977) (lf 811059) (lf 3457393)))) (node (node (node (node (lf 1589382) (lf 3408255) (lf 1589382) (lf 1589382)) (lf 35737416622121) (lf 14698586323) (lf 7986667575)) (node (node (lf 46730922074131) (lf 139648178307096) (lf 46730922074131) (lf 46730922074131)) (lf 9076653868811560468630) (lf 14967070931) (lf 16980517089)) (node (node (lf 85837127537679366701088780) (lf 123157382692916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 96111964126363120197550110) (lf 15839568068) (lf 3309867)) (node (node (lf 56628003282983) (lf 16107044931) (lf 56628003282983) (lf 56628003282983)) (lf 119310502125705) (lf 139104127590605) (lf 3424599))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 106114751766697) (lf 121510599237781) (lf 991336)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 139103053766869) (lf 3285391)) (node (node (lf 10671579287) (lf 125356540198966) (lf 10671579287) (lf 10671579287)) (lf 1441187619047604256) (lf 62129454243941) (lf 3506487)) (node (node (lf 26940786663433) (lf 138551887888456) (lf 26940786663433) (lf 26940786663433)) (lf 1794253) (lf 110620845065368920025317422) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 3691405347) (lf 8191327264458147414166) (lf 16846119099)) (node (node (lf 963857191877664902) (lf 125355600674856) (lf 963857191877664902) (lf 963857191877664902)) (lf 4362559517) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 53330676293649) (lf 126456320278586) (lf 53330676293649) (lf 53330676293649)) (lf 55530236715013) (lf 108807751488355205487820872) (lf 3195205)) (node (node (lf 101166882300040) (lf 131955623329876) (lf 101166882300040) (lf 101166882300040)) (lf 13758931085) (lf 13577312604388730732592) (lf 3178861))) (node (node (node (lf 927837191354318982) (lf 98966247473176) (lf 927837191354318982) (lf 927837191354318982)) (lf 30239992635415) (lf 136903762026649) (lf 14093884494345342271550)) (node (node (lf 7969822190145161576596) (lf 125355869110316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8388976669) (lf 8302034753247350751392) (lf 3440925)) (node (node (lf 87650737709102135901454371) (lf 138551351017536) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98531217821735768159698950) (lf 68727060930637) (lf 3342667)) (node (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 62127843418129) (lf 2023635) (lf 3359091)))) (node (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 51132995625029) (lf 16712130743)) (node (node (lf 29138736029701) (lf 100066027552796) (lf 29138736029701) (lf 29138736029701)) (lf 136901614297269) (lf 53332555817045) (lf 16711950529)) (node (node (lf 720662262378037388) (lf 136351522422836) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691372719) (lf 1892455) (lf 3211569)) (node (node (lf 88859811084653856798556166) (lf 16912449603) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 972888033719779464) (lf 9298240007368016167084) (lf 3359067))) (node (node (node (lf 22541129293829) (lf 12886007872) (lf 22541129293829) (lf 22541129293829)) (lf 132504104607917) (lf 990910679573217428) (lf 2056315)) (node (node (lf 30238650343447) (lf 94569274638376) (lf 30238650343447) (lf 30238650343447)) (lf 7084382990303170461848) (lf 139103053717661) (lf 3449251)) (node (node (lf 14966579351) (lf 138550679928886) (lf 14966579351) (lf 14966579351)) (lf 565315) (lf 66528037642343) (lf 3277117)) (node (node (lf 57727112224777) (lf 14362001487) (lf 57727112224777) (lf 57727112224777)) (lf 1925339) (lf 8855513644349823500462) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 15435874311) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 9076798001593970114710) (lf 16980484317)) (node (node (lf 13745439023113) (lf 138549740404776) (lf 13745439023113) (lf 13745439023113)) (lf 8389091381) (lf 9371954918371161129118) (lf 3227927)) (node (node (lf 88521223381137) (lf 139650460008506) (lf 88521223381137) (lf 88521223381137)) (lf 97926681079912863791333380) (lf 7315742763) (lf 3342663)) (node (node (lf 10994736874783114616866) (lf 123159664394326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 647239) (lf 1007735) (lf 3211631))) (node (node (node (lf 3288473609) (lf 10201096216) (lf 3288473609) (lf 3288473609)) (lf 11437512784544503578662) (lf 136903761928345) (lf 17114833145)) (node (node (lf 1269787) (lf 138550008840236) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 6913024035) (lf 3178789)) (node (node (lf 29140078370853) (lf 1597519) (lf 29140078370853) (lf 29140078370853)) (lf 8486466157489704943750) (lf 110016824881924623630434348) (lf 3260753)) (node (node (lf 4228243495) (lf 138553766936676) (lf 4228243495) (lf 4228243495)) (lf 62128917192721) (lf 1728691) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 5839167571) (lf 8121147479)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 105015777091751) (lf 6376087579) (lf 17114800353)) (node (node (lf 119857371906203) (lf 12080144436) (lf 119857371906203) (lf 119857371906203)) (lf 34638576148527) (lf 13134568226422340206660) (lf 3375401)) (node (node (lf 55528894341157) (lf 14362894422) (lf 55528894341157) (lf 55528894341157)) (lf 12101532530700077023300) (lf 139104127639725) (lf 3391829))) (node (node (node (lf 1105927) (lf 11274616839) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 1531274456545771540) (lf 16577781943)) (node (node (lf 99516339658901) (lf 109961632350236) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 68725987057749) (lf 3162371)) (node (node (lf 2214846487) (lf 12214362166) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 108203214782563847118569510) (lf 3473717)) (node (node (lf 819750800968704134) (lf 116561655005256) (lf 819750800968704134) (lf 819750800968704134)) (lf 745549) (lf 62129856929839) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 13422878792) (lf 22541666230281) (lf 22541666230281)) (lf 8855301943827497287824) (lf 12618104422856248672326) (lf 8523833403)) (node (node (lf 84022336846697872777953286) (lf 11274838056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855786745484361882) (lf 53332690034775) (lf 3178761)) (node (node (lf 53330676293663) (lf 109963645616186) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 62129454227529) (lf 3408193)) (node (node (lf 10920940892388331929608) (lf 16107044943) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5436448781) (lf 62129856913457) (lf 3457383))) (node (node (node (lf 253959) (lf 16644104312) (lf 253959) (lf 253959)) (lf 1387137825643986964) (lf 136903762043081) (lf 69826975227967)) (node (node (lf 1261025489527668744) (lf 105564659515436) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8389140533) (lf 53332555735073) (lf 3473689)) (node (node (lf 123708011454617) (lf 116561118134336) (lf 123708011454617) (lf 123708011454617)) (lf 954875284611965122) (lf 15906726059) (lf 3490121)) (node (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (lf 1827023) (lf 1007699) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 5839151123) (lf 8523800631)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 9076653869361651925142) (lf 14832853203) (lf 16980582641)) (node (node (lf 6241394717) (lf 13893009460) (lf 6241394717) (lf 6241394717)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3506473)) (node (node (lf 30239321546787) (lf 15302418532) (lf 30239321546787) (lf 30239321546787)) (lf 12101532530700077006856) (lf 139104396091597) (lf 3539285))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 119311307530437) (lf 8121139304)) (node (node (lf 98966516727957) (lf 123155772080156) (lf 98966516727957) (lf 98966516727957)) (lf 101716973658265) (lf 68725987057693) (lf 3227907)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (lf 1581121) (lf 135255433986214) (lf 3408183)) (node (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (lf 876635) (lf 69826438324327) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 14228185172) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3557187619) (lf 119311441748167) (lf 16980598971)) (node (node (lf 118209782161559) (lf 116559507521576) (lf 118209782161559) (lf 118209782161559)) (lf 1126002723126591642) (lf 69825498701855) (lf 3211535)) (node (node (lf 35736342700049) (lf 117660227125306) (lf 35736342700049) (lf 35736342700049)) (lf 55530505183301) (lf 66528037642281) (lf 3522881)) (node (node (lf 96768366002312) (lf 123159530176596) (lf 96768366002312) (lf 96768366002312)) (lf 14027432133) (lf 13577312605488510992432) (lf 3228009))) (node (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 12148162708) (lf 123709622493337) (lf 14093884496544902529086)) (node (node (lf 119309428072601) (lf 116559775957036) (lf 119309428072601) (lf 119309428072601)) (lf 3557138461) (lf 1585320401457250336) (lf 3244315)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (lf 56630687899719) (lf 68727060930661) (lf 3244363)) (node (node (lf 129754184655018) (lf 131956428636256) (lf 129754184655018) (lf 129754184655018)) (lf 62127843418185) (lf 679987) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 62125695688745) (lf 14698602707) (lf 17114800375)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719541) (lf 14967070875) (lf 16980517057)) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405495) (lf 1876164) (lf 3391789)) (node (node (lf 56628540153895) (lf 16107724912) (lf 56628540153895) (lf 56628540153895)) (lf 972891882211819716) (lf 139104127590573) (lf 3473751))) (node (node (node (lf 1630343) (lf 12482723847) (lf 1630343) (lf 1630343)) (lf 97318390276241) (lf 119311307415701) (lf 16712130777)) (node (node (lf 17044108140563) (lf 136349911810076) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184553) (lf 121510733455517) (lf 3326211)) (node (node (lf 12819095707) (lf 126456051843126) (lf 12819095707) (lf 12819095707)) (lf 12953460897) (lf 66527500755045) (lf 3522871)) (node (node (lf 57727649128487) (lf 139651399532616) (lf 57727649128487) (lf 57727649128487)) (lf 1925325) (lf 132507192090855) (lf 3391845))) (node (node (node (lf 756688309946753158) (lf 15033491552) (lf 756688309946753158) (lf 756688309946753158)) (lf 3691405331) (lf 9076798002144061571222) (lf 2072701)) (node (node (lf 963870386419851398) (lf 126455112319016) (lf 963870386419851398) (lf 963870386419851398)) (lf 8389140539) (lf 140202833862871) (lf 3326223)) (node (node (lf 87045020344130017658339344) (lf 131953878499386) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042086981) (lf 108807751456828358694338600) (lf 3227973)) (node (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 15906611405) (lf 16175194349) (lf 3309933))) (node (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 34638307581975) (lf 136904298930377) (lf 17114718431)) (node (node (lf 7969822186296669536392) (lf 126455380754476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658900732827557789724) (lf 6913040483) (lf 3178785)) (node (node (lf 29139809902627) (lf 139650862661696) (lf 29139809902627) (lf 29139809902627)) (lf 127008023060679) (lf 68727060930605) (lf 3178833)) (node (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 62128917192777) (lf 2023603) (lf 3391859)))) (node (node (node (node (lf 2483200005) (lf 10200743943) (lf 2483200005) (lf 2483200005)) (lf 62126769446957) (lf 51132995624981) (lf 17114783975)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 106115288719529) (lf 68725987057755) (lf 1144052860462170336)) (node (node (lf 990879889489084564) (lf 138550545711156) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115691372703) (lf 61029808136231) (lf 3309873)) (node (node (lf 88859811120685952352403462) (lf 16913031292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 972891882211819656) (lf 9298240007367613317292) (lf 3277149))) (node (node (node (lf 40133315338245) (lf 1597447) (lf 40133315338245) (lf 40133315338245)) (lf 132503030833297) (lf 972894631594852500) (lf 8523849851)) (node (node (lf 47830836387863) (lf 98967321215016) (lf 47830836387863) (lf 47830836387863)) (lf 9150449853405433495704) (lf 139103053652125) (lf 3482023)) (node (node (lf 14966841503) (lf 139650191573046) (lf 14966841503) (lf 14966841503)) (lf 581699) (lf 62129454243913) (lf 3326269)) (node (node (lf 57727649128457) (lf 15033172047) (lf 57727649128457) (lf 57727649128457)) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 3539301))) (node (node (node (lf 139271) (lf 15436144742) (lf 139271) (lf 139271)) (lf 12550856883) (lf 123709622509781) (lf 139105000063196)) (node (node (lf 18143619751945) (lf 139649252048936) (lf 18143619751945) (lf 18143619751945)) (lf 8389091373) (lf 1843297) (lf 3277079)) (node (node (lf 106113677893785) (lf 12885450816) (lf 106113677893785) (lf 106113677893785)) (lf 117111747322053) (lf 7449960547) (lf 3375433)) (node (node (lf 10994736881380318609451) (lf 125358687682646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 778319) (lf 974947) (lf 3244399))) (node (node (node (lf 5435957257) (lf 13087473688) (lf 5435957257) (lf 5435957257)) (lf 11437512784544503578646) (lf 9150593986187843240136) (lf 17114833137)) (node (node (lf 10404224882845128286226) (lf 139649520484396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738356211743) (lf 7181459491) (lf 3211559)) (node (node (lf 55528357437477) (lf 1695939) (lf 55528357437477) (lf 55528357437477)) (lf 1646665) (lf 110016824868412175078228012) (lf 3342673)) (node (node (lf 7449468967) (lf 139653278580836) (lf 7449468967) (lf 7449468967)) (lf 101553310987325458780586000) (lf 137455463973042) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 6107603027) (lf 8121147447)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 101717107859607) (lf 6107586587) (lf 17114800321)) (node (node (lf 119859250970779) (lf 13087703092) (lf 119859250970779) (lf 119859250970779)) (lf 34638576148511) (lf 13134568226422340206628) (lf 3408169)) (node (node (lf 55528894275589) (lf 15033172035) (lf 55528894275589) (lf 55528894275589)) (lf 12101424440460528091144) (lf 139104396091621) (lf 3424597))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 91880723694654925561987088) (lf 1531270608053633044) (lf 16577650871)) (node (node (lf 117108525703317) (lf 10469629980) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 53332555767837) (lf 3187075)) (node (node (lf 4228128799) (lf 13087719478) (lf 4228128799) (lf 4228128799)) (lf 7084410014100092207262) (lf 135255904018630) (lf 3506485)) (node (node (lf 1035923583082487942) (lf 117661166649416) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 876621) (lf 69826572574823) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 1105999) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 12618104422856248672278) (lf 17114833147)) (node (node (lf 84023517438318590189256710) (lf 13087604776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1126004372998078634) (lf 69825498701915) (lf 3211529)) (node (node (lf 35736342732825) (lf 12482895930) (lf 35736342732825) (lf 35736342732825)) (lf 1728707) (lf 62129454227497) (lf 3440961)) (node (node (lf 10920940892388331913224) (lf 16912449615) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 6241755205) (lf 62129856716849) (lf 3506535))) (node (node (node (lf 9961593105864873607174) (lf 16912449543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349513906) (lf 119311441666201) (lf 69826975096895)) (node (node (lf 119307280507029) (lf 11543273516) (lf 119307280507029) (lf 119307280507029)) (lf 4362444829) (lf 1585320401457348688) (lf 3490073)) (node (node (lf 8265006124671624773776) (lf 117660629778496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1026932878649893058) (lf 1941613) (lf 3539273)) (node (node (lf 90673421184014633310388236) (lf 139652339056726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1958095) (lf 1007667) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 102157552558725185994768402) (lf 7986798679)) (node (node (lf 15944596496403) (lf 136349643374616) (lf 15944596496403) (lf 15944596496403)) (lf 9076626847213796245654) (lf 16846135515) (lf 16980582625)) (node (node (lf 51129237020685) (lf 116560312827956) (lf 51129237020685) (lf 51129237020685)) (lf 69823216672815) (lf 15839568068) (lf 3522857)) (node (node (lf 56627600613411) (lf 15435874371) (lf 56627600613411) (lf 56627600613411)) (lf 114912455614661) (lf 139104396091565) (lf 3359063))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 106114751783081) (lf 117112149942421) (lf 991350)) (node (node (lf 116558702772373) (lf 125354795368476) (lf 116558702772373) (lf 116558702772373)) (lf 136901614280873) (lf 68725718556749) (lf 3252619)) (node (node (lf 6375858207) (lf 117659958689846) (lf 6375858207) (lf 6375858207)) (lf 4362592305) (lf 1108016365720617126) (lf 3424567)) (node (node (lf 22542605918217) (lf 131954818023496) (lf 22542605918217) (lf 22542605918217)) (lf 12175328519692063703106) (lf 69826438324271) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 14362001415) (lf 92919001391241) (lf 92919001391241)) (lf 3557187603) (lf 119311441649815) (lf 17114816699)) (node (node (lf 118209782210711) (lf 117659019165736) (lf 118209782210711) (lf 118209782210711)) (lf 4362559541) (lf 69825364451415) (lf 3244303)) (node (node (lf 53328528744465) (lf 123157785346106) (lf 53328528744465) (lf 53328528744465)) (lf 55531042054213) (lf 62129453998121) (lf 3547567)) (node (node (lf 101166412513416) (lf 125358553464916) (lf 101166412513416) (lf 101166412513416)) (lf 15906513101) (lf 13577312605488510795824) (lf 3359083))) (node (node (node (lf 1302663) (lf 85772107743256) (lf 1302663) (lf 1302663)) (lf 12349513876) (lf 136903762026697) (lf 14093884496544902398014)) (node (node (lf 6789122479188201341064) (lf 117659287601196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389042221) (lf 1585320401323032608) (lf 3277083)) (node (node (lf 6644097059) (lf 131954281152576) (lf 6644097059) (lf 6644097059)) (lf 98530627489893313900199942) (lf 62129722662989) (lf 3260747)) (node (node (lf 129753983303820) (lf 136354475212896) (lf 129753983303820) (lf 129753983303820)) (lf 62128917192781) (lf 13651140118577370775602) (lf 3506545)))) (node (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 981902380739748034) (lf 16712130791)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974313) (lf 14698569883) (lf 16712081633)) (node (node (lf 88521223397517) (lf 126455917625396) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405487) (lf 15839568068) (lf 3457327)) (node (node (lf 56628540137507) (lf 16643981379) (lf 56628540137507) (lf 56628540137507)) (lf 7969930299079227113608) (lf 130307497500845) (lf 3490135))) (node (node (node (lf 1122313) (lf 12483354682) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 121510330671253) (lf 16711884985)) (node (node (lf 30238247673875) (lf 138548935098396) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184537) (lf 139103322218709) (lf 3350935)) (node (node (lf 14966579355) (lf 131953610063926) (lf 14966579355) (lf 14966579355)) (lf 869299194036617376) (lf 57731273498697) (lf 3359035)) (node (node (lf 57727112241161) (lf 14227767375) (lf 57727112241161) (lf 57727112241161)) (lf 1794243) (lf 140203907735783) (lf 3424613))) (node (node (node (lf 900803498022609030) (lf 15301640199) (lf 900803498022609030) (lf 900803498022609030)) (lf 3959840803) (lf 9076770979996205891734) (lf 8389501021)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (lf 3959857197) (lf 140202699612375) (lf 3490065)) (node (node (lf 106113677910173) (lf 136351925076026) (lf 106113677910173) (lf 106113677910173)) (lf 55531042021381) (lf 1925227) (lf 3211591)) (node (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 15906480269) (lf 16174948529) (lf 3342701))) (node (node (node (lf 1140957193) (lf 102264782405656) (lf 1140957193) (lf 1140957193)) (lf 65425170161703) (lf 123709622395033) (lf 17114718399)) (node (node (lf 7969822190145161576584) (lf 131952938975276) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1564735) (lf 7181475939) (lf 3391779)) (node (node (lf 55528088969251) (lf 13422362691) (lf 55528088969251) (lf 55528088969251)) (lf 7896134315035445444742) (lf 68726792429645) (lf 3211601)) (node (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 53331750363153) (lf 2056403) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 10201653272) (lf 4630683653) (lf 4630683653)) (lf 35737416572945) (lf 46734814781461) (lf 17114783959)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719513) (lf 53332555816989) (lf 1144052860462039232)) (node (node (lf 990879889489084556) (lf 139650057355316) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200686117047) (lf 108203214782563847118798918) (lf 3375413)) (node (node (lf 100617059377319) (lf 17046683715) (lf 100617059377319) (lf 100617059377319)) (lf 972891882211803272) (lf 1957999) (lf 3277151))) (node (node (node (lf 22541666164741) (lf 1105987) (lf 22541666164741) (lf 22541666164741)) (lf 106114751733905) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 47832447000599) (lf 100066832859176) (lf 47832447000599) (lf 47832447000599)) (lf 9150449853405299277976) (lf 9298167940976811344076) (lf 3514795)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (lf 680003) (lf 62129454243881) (lf 3277119)) (node (node (lf 10920688686960707141640) (lf 15034081376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5436448837) (lf 1974385) (lf 3359079))) (node (node (node (lf 253969) (lf 16107044871) (lf 253969) (lf 253969)) (lf 1482805) (lf 119311441764553) (lf 2089087)) (node (node (lf 1261025489527685140) (lf 98967589650476) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8389091357) (lf 53332690051153) (lf 3375385)) (node (node (lf 123705863938201) (lf 13087801408) (lf 123705863938201) (lf 123705863938201)) (lf 125907840344261) (lf 7449960491) (lf 3408201)) (node (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 909391) (lf 974931) (lf 3285391))) (node (node (node (lf 5436088337) (lf 109961363914776) (lf 5436088337) (lf 5436088337)) (lf 11437512780695877238806) (lf 8265118743802991411352) (lf 17114833121)) (node (node (lf 10404368998033204142098) (lf 100067638165556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956087) (lf 1876069) (lf 3227943)) (node (node (lf 29139809902597) (lf 14227767363) (lf 29139809902597) (lf 29139809902597)) (lf 44535120453701) (lf 139104396091627) (lf 3227987)) (node (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 101553901283135817486237712) (lf 2023543) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 11745452199) (lf 138554572243056) (lf 11745452199) (lf 11745452199)) (lf 5704933395) (lf 8523800679)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 7010591510958326464662) (lf 104576584825608357357961242) (lf 17114734785)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 13134550210374361710628) (lf 3424553)) (node (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12101532526851584983048) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 188423) (lf 11543085063) (lf 188423) (lf 188423)) (lf 91882494582086001678942224) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 68725987057741) (lf 3195139)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 9371810785588751483038) (lf 135255904018598) (lf 3522869)) (node (node (lf 1035927981531652230) (lf 123158724870216) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 745539) (lf 62129856897071) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 1695879) (lf 40134926016521) (lf 40134926016521)) (lf 3691421747) (lf 12618104419007622332438) (lf 16980599019)) (node (node (lf 84023517546408279781031942) (lf 109962437656616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1126004372998078618) (lf 69825498701911) (lf 3227913)) (node (node (lf 53328528777241) (lf 13893058618) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 66527500738601) (lf 3473729)) (node (node (lf 828759099802173576) (lf 17046683727) (lf 828759099802173576) (lf 828759099802173576)) (lf 7315497029) (lf 62129722499121) (lf 3539303))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (lf 101167217918100) (lf 136903762043033) (lf 69826438225983)) (node (node (lf 119307280507017) (lf 13087637548) (lf 119307280507017) (lf 119307280507017)) (lf 8389140525) (lf 1585320401457348640) (lf 3522841)) (node (node (lf 2617548835) (lf 123158187999296) (lf 2617548835) (lf 2617548835)) (lf 1026937276964839618) (lf 62129722712165) (lf 3162443)) (node (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 811091) (lf 3441009)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 14430150867) (lf 7986798647)) (node (node (lf 29138736029715) (lf 138548666662936) (lf 29138736029715) (lf 29138736029715)) (lf 9076653869361651826838) (lf 14832853147) (lf 16980582593)) (node (node (lf 6241361941) (lf 117659824472116) (lf 6241361941) (lf 6241361941)) (lf 69823216672799) (lf 1933541) (lf 3195179)) (node (node (lf 30239724216359) (lf 15436636262) (lf 30239724216359) (lf 30239724216359)) (lf 119310502125765) (lf 132507057627309) (lf 3408215))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 121510599237829) (lf 8121139304)) (node (node (lf 116560313417877) (lf 126454307012636) (lf 116560313417877) (lf 116560313417877)) (lf 136901614280857) (lf 105181121517887267174711324) (lf 3260675)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 4362592289) (lf 1108016365720617126) (lf 3473719)) (node (node (lf 57727112241189) (lf 136352864600136) (lf 57727112241189) (lf 57727112241189)) (lf 1679555) (lf 69826438291503) (lf 3539297))) (node (node (node (lf 110512261177481) (lf 14362402902) (lf 110512261177481) (lf 110512261177481)) (lf 3959873587) (lf 9076798002144061571270) (lf 16846250171)) (node (node (lf 819742003801809030) (lf 123156577386536) (lf 819742003801809030) (lf 819742003801809030)) (lf 4362559533) (lf 69825364418591) (lf 3260687)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (lf 46734143692805) (lf 66527500509225) (lf 3178821)) (node (node (lf 828759099802173576) (lf 126458065109076) (lf 828759099802173576) (lf 828759099802173576)) (lf 15906480325) (lf 13577312605488242360368) (lf 3391851))) (node (node (node (lf 1433735) (lf 92369177608216) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 119311307448473) (lf 14093884496544365527102)) (node (node (lf 7969714099905612644488) (lf 123156845821996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389042205) (lf 15101206689) (lf 3326235)) (node (node (lf 6644129827) (lf 136352327729216) (lf 6644129827) (lf 6644129827)) (lf 98531217785703672605851654) (lf 62129722662957) (lf 3293515)) (node (node (lf 129754184654988) (lf 138553498501216) (lf 129754184654988) (lf 129754184654988)) (lf 53331750395921) (lf 2056439) (lf 3539313)))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (lf 35737416605737) (lf 1744981) (lf 16712130775)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 1810525) (lf 16712081601)) (node (node (lf 86322065875085) (lf 131953475846196) (lf 86322065875085) (lf 86322065875085)) (lf 106115691405471) (lf 15839568068) (lf 3178801)) (node (node (lf 56628540203047) (lf 16644595832) (lf 56628540203047) (lf 56628540203047)) (lf 936859236700815496) (lf 139104127393965) (lf 3539287))) (node (node (node (lf 13745036271621) (lf 12885426183) (lf 13745036271621) (lf 13745036271621)) (lf 106114751766673) (lf 990910679573217476) (lf 136905708208312)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 136901614182553) (lf 123709890928797) (lf 3416479)) (node (node (lf 12819095703) (lf 136351656640566) (lf 12819095703) (lf 12819095703)) (lf 1597507) (lf 57731273498665) (lf 3391803)) (node (node (lf 26940786647049) (lf 14228774996) (lf 26940786647049) (lf 26940786647049)) (lf 1925315) (lf 140203773485287) (lf 3457381))) (node (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (lf 12282405043) (lf 9076798002144061472918) (lf 1711436586065690716)) (node (node (lf 18143619768341) (lf 136350717116456) (lf 18143619768341) (lf 18143619768341)) (lf 3959857181) (lf 8265145767599913156766) (lf 3211543)) (node (node (lf 106113677910169) (lf 138550948364346) (lf 106113677910169) (lf 106113677910169)) (lf 97926090784102505085681668) (lf 7449976939) (lf 3227975)) (node (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 663631) (lf 1085498367919390896) (lf 3162479))) (node (node (node (lf 2214731785) (lf 105563317338136) (lf 2214731785) (lf 2214731785)) (lf 11437260579116744491030) (lf 136904298930329) (lf 9408965512754617893054)) (node (node (lf 7969822190145161560200) (lf 136350985551916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356244535) (lf 6778806307) (lf 3522851)) (node (node (lf 55528894275619) (lf 13423370312) (lf 55528894275619) (lf 55528894275619)) (lf 8486430125394151096454) (lf 110016382146554406048989228) (lf 3244369)) (node (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (lf 62127843385361) (lf 2056371) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (lf 62126769446953) (lf 51132995510293) (lf 17114783927)) (node (node (lf 46732801187861) (lf 10469531676) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184567) (lf 68725718605909) (lf 1144052859925168320)) (node (node (lf 990879889489035404) (lf 102266795671606) (lf 990879889489035404) (lf 990879889489035404)) (lf 105015911309487) (lf 108203214782563847118798886) (lf 3391797)) (node (node (lf 127005875314855) (lf 17047249022) (lf 127005875314855) (lf 127005875314855)) (lf 647245) (lf 62129856929895) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 1597575) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607913) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 47832446984211) (lf 102265856147496) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 9298167940976811278492) (lf 3522821)) (node (node (lf 35736342749209) (lf 12482797626) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 57731273269289) (lf 3350935)) (node (node (lf 10920940892388331929636) (lf 15301640271) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 6241787981) (lf 62129856946257) (lf 3408231))) (node (node (node (lf 385041) (lf 16107233392) (lf 385041) (lf 385041)) (lf 3557187621) (lf 136903762043093) (lf 69827243663455)) (node (node (lf 1261021641035644936) (lf 100067101294636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362510381) (lf 53332690051105) (lf 3408153)) (node (node (lf 106113677893777) (lf 109964048269376) (lf 106113677893777) (lf 106113677893777)) (lf 125908377215173) (lf 109412288176133265261609002) (lf 3424585)) (node (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 1712335) (lf 974899) (lf 3309935))) (node (node (node (lf 5436219409) (lf 13892780056) (lf 5436219409) (lf 5436219409)) (lf 11437512784544503480342) (lf 6376104027) (lf 17114833089)) (node (node (lf 102815008792731) (lf 102266661453876) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956079) (lf 57731139018789) (lf 3309863)) (node (node (lf 55528894308389) (lf 14228676692) (lf 55528894308389) (lf 55528894308389)) (lf 40136939708425) (lf 139104127639781) (lf 3277139)) (node (node (lf 91277957943850287122169894) (lf 136354877866086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8855446076609906966672) (lf 8523817079) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da507c5f304c9 0x130c2734a1186be 0x17ac13d449d893a 0x30426482fb088a) (w 0x65c2d3851e85f7 0x147c2f482788993 0xab431b4a138326 0x1b243fd8716942b)) (q (w 0x285e03282270e2f 0x9ea50cc8030e3d 0x1ad43594a1b8e52 0x1ae439046b3801e) (w 0x28762b2850e8e43 0xeb435587f70ed5 0x22c1354a1f801e 0x288e2c2850e9443))) (q (q (w 0x1d2a512c8030f05 0x83c0e54a278d82 0x1fac3db4a29806a 0x28b628287231457) (w 0x1aae00786ad0d55 0x19435387fd0d95 0x1fe43a24a2f801e 0x25de4bb80109463)) (q (w 0x203c3944a339086 0x1ef251bc741146b 0x28e63d887bd901e 0x1e2a51dc8031001) (w 0x1af43c44a3d8d82 0x29062c4850e947f 0x1ad603286b50da5 0xaac13646d38eb2)))) (q (q (q (w 0x7ba522c0a71487 0x2a41354a4780b2 0x1b243fd86c29493 0x17b2361c0650096) (w 0x28fc39247f18fe2 0x293640186de9497 0x103c2274a4f8e3e 0x294e360872694a3)) (q (w 0x17ea52ac80f0e81 0x1fe43c84a578822 0x111452dc81314b3 0x297e0cf852a94bb) (w 0x204c396c7f90e59 0x298e29389aa94c3 0x19a2532c6c11031 0x192c2fd4a678982))) (q (q (w 0x29ae12b828a94d3 0x204a536c25704c9 0x2032537c7c10ff2 0x11c431b4a71901e) (w 0x12940a484e694e7 0x1cce360873294eb 0x1f0253bc6170c6d 0x186431b47c18ff2)) (q (w 0x1d2c532866c94f3 0x203652a880c8e97 0x29c43f14a558662 0x29ee51d87e494cb) (w 0x115253ec5610a49 0x200c3d24a7f881e 0x1eaa400c8011503 0x2a0e3a487ab8f5a))))) (q (q (q (q (w 0x144a542c4b70871 0xd1c21d442b8856 0x95c14c8268950f 0x1b2c3fe876884d3) (w 0x167c544c065075a 0x203c36e4a8b8b4e 0x2a3606e87298e52 0x9f4547ca350e05)) (q (w 0x2a4e53887a29523 0x278254ac2ab0399 0x28cc54bc47908ca 0x246c34789189533) (w 0x11bc0794a9b9202 0x1e142144a9d814e 0x58c07a4a9f8d72 0x279a551c4751543))) (q (q (w 0x3d2552c96902c6 0x2a964f38aa508ea 0x25064a088350021 0x274a3dac7f90f69) (w 0x2a9e23c846f0c5a 0x1c2554c3790735 0x18aa4dbc84b136e 0xac44b745398a72)) (q (w 0x11bc4e94aab856e 0xaac48c4aad88f2 0x14cc3154aaf856e 0x2ac612c82648a67) (w 0x2ace15582b11201 0x231646288250021 0x143a55ac2ab1561 0x8c40e34ab78b26)))) (q (q (q (w 0x2aee1af85129573 0x71a387c7fd0e1d 0x231255ec231054e 0x2a043c14abf8072) (w 0x3d2560c4ed1503 0x42561c4790666 0x424cbc863132e 0x8fc4c9c85f1326)) (q (w 0x2b0e56181ce958b 0x1ba2389c8030e25 0x12942144ac78ffa 0x2b2e1b9852a9593) (w 0x20e4566c95d0021 0xffa568c2b1159f 0x2b4e1cd83990796 0x1a5c30a861706f2))) (q (q (w 0x109256ac4790c6e 0x1ae43d34ad78806 0x2b242528ac095b3 0xe641e583669593) (w 0x2b0421443678736 0x2a9456489cc95b7 0x42552c2ab153a 0x144a56eca950062)) (q (w 0x2b7656e8adf8682 0xc441c8ac310c5 0x1742561c0110556 0x142c3d986b70fca) (w 0x2b142b7854115c3 0x440188839039e 0x2b7455282ab1586 0x266c34983fe954b)))))) (q (q (q (q (q (w 0xe641cb82f108ea 0xd0c1d7897b12ba 0x2b52178caa50682 0x24644aec4791542) (w 0x180c3164aa19216 0x1194561c90f154b 0x80c038815701ea 0x20b448581cd03a2)) (q (w 0x55e482882d1542 0x1f943d9c8030f65 0x2acc0ab89009217 0x6401a82f105d6) (w 0x1dc0398017002a 0x55e058807b00f2 0xbc641488e70021 0xbc2473c22d00e1))) (q (q (w 0x55e01d8a3302ae 0xe6a550c8390021 0x1c8a562c3df07c2 0xc40e64ad58d76) (w 0x2b8e18c828695bb 0x2aa630a86171551 0x28ca572c6150a4d 0x17cc1474ae78076)) (q (w 0x6745718319051f 0x1edc3f5878695c7 0x55c11881d095d3 0x1c20abc0350562) (w 0xd0c1cc4317862e 0x2bb60088aeb8682 0x11dc07a4aef88de 0x91c131416382c6)))) (q (q (q (w 0x2bce32582c695e3 0xe6c1cc835b07fd 0x2bde30b837915eb 0x2b3a57cca5304c5) (w 0x21ec008415782ae 0x1fac4034afb903a 0x2bfe3d284ea95fb 0x55e01b815715f5)) (q (w 0x1a6434b861515ed 0xb1a57bc46d0c6e 0x2c0e1458b018bde 0x2c160188a951059) (w 0x18dc30a8619034d 0x11e40e881cd0406 0x2bd657a83668407 0x18dc30a861706f1))) (q (q (w 0x80e5578202960f 0x4254bcad7152d 0x2bc0794adf95be 0x25fc5648986815f) (w 0x2c2e23a8b098022 0x2c361558a9d15da 0x1152482c9050021 0x2412587c3730c42)) (q (w 0x5400c8035161a 0x25dc058807b00ee 0x25de01a8b050076 0xe641cd835d07fd) (w 0x2b5c4ec435d958a 0x2c3623a84651396 0x2bec0ab82e112ed 0xdc57d4157806e))))) (q (q (q (q (w 0x8d611a81d092ef 0x2bd22ebc5650bad 0xe641cd835f09de 0x2bd623c80f5160e) (w 0x14320abc157157d 0x18143154abf8b26 0x2c1e0198b068c57 0x2bac1b380330021)) (q (w 0x91457989549623 0xcc413182cd05ea 0x1adc35e87430e4a 0x2a5c48c87830f12) (w 0x2c1c1ae4b1388f2 0x2c565628aeb0d1a 0x2c4458a88630021 0x282a589cb1315d6))) (q (q (w 0x2c6648c8b1785c6 0x57427788211551 0x2bac31b86130d3e 0x11e407a8479158a) (w 0x2c42277c32b1632 0x2c4c55689d3162a 0xadc4cb44ef89de 0x3d2277c4ef1553)) (q (w 0x13ba588c47502ba 0x5c00a8019006a 0x2c403c807700e6 0x22ca277c15701f2) (w 0x3cc052882115ea 0x2bd62378ac515d6 0x17d42fc82f5058d 0x1d0c21c89550662)))) (q (q (q (w 0x2c6435b84b9059a 0x29412382630e3e 0xa8455788b3126e 0x13bc2378af5056e) (w 0x1cc00b8015006a 0x3e4058807900ee 0xb8c47c44ef82ae 0x20b4008495585be)) (q (w 0x2bac11a8955155f 0x23da589c4790d16 0x2c4c48c82df046a 0x212c00842359552) (w 0x13bc01a82349553 0x29417188b4846b 0xadc0798aaf0d16 0x223a277c46f15d6))) (q (q (w 0x8d44bb4b1385c6 0x2c565258424846b 0x227211ac23515cd 0x2b14575882112ba) (w 0x56c550495d88f2 0x11e407a8aeb12ba 0x2a860ad896292bb 0x265c5198aab12b9)) (q (w 0x1adc3d284ec92bb 0xc4c5814ae78e3e 0x914123887510e6 0x128c573826305b2) (w 0x1a3c4478699110a 0x2c66189828a95cf 0xacc57b8ae71101 0x21fc43b8871111a))))))) (q (q (q (q (q (q (w 0x257443e887b103a 0x21fe25184ec90f7 0x5401a823510f5 0xec01b8073002e) (w 0x3e4058807b00ee 0xb3447040f982ae 0x1814316423585be 0x1aa436b80c310f7)) (q (w 0xb3407d8ae78dd2 0xdc02e80030002 0x2c6e07c8af782ae 0x2aba58ec8210021) (w 0x2abe01a8aeb1636 0x2abc2328af71585 0x2bdc4834aaf81f2 0x2abe07c803b155e))) (q (q (w 0x3f42428481084d 0x31436b86a90dd2 0x64001800115ae 0x55c01b805d002a) (w 0x12164168904818b 0x1b6407d86ad0dd5 0x2bc413180c30492 0x5c00a80030002)) (q (w 0x30e0ab803700ba 0x2a82354c8a11639 0x1ab607980f5014a 0x119455386031391) (w 0x1ab435446e988de 0xac443d89208dd7 0x1bae37486eb0542 0xac40ad80a501d9)))) (q (q (q (w 0x1bac4af88a31346 0x1c9435e8789018a 0x2c401d80350186 0x2a8c45540c382ae) (w 0xc6c19a46eb913a 0x56c571823100e2 0x24bc47789bd10a6 0x1bae3758b1112ce)) (q (w 0x11bc482c97f1551 0x246a356c6a90d5a 0x131c251891d0cfe 0x1adc3d284eb09da) (w 0x243c062897f8f06 0x3d42378465121a 0x2acc551815b1222 0x30c4808907112e))) (q (q (w 0x1dc01d8035155e 0x3e40ab80b100f6 0x120427440c392ee 0x2b9c07e40f98906) (w 0x6001800101f2 0x3cc5198479132d 0xe15586a90146 0x1aa207cc8a10021)) (q (w 0x180c4ec448182ae 0x1adc3d280010c5a 0xdc02e80c50f06 0x24140ab807b00ee) (w 0x57401d81570006 0x3cc2328a9d01da 0x30c15584810146 0x42000c0b1006a))))) (q (q (q (q (w 0x28ca001c853130e 0x992000c03b0002 0x457d40c3855a 0x601c88c5006e) (w 0x3ba062c35f087d 0x2462077c46f014a 0xd4170882d0406 0x57623c80ae82af)) (q (w 0x2bd2101c8b3056e 0x22cc15b820309de 0x2c4039803502ae 0x2aac058815c82af) (w 0x1e1454b80ae82bb 0x129408886f10d72 0x274c4b78aa313da 0x2be55580b102ba))) (q (q (w 0xc441c8333039d 0x2bc23780f515de 0x55c4ae8aab0162 0x5400c8013006a) (w 0x2c403b803b00e6 0xc7c14340018002 0x45194013833a 0x17541ae40018076)) (q (w 0xcc0e783670736 0x2940088aeb0062 0x11e458880f315d6 0x2c40008997056e) (w 0xec519803500e6 0x2bac58280108003 0x28cc4cb825d08f2 0x601d80350002)))) (q (q (q (w 0x2be35482e10909 0x2c22088c4c70cd9 0x55e576847508de 0x55a0aec315062d) (w 0x6400a807700f6 0x16942e74157806a 0xc5655c88288407 0x55c018883905d6)) (q (w 0x2b442428035015e 0x18b2057c6a9015e 0x55e37484250bba 0x1c9413185df0c59) (w 0x55c175c7890d7a 0x3fc1908b0282af 0x55c576431784b6 0x187419482c68667))) (q (q (w 0x100422a85f30c4a 0xcc56b8425109e 0x212c175806f00da 0x3d407980a50226) (w 0xbae552884e8227 0x20d4325811308ca 0xb8c166833310ce 0x193450641138656)) (q (w 0x103c21c43338c96 0x2494008435d8972 0x2bb443d88308903 0x121408982a102ae) (w 0x6400a80170162 0x44e00080af006a 0x2bb20abc4a315b5 0x1adc57f44e9806a)))))) (q (q (q (q (q (w 0x25643c184ef898e 0x25244a5867f15ae 0x2b322eac957129a 0x193434d46b782b6) (w 0x78416446b98c96 0x1c400880ff076e 0x8c4116823f0d72 0x42116c15d066a)) (q (w 0x2b3411686b992f6 0x2b5a116c6b70c4e 0x2bc235bc727147a 0x2c34375878b14a6) (w 0x13bc4cf46e988de 0x266c56b867f0f06 0xb5437480111306 0x2c456681070baa))) (q (q (w 0x1194039807700f6 0x5c274847508de 0x13be01a8019002a 0x13bc17681570dd1) (w 0x1dc03d80b1020e 0x5400b84e900e6 0x1ab411680350032 0x42748475020e)) (q (w 0x55e01a80730162 0x258c4b286b715e1 0x55c15082b11242 0x64274846f08ca) (w 0xc520abc017002a 0xa1a116c03105aa 0x8b441a831304b6 0x1af43928af11062)))) (q (q (q (w 0x11944278ad70f12 0x56c07780f51096 0x55c01888390562 0x5c00a8019006a) (w 0x25fc56b41578162 0x3d44868465121e 0x2c440ad891101de 0x44c0ab8ab31202)) (q (w 0x5400c8035015e 0x28cc058807b00ee 0xc454a40af8076 0x3be01a80af09d2) (w 0x5400c8b0b01f1 0xaac54e807b00ee 0x3bc01a80b1015e 0x212c564885281f3))) (q (q (w 0x3bc23a80f91042 0x1ec03b80150032 0x2c405782ab153a 0x2a944c14015806a) (w 0x28c07984650022 0x3cc23282eb0556 0x2c401a80150146 0x28cc05782ab0002)) (q (w 0xc7c16240018076 0xdc0008afa802b 0xde3b483ac8003 0x172201dc37308b1) (w 0x127c21340af8b4a 0x446240ef880a 0x77400a40018072 0x3fc19082c6802b))))) (q (q (q (q (w 0x9ea01cc01500e2 0x1e1207cc60b060e 0x55e40281138ff2 0x19b2116c54f0c61) (w 0x19ba175c5df0bca 0x111218ac6710bb2 0x124c26c44758806 0x1dc1984135826a)) (q (w 0x14f450944e980f2 0x13be30582fd0b4a 0x175611183f90ba1 0x1412337c7fd0d4d) (w 0x131c18a467189e6 0xdcc22a46ad8b4a 0x1d9c1d646b78196 0xdcc29246a58d4a))) (q (q (w 0x8be11780708d7b 0x18b2374c0c900e1 0x15fc28746eb8bfe 0x1c9e208843c8de3) (w 0x1d9e36787dd0e79 0x1e1612d8313058d 0x1c9a3c4c80f0f19 0x64c0df44b18962)) (q (w 0xa413e47278a6e 0x64c13c478d804e 0x185456548218c1e 0x22863108aca9097) (w 0x24962a683f30711 0x14424aeca310dc1 0x1eb437245118b12 0x267c43580108dcb)))) (q (q (q (w 0x63c181827892ef 0xeb4358876c8607 0x1db62c8850e8d63 0x10924bdc64512ed) (w 0x82c2dd497f813a 0x267e02480e2930f 0xd3421449bd828e 0x2a561a68ad6947b)) (q (w 0x2a5e28385e70849 0x18da54ec4a51479 0x53c06e4aa188ce 0xd342a1850a9547) (w 0x2aa626f80dc954f 0x1494295868b130d 0x17be32386450bde 0x1c124c3c4f30a05))) (q (q (w 0x29343c14aab8f66 0x1c243f586e2955f 0x1240e28ab381c6 0xeb255cc14f043e) (w 0xfcc276476b8ed6 0x2b26518875e9587 0xfcc0a7838b0662 0xcc45188706959b)) (q (w 0x1a344f84a31838a 0x2b6e54184ec95a3 0x1c1a571c0971379 0x67c14447078ff2) (w 0x1dcc3fd86c895cf 0x1aec3844aef80ca 0x10dc074843c8d77 0x2a41334af58bea)))))))) (q (q (q (q (q (q (q (w 0x2bfe279851c95ef 0x1b2c0324b0386d6 0x1b0636086e68d97 0x1eda370c7f90dc1) (w 0x1ede32b86e795fa 0x140a219c4330a25 0x1c5c0324afd8dce 0x8ac0384717844a)) (q (w 0x184413d4237846e 0x6240e14b05817a 0x1c2656a87089613 0x2b5613185eb0845) (w 0x261a38fc71f0f06 0x5fc5784783869a 0x2e405a8a2e930f 0x2c362f184229617))) (q (q (w 0xe6c29680351611 0x2c6e25184229623 0x2c7623c80510731 0x13b258fc035038d) (w 0x17e41354b218f4e 0x1e1632787849647 0x10e2592c3f50711 0x91c13e4b278972)) (q (w 0x2cae2b2865a9653 0x1c7a535c29914d5 0x27425180e3149a 0x5fc2a281c48e3f) (w 0x2cb612c826a949b 0x25ca3b8c7710759 0x185431b4b2f85c6 0x2cce39480e09663)))) (q (q (q (w 0x2cd64f286111275 0x24ea59bc2ad04d9 0x136259cca030c1e 0x2cee22a84570826) (w 0x139c3c8cad90f21 0x110c3c4875a95b3 0x16d42924b3d8706 0x1fdc36345b58c36)) (q (w 0x2cfe2a086288d8f 0x1d4a5a0c1f104f1 0x1a8c00747538fee 0x56408f46a38ff6) (w 0x18ec3364b4380b2 0x2d1e4028656968b 0x102620484c30885 0x114a027c04f039d))) (q (q (w 0x1c2261c0b10982 0x67c4504835906a 0x260e4c180109693 0x239a5a5c403088d) (w 0xc6403848e7847a 0x188435e43198636 0x299e2ce8a668d7b 0x113a5a6c59d0a49)) (q (w 0x25da245c48b0912 0x263c0084b4f8bfe 0x12064188480931f 0x144a5a8c4030845) (w 0x10742834b53868e 0x1c240df4b558bce 0xed4008470984c6 0x2564263894a876b))))) (q (q (q (q (w 0x123c1634b57929a 0x91c410448d891a 0x2d662ce852c891f 0x17dc1614b5b8312) (w 0xdcc2da42c38592 0x1b3e3ee86ce8593 0x7123b3c76700c9 0x1a943a74b5d84c2)) (q (w 0x18841b9845696bf 0x11442f8845696c3 0x6242ce852888a3 0x17c64078a1a88af) (w 0x54c36487fb0de5 0xdf4221415380ca 0x2d54210437d89ca 0x133c2668a888de7))) (q (q (w 0x2d5643d84809437 0x18c229cc6010a71 0x77c1624b638a96 0x20d25b2c25b0c9e) (w 0x187c1484835928e 0x251e017803110d6 0x2d9e31280cd0515 0x1f625b4c4c1089d)) (q (w 0xeb42d887690ffa 0x2dae32782c48ed3 0x2db62b2850f12d1 0x98a3f8c80f0fe1) (w 0x203c39a4b6f8bd2 0x2dc626086768e6b 0x17442d082211511 0x152c4fa4b738b92)))) (q (q (q (w 0xd341c34b758a8e 0x1a9e353800e96ef 0x4b411087670621 0x172c10986690b96) (w 0x19bc36b47678cd6 0x1b3c032466f801e 0x100c05e84448d9f 0x262e4c5801096f3)) (q (w 0x16945bdc4f30a3d 0x4d61f1813496fb 0xdd21bbc34306ed 0xd0c1bc43758686) (w 0x135e1f184d686f3 0xd922ddc3e50b75 0xd1420a43658682 0xf8e1f184d8882b))) (q (q (w 0x68a26cc031034d 0xf942dc41a38062 0x69601881a487cb 0x33a0d3c207034d) (w 0xbc06940cf805e 0x34601780d081a7 0x1521efc3df07fd 0xb40294055805a)) (q (w 0xd8e1a0836280a7 0x31a1ffc61914d5 0xf5c1fd40c7804e 0xdb6015836c87f7) (w 0xdc21b7c02b06dd 0x9402543718056 0xd5e19c83568097 0x16c2268c3db09a1)))))) (q (q (q (q (q (w 0xce41ac45b187ba 0xff61eb83fc86b3 0x662206c33d0819 0xa40cd41998052) (w 0x58e15a81628337 0x4a07cc24f01f1 0x96c00a401384b6 0x132630784c8802b)) (q (w 0x2c1a299c6010a65 0x9436145b98686 0xd9e57583668d87 0xbea3b4c3dd0ed1) (w 0x96c01c42fb8c22 0x29ae0138b0a8073 0x16ea55cc54d1571 0x19d633a85610ba6))) (q (q (w 0x82007c6af001d 0x1b3403240218d7e 0x1afe36480648d5f 0x202032c6d100c9) (w 0x1bd40b840818daa 0x5c637b81708d93 0xeb20ffc71503fd 0x1dfc20643ad8ede)) (q (w 0x10363be840c8d9b 0x157a243c799090d 0x1f342af46d18f9e 0x1b563f985ec8abf) (w 0x121a2f6c7f50bd9 0x203c2af4487901e 0x1bd63f587608abf 0x1fa237bc7eb0f85)))) (q (q (q (w 0x1fac0ff47158fd6 0x1d863d6876283ff 0x2023b1c7ad0f29 0x200c39b40818f5a) (w 0x1b2640186c88e6f 0x1b52368c8030da1 0x1fe43af46d59006 0x1c363a6870c8ebf)) (q (w 0x5c2010c74d0041 0x1fec3eb41718e9a 0x1afe3fd86be8e9b 0x1a9a3a8c7fd0ea1) (w 0x1ff401b46a78ffa 0x1d5e3fb8756806f 0x1bf236cc7f70db1 0x1fdc3e546fd8fee))) (q (q (w 0x10363fb840c8edf 0x3a3bcc7dd0ef1 0x1e7c032400f8fba 0xeb63cf83ac80cb) (w 0x1c02377c73f0ddd 0x1cfc39d47018e7e 0xd061a080108e77 0x421d7c3af0021)) (q (w 0xedc0084345868a 0xcde19b8010876f 0x421a1c3430021 0x25e4008473f9076) (w 0x464cd80108efb 0xdb21ddc83f0775 0xcec1b7436d8676 0xdc619d837086df))))) (q (q (q (q (w 0xdba1b6c3d906d9 0xf641b8436f87b2 0x1ae642386b886e3 0xdd21bbc3e106ed) (w 0xf841bc437587c2 0x69e01881a686f3 0xcda106c20d0ce9 0xcc1a14337907a)) (q (w 0x19d6011873e8687 0xeea39fc8450ef9 0x215c4c543bb908e 0x1dfe42d898e8efb) (w 0x423cac84f1305 0xf842dc401190ce 0x16e63088b7887c3 0x1c23ccc62314bd))) (q (q (w 0xd0421e479f8d72 0x1f0e12382788f5b 0xb0a3e5c24704f5 0x1f360ae807101fe) (w 0x1aaa3e7c5f31601 0xdda3ebc24b049a 0x1f7622884530c42 0xa1c14586230349)) (q (w 0xac419a47e984b6 0x3243f442b18462 0xac419a822b046e 0x1e82115c313053a) (w 0x230c51742b18d6a 0x182c13c47a19192 0xb4417288e08fd7 0x143c1e783628fe7)))) (q (q (q (w 0x185c4ee47f58a26 0xb3c44d47f78c2a 0x114a3f9c7f3112a 0x1b4c1b847f9868a) (w 0x1c1c3f347fb87b2 0x8642e847fd8ba2 0x203e3708b209007 0x278a41dc18b14d5)) (q (w 0x1a344b3483f94ee 0x20ea44ac68f108f 0x2d64335483b831e 0x238602489249137) (w 0xb44354497986d2 0x22d416889569307 0x3e441d82789317 0x263e183860b049e))) (q (q (w 0x266e0a7821f0661 0x267c1c5841f09d9 0x2bae024854d07e6 0x216a580c84b120d) (w 0xb3c1784b078a56 0x53c57589b29617 0x27944f88a0908c6 0x53c5754b2193ae)) (q (w 0x2c2e585894096b3 0x2de63af87ab15d5 0x2494260836908a1 0x124538875f0cda) (w 0xcc44d187410e8a 0x273c0a7821f1096 0x2dfe4e589d11392 0x1a3442987f913b1))))))) (q (q (q (q (q (q (w 0x15245bb47f98fee 0x11444d683690092 0x277c4fe89f51096 0x114c019834496ef) (w 0xfb45444b8188a2 0x15142e885d51707 0x16845c0898113b6 0x15942c98b77043e)) (q (w 0x27725bbc3dd0fee 0x17d42298b818a4e 0x1fe42628b770cb6 0x19ac336859d0982) (w 0x1d1c538875f0e2a 0x1fdc34587410e8a 0x10a423f84d08ff3 0x1d745388a250cda))) (q (q (w 0xd3c3ce83870eb6 0x35c4c786cf0ff6 0xcc4024854d0296 0x27ac425821f134e) (w 0x26144dd89d913d2 0x1e343218821160a 0x63c0c480f90172 0x93c17b860b04f2)) (q (w 0x1b8c37a83868eb7 0x26c4d680e3069e 0x277c4fe883b1096 0x6c43fd89c31322) (w 0xcc410e821f0366 0x2dfc3fc875b029e 0x2c405c8189031e 0x190c07c82790f1a)))) (q (q (q (w 0x2c14345868d0c16 0x1d6e17b824f1042 0x26cc1f383731621 0x172c57585d10b3a) (w 0x1d7c38a87ab0a8a 0x1d244fd86e10e0e 0x15942c987450e8e 0x53c10f865b0662)) (q (w 0x27c45018a0912f6 0x1fdc3ad89d713ca 0xbdc1278b051042 0x1d6e34586790d1a) (w 0x1fe64e5899b13a1 0x36c2a283590851 0x5a40de81bf0092 0xb040ec80050316))) (q (q (w 0x93c1d1847f0906 0xd241f5838a800b 0x111c1b780490a9a 0x13443b88403017a) (w 0x1c443ce8759000a 0x19436786b50e9e 0xcc409f814b0d7e 0x87c2d485a50b42)) (q (w 0xbdc428898513d6 0x161ee86430c16 0xcc40b4c21f1325 0x19ac3368005029e) (w 0x1617b860b0c86 0x144f8899b1411 0x1d8c3a088130ff2 0x1cdc51286bb0dea))))) (q (q (q (q (w 0x1cbc3988a350e5a 0x3e2002c2f70e56 0x143ad43a38162 0x1a2c33c868d03c6) (w 0x78e29389fc800b 0x2bac53184631701 0x1eac335859d03c6 0x1d2453886e10ebe)) (q (w 0x9e40c487410e8a 0x2084590860b0c86 0x1b84482824f160a 0x1d243d587450ebe) (w 0xbdc4c9821f0662 0x1d0451a8003029e 0x53c4c9821f0662 0xbdc00286330006))) (q (q (w 0x2bec34586790d1a 0x1b8a002cb0b1282 0x1f7c2d841e38dea 0xb040fb855d00ca) (w 0x2b320fbc6430cd6 0x11fe024821f0a9a 0x120e22886730a49 0x2502002c0050021)) (q (w 0x144cb4633859a 0x19ce045826c800b 0x16a413c8a610cd5 0x38a3adc60b031e) (w 0x1c343b2479d83c6 0x17de2fb826a8fbf 0x25ca3fcc68f159d 0x108a4cdc68f0cf2)))) (q (q (q (w 0xf40e04a63880e 0x1600287f8959b 0x2c2e024854d0389 0x2c86021814d01c5) (w 0x2dde26284cb1511 0x7645bfc0fd0581 0x19436787110dda 0x16002899683b3)) (q (w 0x2e062a4834d152d 0x2aa62dc8aa90845 0x14825c2c1890381 0x1d7c3f34b8789e6) (w 0x1b9451f8aa89713 0x100c38e87250f12 0x14dc5c34aa9817a 0xdba5c3c60f0326))) (q (q (w 0x425c5c6af0eae 0x16943354005800a 0x118c31b4b8d8c0e 0x4463048110971f) (w 0x2e461a383690705 0x15942ce850d0a4a 0x1bd438a85d10b9e 0x2e561a285fa9727)) (q (w 0x172a5cbc5a1006d 0x1dc25ccc5650b3a 0x2b825cdc4990942 0x2b8610c856f07e6) (w 0x2e763348a5b0885 0x2e7e04980a1143d 0x2e86292820b0345 0x2c425d1c3731142)))))) (q (q (q (q (q (w 0x172c2e8859d07ce 0x14ac10585ba9623 0x4444964ba58a4a 0x24cc4938ba3174f) (w 0x1d7c3d58b8d15d6 0x1d143a48a710dc2 0x190c17c83310e82 0x1a34497893b029e)) (q (w 0x29b2575c21f0cf2 0xedc2dd4ba98532 0x228429280310342 0xbe423f4bab86e6) (w 0xd1c5d48911123a 0x1a345d58a330a26 0xa5d6c68b0cf2 0x1a341988baf829e))) (q (q (w 0x2ece5d489069763 0x17d4295828508a9 0x2c442b2865b176b 0x1d143a387070e2a) (w 0x53c17c85450662 0xa64488891d1226 0x1a345c7846306e6 0x2c465d6821f0cf2)) (q (w 0x1d143af86e116b1 0x24425acc7490f56 0x2ea448e4bad9752 0x2ede33c8bb105f2) (w 0x2edc5ac8b111765 0x2c4610f868d175a 0xbe4335880d1761 0x245430385a50c86)))) (q (q (q (w 0x2ece10f8679123a 0x2eca5dbc6431719 0x18da588cb111752 0x1d2c5d84bb38532) (w 0x190c17c8609098e 0x1a34488891d121e 0x1d2e5888ba90cf2 0x2baa588c6430221)) (q (w 0x1d2e57d821f0e96 0x53c17c8a55176d 0x1864499892f1276 0x2bec10f874b0c2a) (w 0x144a3a5c6790d1a 0x1eac3f6438f871e 0x3341f1844e94ab 0x2bae48585ca819b))) (q (q (w 0x1d2c4908ba91535 0x2de23a5c68f000a 0x1fbc3f387ed0d82 0x14123f6c3f30b9e) (w 0x28942144a9b8f66 0x2ec63c486dc96f3 0x2ee62018aa3088a 0x1d2c48f8ba911fd)) (q (w 0x1d2e3458993000a 0x87c0a78b590661 0x53c0a288aa96b3 0x190c17c81109777) (w 0x1b7c5128a3c977b 0x2f063d9875c977f 0x25c2528bbf15c5 0xff4352877295c7))))) (q (q (q (q (w 0x13cc29b85049787 0x2ace5598a4c978b 0xe744a883e70405 0x1c5454b83471096) (w 0x1c8c0c48a3f1456 0x151413187090e4a 0x5fc55c894308c6 0x87c0a78ab3006a)) (q (w 0xc043574943813a 0x132c063495185fe 0x1b843368aa3178f 0xcc43a0874514e2) (w 0x1f5c00786db12a2 0x177c2f2824b049a 0x2acc01e80431286 0x24fc419821f013a))) (q (q (w 0x250e220814f128a 0x250c4a7cab7129d 0x1bdc3914943846a 0x1f5c1b682630a3a) (w 0xdbc2214bc98eae 0x1c2438e818d0f12 0x1d5c3eb86ab04c6 0x1d0453883148e13)) (q (w 0x1abc19885a91797 0xf4021870912a2 0x5fc2a28ab31572 0x253c304814f043e) (w 0x2ee420180b70176 0x250c5ab894b0c12 0x25144a68959046a 0x2741668833127e)))) (q (q (q (w 0x238a11ac6790d1a 0xb5634782d5156e 0x110c33483691699 0xf9c101896a8e13) (w 0x118c1cc839d06e6 0x13d424c8a888407 0x1fc421183090616 0x259420186091622)) (q (w 0xd1c1a9895f0406 0x293454b80350092 0x1aec51587151642 0x1c8c53886e5147e) (w 0x1514131871d0e4a 0x27416a896902fe 0x1a3c4b0895b106e 0x9244cd8643112a))) (q (q (w 0x16943038bc88407 0x165c1ef42d589e6 0x2ed41c980850cb6 0x1aba1cec3730732) (w 0x25ac5c682d50616 0x11042318637073a 0x256c41b868b0d1a 0x18644cd864312c2)) (q (w 0x924131871d14e2 0x28ba16ac68f12be 0x1fc418580b709ee 0x18242638b11088a) (w 0xd3416a89650806 0x28ac54b834706aa 0x1c8c3c48a71147e 0x1514131871d0e4a))))))))) (q (q (q (q (q (q (q (q (w 0x27455b896902fe 0x22544b0895b106e 0x84c124899b0c86 0x80c10c88e30442) (w 0x33422a42038d1e 0x2484101893c819b 0x25b2101c68f046a 0x1a2c1018953059a)) (q (w 0x9406f42038d1e 0x16344c94235804e 0x624058829085ab 0x98c2f5897e873b) (w 0x1eec3dc8a53147e 0x80c3a548338a0e 0xd5a002c00515f6 0x14482420396be))) (q (q (w 0x191c2bf865a800b 0x1d2e53285ca8aff 0x19b249fc29304c9 0x159c2e5430b8616) (w 0x138418a49438b42 0x126421149458b9e 0x13d4282494f880a 0x171418a4a978ace)) (q (w 0x181c3344ab989d6 0x144cb4b578b4a 0x2d7e37e819a800b 0x2ee2002c0050021) (w 0x2ee630580bd098e 0xe641c9808500a5 0x3e43948aa280a7 0x1600288c49793)))) (q (q (q (w 0x190c18485a90cd5 0x172c1f68b968613 0x132c1854b978ba2 0xfe4040430b8c86) (w 0x1fc25e6c0430442 0x19a25e7c33d067e 0x19b25e8c3dd07b6 0xd62093c125024e)) (q (w 0x101c2118425078a 0x1afc365874f0d4e 0x101c33780c697a7 0x1314243466f8806) (w 0x2f32243c4050932 0x131c0634bcd829a 0x2f5e166848497ab 0x27ec5ecc5930cb5))) (q (q (w 0x1a4c5044bdb91f6 0x19ec4b64bdd8cfe 0x2e8a5eecbdd12e6 0xce42124ba38c42) (w 0x95c49f4bdf867a 0x42e0858422927f 0x10925f0c82103ed 0x13921e2c423078a)) (q (w 0x13aa5f1c3ed0942 0x2e525f2c3d707b6 0x1d4c1ac4be7928e 0x27d23bbc7770a0a) (w 0x19ec47a8be98b26 0x2f74167865b17b6 0x25ec31885470a96 0xefc1de842897b7))))) (q (q (q (q (w 0xf5c1ee85ce97bb 0x143758bda97d7 0x2f6e1fe84ec800b 0x3825f6c67f12ed) (w 0x139a5f7c027004a 0x93c4914bf18932 0x7d43354bcf979e 0x2e5c1fc86ca97e7)) (q (w 0x52c0714b978ba2 0x5d42824bf58086 0xc3c18686ca97ef 0x16002894097f3) (w 0x2fee47a858511e1 0x1af25f4c58d17d1 0x2bbc1fd4bfd8b3a 0x16002801095df))) (q (q (w 0x1acc20380910849 0x15b42b385010ee2 0xc16182827a97ff 0x172a1cec39d0385) (w 0x66c0e145a38b46 0x70a601c0431803 0x712602c1c502ce 0x382603c03d0302)) (q (w 0x20ec13d439d873a 0x167c28e4c0984f2 0xee310803a8b3f 0x22e2605cb5312fd) (w 0x144624c0d956e 0x8d45ef8a88981f 0x2fde27b8bf69823 0x304e1eb83dd0b91)))) (q (q (q (w 0x305619e83390841 0x305e1eb83db09c9 0x12b42b8c5710cad 0x1fc40b782c09833) (w 0xcd45b3823682df 0x30762d6866a9837 0xeb62bb83ad0fa5 0x2402114c71b0451)) (q (w 0x3822bbc2d305b2 0x155c54447d3818e 0x1dac27b86aa983f 0x168e10985a29843) (w 0xc12611c5e70a41 0xc0a182c24f0172 0x22844fe4303849e 0x2dfa612c9ad13be))) (q (q (w 0x13d4281455d8aba 0x309e0fa876896ff 0x30a60fd81f5037d 0x4ae091812b09cd) (w 0x238a615c4070849 0x2a7c4024c2d9482 0x20845308bb6953f 0x20125dbc24f060e)) (q (w 0xfcc32b838b0ebe 0x29845824c2f8946 0x30c6183824f1622 0x1514024834d185d) (w 0xee42dd4c2f8ad6 0x149429580cd0416 0xfb4545420b86e6 0xee62e885cb07f2)))))) (q (q (q (q (q (w 0x195a2adc55b0fe1 0x2eca545c4a3153e 0x1a644f44a9f8c32 0x30ce30b8b8e9767) (w 0x1cc261aca650b9d 0x2abc06f4c378ec6 0x18545d0852a9873 0x253c1a48a889743)) (q (w 0x22c1344c3b8852 0x29c43844c3d81c6 0x19a2384c6090f12 0x1e9a61fc609098e) (w 0x29942e44c418dc2 0xe2a622c6691887 0xd342f085031782 0xfcc024856b185e))) (q (q (w 0x30be56c85b89783 0x110a269c4d314a1 0x1ccc3b188210bd6 0x64c29087c70f8a) (w 0x30dc2214c478c1e 0x311c2f485e71042 0x1b12623c60f0a7e 0x1a9a3a8c3570ea2)) (q (w 0x28ba624c25104a6 0xa3205bc0bb016e 0x1ba2625c257052e 0xc64144828b0342) (w 0x179433546e9853a 0x313e1b28436989b 0xdb2628c6f70e5d 0x130c27346d38da6)))) (q (q (q (w 0x1c9437287ab01ba 0x64436944c384c6 0x20ca369c51f0a3a 0x1d5c3b5483382fe) (w 0x2c5658a826298a7 0x5fc41985e90bce 0x2c6612d8b189067 0x315612382fd04f5)) (q (w 0x16e2117c241045d 0x2c52120cb05186e 0x98a58ac0170032 0x7c4bf4c57830a) (w 0x1b7c50c8a2504c6 0x316604c8b1501c6 0x142a62dc20703c1 0x152451e8ae995d2))) (q (q (w 0xab45584c5d869a 0x185c22f8a5098bf 0x24f45d4857694a3 0x318e38a874698c3) (w 0x23fa632c2d31281 0x1452633c2e305a6 0x13043ee45158682 0x29f42874c698162)) (q (w 0x31ae1d8836494fb 0x1ea2636c21f1615 0x29542e84c6f8dea 0x1d2c61f4a5589da) (w 0x31ce3b187c498e3 0x372623c36b188d 0x19142fd4c75828e 0x2ec406e4c778c26))))) (q (q (q (q (w 0x199c2754c79888a 0x1d143d385cf0662 0x38c37186e10e2a 0x87c02483f30a9a) (w 0x52452a4667829e 0x37252ac4a507e6 0x20ca557c423155e 0x28943c74833813a)) (q (w 0x31ee20184230886 0x178c61f4c7d894a 0x1f043b188130886 0xcc23e2c51d0f8a) (w 0x28942114c7f829e 0xfcc2a685ce9903 0x2a0e54183309907 0x2e7e24c84a1173d))) (q (q (w 0x32162f585dd1811 0x31fa643c3690891 0x178c088480d901a 0x5fc5e24c89888a) (w 0x26f604a89bc978b 0x1112645c5e70a11 0x323605e8b050bd6 0x19a25c1c3f91705)) (q (w 0xd2c1c14c8f8c82 0x32462638b770ff6 0x2be63b2808b15f1 0x2dda649c6411511) (w 0x16945c683150c7e 0x325e2078436992b 0xcc264cc0b101e9 0x110a64dc2ff042a)))) (q (q (q (w 0x18fc6494c9d8806 0x327e54084209927 0x2f8e250834917c6 0x16a410a8c350629) (w 0x28742e64c3585fe 0xcc463185cc9943 0xc542e183308b9b 0x1e8c3d78a71144e)) (q (w 0x34e06980f48b87 0xc52378c6f11749 0xa3417a80b114ba 0x2a042734a5d8512) (w 0x17e409d8b669503 0x328e22884551676 0x1c1c3708b5d01c5 0x1d8c4098c88994b))) (q (q (w 0x1392644c7310e5a 0x2a245cb8b830792 0x5442d485a10c82 0xcc418a81110286) (w 0x1d143d387e71026 0x2e0c31f866a8793 0x178428e4b978b8a 0x4e40674ca7971a)) (q (w 0x103c22a8a511953 0xc545328c829957 0x32be65287a6995b 0x32a622a8ca9089d) (w 0x13aa546ca8d0f95 0x1db41b14cb187e6 0x2d1452d84488edb 0x18242d28b029967))))))) (q (q (q (q (q (q (w 0x2df62988b7c9607 0x14c430385a515fd 0x32d63c8844295ff 0x200632b880109c9) (w 0xdf63d5837d0841 0x18da640cc810f49 0xa7c30c8cb788be 0xfcc29d80ae9973)) (q (w 0x16a42d08a889977 0x32fe2368636997b 0x169e29e85a70b9d 0x330617f83011511) (w 0x6fa0ebc1d70abd 0x3da2afc54502fe 0xd3441940f78116 0x330e2f086569067))) (q (q (w 0x19c2407c80f01c5 0x1392338c56b02fe 0x4f419a4cb5996a 0x28942104cc585ea) (w 0x33265a98420998f 0x9f2665c0a5087d 0x2c8c5424ccd9892 0x2e241c54b238152)) (q (w 0x26c3534b898ba2 0x2a3c13f4ccf8122 0x18542954cd18386 0x1d2e3a5866a99a7) (w 0x9fa66ac0a91509 0x12241f14cd794c2 0x117c30b8ca899b3 0x139a66ec40f19b7)))) (q (q (q (w 0x206266fc66d1526 0x53c08880e10d82 0x64c66b8b8c99c3 0x338e62486ca99af) (w 0x1482241c3730905 0x1ccc37b827d0bd2 0x339630787970f26 0x179c13e8c510a41)) (q (w 0xdac67284470bd6 0x32a2672c60f017a 0xaa41324ce7881e 0x2e3e30a8b8e99d3) (w 0x28ba675c1ad01bd 0x2c12517c18f0316 0x185c65b4ced8e52 0x33be2d58a88996f))) (q (q (w 0x33c6207845f0871 0x2c12679c3f30d85 0x308c2214cf58bca 0x1ec03b84ea9847) (w 0x1e403d85d099ef 0x57c0aa807099f3 0x33f60bf850a99f7 0x1aba67fc1770d55)) (q (w 0x13b4273807f025a 0xf1c1ab4d0183e6 0xd5a1e3c5070a0a 0x1ba2681c6a30e9e) (w 0x43c27646e98c46 0x13d4610410f8212 0x34161f984e49843 0x14045ff84050849))))) (q (q (q (q (w 0x10942f3850297ff 0x93404782629a0f 0x2c3432b4d0982fe 0x33ae675827c9a17) (w 0x2e72686c64b0021 0x131c3e285e10bce 0x19a23e2c36b0c12 0xa3c1434b9d8bc6)) (q (w 0xa3e53e8ba4850f 0x327c2724a7d8c2a 0x17be2f7865a993f 0x25c2687c34314bd) (w 0x732688c2ef05c2 0x20ca041c1c90106 0x96c14548338a92 0x26401f80e29a27))) (q (q (w 0x345609880d0807f 0x109a68bc14f133d 0x147a68cc33d0672 0x1ef468dc4f30a62) (w 0x195c30385a50ffe 0x347e2528cde9a3b 0x264a690c68b1325 0x2822691cacf0d2e)) (q (w 0x2df2692c6850d2e 0x18ec68e4b7d8c0e 0x171c2724d1d8ad6 0x205c51d87ab0cae) (w 0x17044004d279022 0x131c6938c3f0b8a 0x32042734d278c76 0x13cc29885049903)))) (q (q (q (w 0x34ae265866c9a53 0x34b63058bf90d96 0x2c7a697c56b1a51 0x1e2423a4b1f8312) (w 0x22544f74d318f46 0x34ce1a08436912b 0x34d64b2869713bd 0x34944b9868112d9)) (q (w 0x25b434589709a4b 0x1a5c3478a069a6f 0xe4452f4d399a6e 0x186431b819f039e) (w 0x34ee67d83348723 0x275469ec68b13a1 0x281c33c8a089a7f 0x350e34589ea9a83))) (q (q (w 0xa6a2cba9125d 0x2ac46324d478d06 0x352e33c80109a93 0x195c27285bf187d) (w 0x18ec40287a71026 0x32022dfc4a3098e 0x19aa640c149094a 0x353630382ff0b5e)) (q (w 0x31c629885a518e1 0xdcc35e8a67089d 0x29ee53d865694cf 0x1f34098878503c1) (w 0x34ec118823d00e2 0xc4c1458289033a 0x2894605413184b6 0xb1c68a828a83c3)))))) (q (q (q (q (q (w 0x14846398446847b 0x111e30685e10bc6 0xa323c2c2dd1139 0x14723e6c02f0062) (w 0x18ec3344c0b9472 0xa3409b828898e7 0x353e02a81cc9a77 0x131c08885e30885)) (q (w 0xd2c1a88a1e9aa3 0x354e0548b36943f 0x13b26aac3f509d5 0x353a6abc3f502a2) (w 0x9644a040838106 0x2a726acc2651a9f 0x51c2528ac1012e 0x14ec2d287c4953b))) (q (q (w 0x29c45a68c3e9583 0x60c2b78d289ab7 0x15be2fc844e8307 0x145a694c4c71961) (w 0xc7c14445178eda 0x1c218fc25b033a 0xdd23b6c31916ce 0x158428a4d5d8066)) (q (w 0xdd61ba8525174a 0x2ffa28ac03115bd 0x31ac21b4bff82ee 0x186422f840f019a) (w 0x31ac5c8843698d7 0x2e461bd845f081e 0x16842d4814d1921 0x1c543d585c909da)))) (q (q (q (w 0x201c40484cb0ebe 0x15ac32b8801100a 0x31ae2a183f30c76 0xc52648c6251a29) (w 0x96c1444c439886 0x131c1204d5f8626 0x4ec24883e28483 0x274c20789e08277)) (q (w 0x35863a283308923 0x2abe20180bd155d 0x358e4d48ac113b5 0x35964838ac1121d) (w 0x3392309c61312ed 0x1340694ce58a7e 0x64c672406980d2 0x25764ae80dc81a7))) (q (q (w 0x2a1a63ac0bd18e9 0x33b406e4a878116 0x33b612782f719cb 0x338a6b3c7330bd9) (w 0x2fd606f8bf5007a 0x1d643b8836d0b3d 0x167e20284070d66 0xde21bbc03306ed)) (q (w 0x2fa45fd43798066 0x2fee0518afa97d3 0xbc2671c0a91209 0xac3fd4d6985aa) (w 0x121e32084868ff7 0x14b2630cc6518c1 0x14d43c1452d8c2a 0x1e0e2988b028a6b))))) (q (q (q (q (w 0x1ada2d3c2130b4d 0x208c3d0446588ca 0x1e863128bb48d6f 0x12066c6250199) (w 0x9c33740058352 0x120e30d84828cdf 0x19c2581c3391a05 0xa6c09846718a7a)) (q (w 0x2b165628ad28263 0x286a569c3db16ed 0x28458a4a1b87b6 0x2de01380b6962b) (w 0x3232509c60f1425 0xcf46424b778c22 0x28be0148a2e976b 0x32f25c1c3d71705))) (q (q (w 0x18246a84c8587ba 0x287e19c8a1e991b 0x32aa570c54d15c1 0x2f946804cab8c2e) (w 0x2eae3118baa997b 0x82a3f6c54d0fd9 0x2fac1dc420b8c4a 0x29763048a5c8773)) (q (w 0x30ea533c62114cd 0x304c5b94c3b9a32 0x2f4e5ef8bd296e7 0xf223b3cbd10ecd) (w 0xecc2cd43c9898e 0x19344a045998b32 0x34063118d0e8b37 0x19ba232c62508c9)))) (q (q (q (w 0x150c5e0466f867a 0x2b860bd8ae09783 0x12025cbc3d7172d 0x182c62a4d0384ae) (w 0x384394827e98ab 0x354617588209a33 0x1f1c3e087331026 0x182c0c985370a42)) (q (w 0x2aac55347c189e6 0x35ae0458b2c9557 0x337a6b6c29d0515 0x35be2558149098e) (w 0x16f429e8bab139d 0x295e3288a569ae3 0x96c312840f019a 0x27ec17e89308c4b))) (q (q (w 0x1b3c36d80c69ae7 0x35de17e84809aeb 0x2daa6bcc2591491 0x40416345638ac6) (w 0x289456a4b6b8ca2 0x289451d8d0a9af7 0x35fe6a7826a9afb 0x36060a6804301c1)) (q (w 0x360e33681fd0cd1 0x7ba627c40f189d 0xd345704117822e 0x2bae2d28aea95c3) (w 0x84e110821315a5 0x108a531c09114c5 0x2ffc1314d85813a 0x99a5ffc09d18ae)))))))) (q (q (q (q (q (q (q (w 0xc1c3f54d8784b2 0x235456088da9b13 0x36360238b249b17 0x363e4b9868312cd) (w 0x364623384791ab9 0x22845d582850905 0xcc56f448388c6 0x145628a86150a56)) (q (w 0x26b26c9c56b0a15 0x26a26cac9f50a92 0x36566ca85450a9a 0x234446a853111a5) (w 0x14dc2a289fc9b2f 0x27cc29e89f49b33 0x24ba6cbcd971b32 0x2e3448a4ba7974e))) (q (q (w 0x362c4694d99922e 0x362e46788c7119a 0x131c1b580bd1965 0x236445e88d310de) (w 0x32ce46788c7119a 0x257c4b98ac112d5 0x2c126cdc96712da 0x150c4684d9d848e)) (q (w 0x4426cfc5bd1b2a 0x345c4484da18c76 0x27aa6d1c9b311b6 0x22ea6d2c8cf043e) (w 0x245a6d3c917043e 0x8342934da985c6 0x36b617189209b57 0x123a5afcb5f12a1)))) (q (q (q (w 0xcc2393c727151e 0x25163a287e7128a 0x2da2393c2fd0e4d 0x29c457f8b5706d2) (w 0x2bac5e24aff8f7a 0xa7c6af4aeb8a8a 0x125c3db4b698c32 0x36be304890e8f6f)) (q (w 0x2014529811315a9 0x27425186571016 0x127c0938c849b63 0x204c32b83310cd6) (w 0x28d43968a3b0e82 0x31fa6d9c63b0e56 0x177c13b4db5944e 0xd546c9427784fe))) (q (q (w 0x245213fc5450302 0x9b26c9c9f302fe 0x4a406e4db78146 0x22ec2a389188253) (w 0xfcc2e44db99226 0x2a9c2a187b50fce 0x11cc2308d5c9b77 0x32dc65f8d5c9b7b)) (q (w 0x27cc6b189e69b7f 0x370630a85249ac7 0x7226e1c11f0d51 0xa5453641c98546) (w 0x91c17e87ea94db 0x37160bf81c08fd7 0x131c0888cc509cd 0x36261278d88998b))))) (q (q (q (q (w 0x1ad26e3c19304ed 0x107c2834dc982a2 0x44417585e104c6 0xa5c132441f898e) (w 0x294354429784ae 0x373663185ce9b97 0x373e06f8a4f130d 0x195a6e8cdb70d51)) (q (w 0x15ac210815782ae 0x1e245bb4dd3869a 0x375663f8741146a 0x32024a2c8131289) (w 0x32c26ebc403098e 0x87c2a68049195e 0x192c32d4caf829e 0x376e2f18b569bb3))) (q (q (w 0x42a074c0e904c9 0x41c08141098212 0x42e2b281e48207 0x32461448c91050d) (w 0x11421f8c3f10ba1 0x1540e34ddd88ce 0x71e2a0862a80ab 0x1aca6efcb8309d5)) (q (w 0x1d626f0c08f0132 0x6436147598d66 0x37366e683309bc7 0x14d629a890b0b91) (w 0x3222485c2a314f1 0xadc5394a79898e 0xd344bf4c898c2a 0x379e12d828c9bcb)))) (q (q (q (w 0x15942c28cfd13ed 0x10f432d83470d42 0x12444e988b30972 0x192c045809d012a) (w 0x141c2bd85ca9bd3 0xd5c1fe86c9036a 0xeac02486a703b6 0x31c25780e1074e)) (q (w 0x1e6c3b987d10e22 0x19436587530db2 0x177c4a886cf0d7e 0x1ecc304860b0bb6) (w 0xbfc331814f17de 0xf1a0dac3bf0602 0x76c0b843578bb6 0x177c1d083a50d4e))) (q (q (w 0x2fa432d41718bb6 0x37a450541db8c96 0x278c67889d4874f 0x192c2c6865a878f) (w 0x15ee50588f7140a 0x34fc3458cf113bd 0x1aa2364c57b078e 0x37a669f87d18972)) (q (w 0x37ae00887d113a6 0x22c04e8ded8d92 0x37be2ff89410c12 0xff42d8874d0ee5) (w 0x31a3a6c4eb062a 0x1abc0058df18db2 0x2f943a684cb15a6 0x1dcc2578bda8e9b)))))) (q (q (q (q (q (w 0x2f9436786bf0f36 0xff43bc879a97b7 0x132c09584eb095e 0x155c3bb477997b6) (w 0x176c275831507fa 0xee01d89ae8eef 0x28044d8846316c1 0x15946ec8a0b13c6)) (q (w 0x1abc3a983590a0a 0x125c3bb84c10996 0xeac3bc897f1b0a 0x2f9405881bb0e9a) (w 0x2fbc68b80dd01c6 0x1b9451f87ab1456 0x1c74392872314e2 0xcb44a08def04c6))) (q (q (w 0x177c17182e1059a 0x181c2ff85dd0bb6 0x85c0a786090c16 0xeae10e821f0422) (w 0x1d3627383bf09d5 0x278c500884b1361 0x1ddc3458c248eef 0xe223bbc6090c0e)) (q (w 0x6cc1d3877707d2 0xdc40b881890362 0x1f6c3ec87570e1e 0x98c5f785b1011e) (w 0x1b043d9875f062a 0x1e943d38a7114a6 0x177c3a687a30f5e 0x136c30486070cba)))) (q (q (q (w 0x6ce2ff8941074a 0x31c0b881b101c1 0x19436586d90e22 0x1ebc3608bef0d5e) (w 0x23c364849709da 0x1824305808b013a 0x5c62ff8941073e 0xd5c1d2c1db0021)) (q (w 0x1abc0dd84970ea6 0x345c07183c509da 0x28fc3d58a2b17de 0x98c39287230dca) (w 0xe7c2ee85df02e2 0xcb40d984cb1282 0x8741d582e3059a 0x53c10b8211043e))) (q (q (w 0xdcc52841718656 0x278c50089d51362 0xd5e2bd81db0377 0xe7e34584b91161) (w 0xea0ddcde90375 0x6ec4ff89e10922 0xf1428480b106ae 0x1b9451f8a2b01ba)) (q (w 0x177c13187250e46 0x181c2ff85dd0bb6 0x12e4505403b8c12 0x6ec1abc9d31166) (w 0xec045809d0d92 0x5c41f483c1077a 0xcb44a081b30982 0xeac17182e1059a))))) (q (q (q (q (w 0xcac30486070bfe 0x87c1088217029e 0x38c52782628077 0x5c62ef803d0132) (w 0x6ce4ed859311d9 0x6ee4758bd91399 0x114c12d8135058d 0x32dc207845f0572)) (q (w 0x6ce32d81b30376 0x280449c8bab1361 0x192c0d941bb93c6 0x344c49b41b38376) (w 0x157c5e981b3057a 0x31c2de80090336 0x1bf43b9849707fa 0x1d3427384eb0db2))) (q (q (w 0xc0433289510d7e 0xcc405882f505fe 0x345c06e8b2117ca 0x1eac35d874517de) (w 0x1c8416f86e5147e 0xb8c4a087250e46 0x177c2fe82cd04c6 0x17fc32e80d504ba)) (q (w 0x6a4304860b0c0e 0x5c401d84db0656 0x11741054009829e 0x24dc24889d3135e) (w 0x268a063c9ff13c2 0x3120d9ccf11ae2 0x27244d289db08da 0x33c40d9892a818b)))) (q (q (q (w 0x31b40df80c7018a 0xfe40da40c78b7a 0xb8c33284e709d6 0x1f9c1668be50662) (w 0x1c1c37287ab0e8a 0x5c401d87050e16 0x23c04a809d029e 0x22844d741b38012)) (q (w 0x24aa0dac9ff13c2 0x273c1d3c9a31756 0x6240da80c519e2 0x31663685bd018e) (w 0x33c44e78acb1345 0x14ac0198aec818f 0x27744e489a508da 0xd40c486a1018e))) (q (q (w 0x17f40628a4d0abe 0x182c30385ff0cba 0x16f426d832b0c12 0x199419840c598da) (w 0x27220dac4e7018f 0x32fa1d3c9cf074e 0x22a445788990906 0x6ec1d384b91146)) (q (w 0x6cc63680c506ae 0x181c2ff865d0bfa 0x27404586090c16 0xec1718009012a) (w 0xee2de814f02e2 0x24e449584b91131 0x5c634588b0818b 0xb8c16f803b1bd9))))))) (q (q (q (q (q (q (w 0x27404a82cd1282 0x18242ff80090116 0xee37680fc8013 0x228a0d9c5ff1bd5) (w 0x12e445488af1756 0x98433381bb074e 0x19740d980c50b7a 0x24304860b0c0e)) (q (w 0x6dc06340c585c6 0x1b043d380e309ce 0x36143c58113144e 0x125c17080c5013a) (w 0x316004814f0bba 0x44c51387a70369 0x53c2ee8d850f16 0x15946ec81ba818f))) (q (q (w 0x1dcc1fe85bd0b96 0x38c59086bf0372 0x6ce0a78bef1a2e 0x20bc4268bab1081) (w 0x1fb41fc8bd310b2 0x14444fc41b58b7a 0x76e0ed88f9140e 0x17744bf8347036a)) (q (w 0x182430586070cba 0x1c540d941b5813a 0x6d43c587870d82 0x181c32e8be509d6) (w 0x5e40bf86090c16 0x314004817302fa 0xb344a082e3013a 0xbfc33180c70942)))) (q (q (q (w 0x53c19886650602 0xd1c5f581da8367 0x2c844bf81b917a6 0x1c545f78d1701c6) (w 0x1e943d486c1144a 0xbfc18081b30f5e 0x5e40bf85dd0662 0x314004817302fa)) (q (w 0xb344a082e3013a 0x168c0ed41b3829e 0x2f4c2d681ff0ab2 0x1a9435189510166) (w 0x6e40d6874f0ea6 0x2c845f2834706b2 0x2fbc68b80dd01c6 0x1c543d58bdf12fe))) (q (q (w 0x1d1c3a48a250dc2 0x12640d987430e8a 0x5fc2ee80c70942 0x240b9817d02f2) (w 0x2504171809d018a 0x76a0d9c14f059a 0x1b7c512897f068e 0x6cc10f81b701c6)) (q (w 0xb3404e82e31282 0x5e40bf814f0bba 0xe920d9c0c50012 0x6d6166894105c6) (w 0x76e4ee8cf1139d 0x5e4062821f0369 0x27da0dac00902fe 0x7fe47b8a051482))))) (q (q (q (q (w 0x2fa447c8589140d 0x6ec0458666874b 0x6ee2de865d078e 0xe940dd859305e1) (w 0x6ee0bc817f0a1e 0x25041d3c25b14d1 0xf1e20782cd0757 0x24c44fc89db139a)) (q (w 0x182c30385fd0376 0x314004817f0c12 0x19846e640c58366 0x32bc2a683f30cca) (w 0x27dc0ff8abb135e 0x5fc0a785ff13a6 0x6d40d9800902f2 0x2417180c48013))) (q (q (w 0x12041a186248013 0x3342448d32818b 0x27461c8d848367 0x196428741b58bba) (w 0x7fe41989d08377 0x22a2241c5ff132d 0x192c5ec449185c2 0x2434680028a23)) (q (w 0x22c04e81da8013 0x44004848283b7 0x14544f3400985c6 0xc41408b948a2b) (w 0x118442583730f42 0x2cc2140c4610c6e 0x151428245598572 0x162609e80dc8af7)))) (q (q (q (w 0x7fe4fa81ff1359 0x24d22d1c69713f9 0x292c13146258d2e 0x1c9451f8b1a8cb3) (w 0x20cc13189b1134e 0x5fc2ee85df013a 0x198e34b84828cc3 0x6d44a080b11631)) (q (w 0x128c16c80490ccb 0x118423189eb135a 0x277c503829f0bfa 0x198c4e88b310c12) (w 0x120c3478625053e 0x120c30385a30c16 0x28fc58d89668b47 0x5fc13187250d2a))) (q (q (w 0x198e04e85dd0bbe 0x198c4b482ed1859 0x258c4b6868b12e2 0x168e24180090b46) (w 0x24940f0c1e10eb9 0x257c53e804906d2 0x258c2de85dd1756 0x259c14087f48cc7)) (q (w 0x196a331c5fd0cc6 0x25c42b28d85092e 0x1e844b38b1b0a0a 0xa0451f8a2b0c6e) (w 0x1c94391846306e6 0x20cc2a2826312be 0x274331896902fe 0x25ac490896512c6)))))) (q (q (q (q (q (w 0x17742ed85df0bfa 0x182430586070cba 0x198e2d184830012 0x118c49c829f0c6d) (w 0x19844fc46bb8d1e 0x1aec4f146c98d1e 0x28fc58d86c90d1e 0x182c2ee85fd0e4a)) (q (w 0x27433184830c12 0xb6433246bb89b6 0x199602485fd0946 0x26a4332868f13f1) (w 0x276c498829f171e 0x177c35d826302fe 0x198c24186090c16 0x1a644f346bb813a))) (q (q (w 0x269a364c6630906 0x120c36488330d32 0xa0449c46c98cc6 0x98a36cc9ef13c6) (w 0x5fc2a2856b145a 0x279a37ec5db0bbe 0x1bf44ed89310502 0x1aec364868f0db2)) (q (w 0x120c304860b0bfa 0xa0604e86630b46 0x145627e86990a29 0x2c6435dc2d91281) (w 0x145414046c9889a 0x78228ac4830cc6 0x113458c41e18bba 0xa7c16c8b311282)))) (q (q (q (w 0x1a3c47089271362 0x17f453e83691aba 0x198c2de860b0cba 0x120c28a81e10b46) (w 0xe3c59841e18502 0x18241b9892d053e 0xa040f0828f0c16 0x16f4241865d0bfa)) (q (w 0x2da20f0c6630b46 0x1eec4a0870d170a 0x176c2b5850505b2 0x784482428182fe) (w 0xa3e3478a0083c3 0x30cc5d989ab0cca 0x277449989cf053e 0x181c241866303c2))) (q (q (w 0x278a0f0c6090c16 0x24e21c7ccb70d1e 0xe3c226c29f0d1e 0xb640628940871f) (w 0x1974496845f0d32 0x182c30481e1071e 0xdd4018852a8a2b 0x168e65b8dbf197e)) (q (w 0x1a5c2d18cb713b9 0x19742fe8515053e 0x14560f086090c0e 0xa1653f82850a55) (w 0x14560048515159d 0x265a2d1c5d30a1d 0x284228ac5ff0a2a 0x117c105466388ba))))) (q (q (q (q (w 0x24844b2895f081e 0x257c34789b08417 0x32fc226820a8e23 0xa3c4b5420b8e22) (w 0x136c34686d8851f 0x33c2105c7110416 0x11362ef8b9115f2 0x227404a81470985)) (q (w 0x5fc22684970972 0x25a44b8840f08be 0x367c2ef892112ca 0xfcc26d837b0a2a) (w 0x181c14785bd0416 0x18240d4800903c2 0xe3c2fe865d0c16 0x82e0f0860b0c12))) (q (q (w 0x2252147c84712e1 0x24105828f0d32 0x82c1c78d368417 0x78400486090c16) (w 0x14143db8cf08417 0xa3e37e856b0116 0x25944b4817f0a8a 0x26921c7c5db0bb2)) (q (w 0x15141408049197e 0x17f449689db053e 0x1454105838f0c16 0x1136304800903c2) (w 0x32e4493837319b9 0x32e422644c38c16 0x82c3048009071e 0xa3a36cc1e10a2a)))) (q (q (q (w 0x367c36c893102fe 0x176c2ec84c306f6 0xe3c0d4860b01aa 0x240f085150416) (w 0x1412147c44d0c12 0x1bf42b581db0f6e 0xa3c6c989f31b2e 0x9742ed85d90b7a)) (q (w 0x14540d486090c0e 0xdcc14241db8416 0x182465c8d348417 0x76c567860b0c4a) (w 0x17fc4cb81e10012 0x76e1b98ca88013 0x23120f0c60b0901 0x182c240890b0012))) (q (q (w 0x28ac5958502850b 0x367c6f2834d0f0e 0x192c2ee85db11a2 0x88c679428f918e) (w 0x316407184ed0256 0x53c64d8aa3018e 0x289c04e80090bbe 0x44c3d3878b0d82)) (q (w 0x73a063c5dd1b0a 0x2c6a042c0850112 0x1444147408982ae 0xb7c24b88bf1172) (w 0x2446480c7059a 0x31c34788c0818f 0x2334231845f1196 0x31e00482850c12)))))))))) (q (q (q (w 0x31c095c68b11a9 0x14aa063c009119e 0x159c54441579b7e 0xe3e2318082851f) (w 0x8cc3e68d3b00e1 0x2504476825b063e 0x25941c882cd05be 0x3540cf815708fa)) (q (w 0xa1406382a30d1e 0xe3c35c85fd0c12 0xa1406382a3033e 0x33ec60d407181aa) (w 0x2da418987cd0342 0x22fc45c829f04b6 0xb6417688c11126 0x233446c82e305de))) (q (w 0x1c400486090bfa 0x2da44a040c78d72 0x278c171896505b2 0xa1406a838f0c12) (w 0x31c0cf82a300e2 0x36f452f88cc80e3 0x18242fe807108c2 0x38c2850012))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,1835104),(2,8117522257817988202537),(4,572022577175011353),(7,14794586003383372529668),(8,2064508),(9,6899911046515867852950),(10,1126002723462176941),(16,130868728892618215167950853),(27,14499618272979467206722),(28,619032286222306828269533659270),(29,14757800599428658323474),(31,10330505473189352775685),(37,9740205152083120300036),(39,7416419876731041923217),(41,7969898772232433631384),(42,60453080175277038141374608),(50,14942214005766452543494),(52,534854781291855228594036088977),(56,75264155491001278721859609),(64,129660245848911147956273160),(65,900821091886612632),(66,941353488532947089),(68,309521886043776934582967484436),(87,111225861386506744800010320),(91,1764762774112797123438590556241924),(97,136901345820841),(98,76775054659769705780699190),(102,628941247846624910751009652919),(103,100066162573463),(104,117658348617879),(105,3800421132487614603289),(116,977380636888342677),(119,12544348970109400285204),(123,7969822190145161461781),(124,1396185707433091094),(129,119857371897885),(132,1531270608053346333),(133,90678180443985650374705164),(135,1585320400517308437),(136,14093884496543493054526),(137,3449173),(139,8707655931443618734229),(147,14093884496544901898271),(148,10330460425648139870228),(149,1139547606197600296),(152,609128766129402734851728318598),(154,139653010940059),(157,1144037465621422271),(169,1582186419313723367543556622385158),(171,9187586561223578550438),(174,7600927858112328761478),(177,9187491964736656031880),(180,131945757810729),(183,68627764261104864486028861264128925722),(184,1139547605392293916),(193,13134590743870720876589),(204,10847144907794660253730),(205,10847144912193109418018),(209,100067236446375),(210,126455515512999),(211,126456052408487),(217,42207532678108844387468964806379626630),(218,35968937717279887567536136),(221,16980418781),(227,66528037609527),(228,1121496924341739686),(235,562195986370959680856852267883732960378914),(236,15768827496442123310264593983873584913044992463107832351424518),(237,609136322764451669309830643864),(240,12214853751),(241,2695449),(251,285875019621617887318861433984877724999413681929453574),(255,594280135451020834569070125081),(257,2150158272584468679683760567369732),(261,609136322764451670959098110135),(262,16040960191),(265,21103786607843360405955800021114101766),(276,122105640140007374858846224),(277,510089633756279616533794332806),(278,8120770601),(279,8892258482369363951750),(282,153933305774087),(283,7600927850414807957638),(286,5071211532096787967487031337435288),(288,314466089639728553464204509209),(308,136901480063124),(315,1396149973036613654),(319,107599010140682712871411717),(320,338953308790643499152744512124208615333896),(323,855785096552431766),(327,153825742628452977716961403045848719425542),(331,12282405017),(344,12949965645805820968966),(353,104466155389082),(356,1148550411634532553),(362,139104127131760),(373,1720444882952634419),(376,1409068),(381,103374594995273491332653087),(385,11437512782895236112425),(386,11437512782895235981337),(388,14093884494345543311407),(389,14093884494344469569567),(394,1720444884026638398),(395,6899911046514794012822),(396,7600927858112060326022),(399,9076640358562769789097),(409,138001259675772),(411,67),(416,1613958),(417,199),(418,1728646),(427,9150580424255361155100),(428,11953940561512800755716),(430,9335025397028340605076),(433,116561924391109),(434,125358017413317),(435,8412688191692790612104),(438,179226167279687),(439,179227241021511),(440,179227241136199),(442,628947897750357092145951211654),(443,15436677319),(444,15436792007),(446,583981373029461656867476285911297927299145),(462,3300891446511098657377077607645892431837339656),(463,9335174019114578346012),(465,1396198906136059959),(466,8744788083430233243692),(467,1139545959749345463),(469,1139545959749312570),(470,2271899778577775274351287710793772),(471,1679494),(474,1794182),(475,1925254),(476,500914421643819640010762882085025894088710),(477,128657491853447),(482,1531270608053706772),(483,76473634857100590554030133),(484,4683329373911281747709321345976836822466428934),(495,1080987069898653840),(496,136903694803128),(497,1144037465621479582),(498,1080995317913796782),(504,111225344855152481960067089),(509,12396644407632368042000),(510,12396716465226405969936),(511,1121500773102297238),(516,12618104424505784590406),(518,14647120165776485146642),(522,119861130461395),(527,34897321543169625273682133252905635614066047623204),(533,125908645748947),(537,125908645748885),(547,37178306339835773781852182),(552,999917878962077846),(555,127006881472551),(562,8523364151435908800665),(570,12618104422856248696854),(575,279803768023152512159233417241),(576,1490998),(577,16644038775),(578,1474612),(579,15237582615369187237914),(581,9076793500193768792262),(582,995415926924337330),(583,11437445230550093045801),(584,963856087936147509),(590,12986944727088997072925),(600,1139531116543770772),(612,108203030288100962167349295),(616,12913153249393756520478),(617,77078097811945552831226054),(619,1008928926708973726),(620,126456052433063),(628,1441187619047350281),(631,886458764565334368698143006761),(648,1139536614571597997),(651,1139540463466479816),(662,1121527164602728614),(665,8121016421),(666,2292184664666116057855129167724617),(668,8121098343),(684,616563963000060352773223678104),(685,124826092412250233525387314),(686,3501600854952173199940238378237804597796372498),(687,89464680070535919931039782),(689,1067482317055287474),(695,9076798002144061472947),(696,14020088513050473889869),(699,105565196886075),(701,107598567396306946577735716),(703,139103993372892),(708,1261096408027676692),(716,1135039063399366828),(717,17114816570),(719,17978342792608882045847998855509549887244278937122912692387844),(721,16175194341),(723,13577312601638340780073),(728,13503521126143666995246),(730,140203907670214),(732,12617996332616766644249),(733,1144046262788374702),(735,126941897095542867908812885),(737,874024055299688328855720280096),(742,279807698323392388059248328736),(746,111225344855152483302383633),(747,1085498366040080493),(758,15938536383717355175986),(759,76473745632150523074953414),(760,15237542063728671211542),(763,16845807764),(777,16712130686),(789,8121024567),(793,12482781237),(812,1535756613347213332),(816,5111721877708502557929158906028057),(817,8449599695888792043721),(818,262728563218858025306001201882404932100121),(819,314470925711887851907893633044),(823,25692736069540179337207812),(824,107599010140683813456879657),(825,12349513749),(826,7),(849,14351864145614343290884),(850,14352044320389790793794),(851,14499438098204019703812),(852,1277980),(853,14647012050793696116740),(854,115457101755155197662519358),(855,14610172612439680614406),(856,14794766178158820032578),(857,15089733908562725355524),(858,15089787958356128956422),(859,415961757322706005379592093700),(860,207),(861,12483272757),(862,130857387614409),(863,14351918195407746891782),(864,3547417),(865,193140408490553001469529890820),(867,3252489),(868,4990010093462466257053880012480565),(869,14462598659850004201478),(870,14757800630218742456338),(871,14794640053176776130566),(872,126035018195834416413818922),(873,32702415028987189600061777988242621852080230498310),(874,15385134061506068627506),(880,3449113),(882,3514649),(883,3121509),(884,571990564950823309456392192134),(885,1040505),(887,3350811),(888,76776124706047714859458758),(889,7221379649562506696173300260044821),(890,3481929),(891,3481959),(894,37783322697008991370027028),(896,3350823),(899,3449129),(900,1022612829910598193043928178770),(902,3547433),(903,3219755),(905,3416365),(906,3481969),(907,1582186420220897410657437207363590),(911,309514329408655926586499080200),(912,3449141),(915,2576121065839630201904018821029924),(916,2547993),(918,3449143),(921,3547447),(922,3383611),(923,3416379),(925,3350845),(927,79),(933,2576168112700828914875934930616368),(934,1585320401457225760),(936,9777152703221035737092),(939,3252551),(940,12064467880474358890500),(941,314473646385228250089387319337),(943,3449161),(944,3514697),(945,3514711),(947,285879952189649324631225289022997450960780896705519622),(948,277332120402588647808542720046),(949,14610298737421724516418),(950,4361228154418754740303500282036358),(951,3252585),(952,15053020595190753755202),(958,1867876),(959,1884262),(961,108203546837467422882717769),(962,864776898751234107),(964,3383639),(966,1396180759362289671),(968,2892119),(970,1753174),(972,127006882062505),(974,1481701871268823048),(975,95668115996806),(981,3514721),(982,990909030103941254),(985,3416421),(986,3449189),(990,3383655),(992,314467903545007346266996662313),(993,11437512784544503603238),(994,38387453524891685003911241),(997,11437512784544503603222),(998,1107986675685277831),(999,135802438246554),(1000,139103053717532),(1001,5679763009678207904344244589051912),(1003,14647012061241271173124),(1006,67103352950441143751065734),(1007,2695465),(1012,57430876342741401599279254),(1013,11437553318590417379366),(1016,15237560108916392214578),(1017,102266125385793),(1018,15369666760),(1019,136905774383190),(1020,16980582464),(1021,3763523139640452431888),(1022,10957874945921974403120),(1024,37783433354953239219109968),(1025,111225344855152482161369129),(1030,14130642845363660521497),(1031,29319845686869884097691656),(1040,11437445230550093021225),(1049,3726625148993387438105),(1050,837765198806908986),(1053,1582191373794258791633498526580740),(1055,9298280528216434114646),(1085,991287),(1087,12987070831176964505632),(1101,7748489604917038250108489502212158),(1104,127008023060646),(1122,1376296),(1136,99136086609449551411879961),(1139,7600927850414539522182),(1154,1736788),(1157,136903694672041),(1183,12953510069),(1184,1523770),(1185,111225861386506195044180016),(1186,8518926504459893220884852127547440),(1187,855784546460819582),(1191,1531277205727518740),(1192,119688341966159519812812806),(1194,138550008356917),(1198,1445673074249875476),(1211,2080894),(1212,99139259521501017833545753),(1213,16980598910),(1215,12544168821175362166809),(1217,10469515323),(1219,11363649243207575085076),(1221,1135009371148746817),(1223,51510160895823749418672850371321397252),(1225,1966192),(1227,2031736),(1229,139104932053056),(1231,10330505466592283009044),(1243,954858789118541908),(1246,84628386370166254490329113),(1287,16577396917),(1289,886458763938104537795170590761),(1290,1121531561642467497),(1291,2271823009066154195719340926566406),(1292,3416373),(1293,2576128491667288936085706539925510),(1294,1876077),(1295,2150185509078721673959301611405318),(1296,12148162581),(1297,16980517093),(1298,3416405),(1299,3547457),(1300,92919873019913),(1301,3481957),(1303,1582191373794258791636246970105860),(1304,257511175503540295367609548808),(1305,1638472),(1306,3383607),(1307,2629943),(1308,2941285),(1309,3416445),(1310,12544240884268099248148),(1311,3514709),(1312,16175112365),(1313,99517144965268),(1314,117110136447129),(1315,1062946280693801105),(1316,117110136520861),(1317,2793781),(1318,89464680070535919931039752),(1320,1121518367436087494),(1321,3547445),(1322,2292179711696774761222180664901661),(1323,1108005919152103602),(1324,3449175),(1325,3137879),(1326,40877493286893092701463155112906776658),(1328,3137847),(1329,1531274456545304595),(1330,3137905),(1331,7748452462183015252642955118198902),(1332,1139545959749345458),(1333,1582191373794443236556237485244420),(1334,12282405033),(1335,3137895),(1336,3383679),(1337,1121531561441165465),(1338,12986944728738130567197),(1339,136903694934200),(1340,93998668479510228742160406),(1341,1661896990164615260),(1342,9372067517708566831302),(1343,9076770979996407218326),(1344,1535780805556273184),(1345,1589806406750830624),(1346,8302007727800892760212),(1347,972894631593811989),(1348,2150158270771006118235229424582662),(1349,37783433354953238614933524),(1350,292172589650934328110566522900),(1351,2548009),(1352,10957897434779428896790),(1353,3137889),(1354,12544240881519320178708),(1355,13134590746069945851940),(1356,977365239832690760),(1357,15385071003414905503780),(1358,30528955996469640005132313),(1359,136903694672053),(1360,1121531561575383193),(1361,10330613566177009647636),(1362,991319),(1363,107598567396306945705582628),(1364,93393098625440303915671572),(1365,89766911556991165378666532),(1366,977391630326628436),(1367,27808503967441503524167700),(1368,12550865077),(1369,2292162365120612586711660286345224),(1370,102816485286041),(1371,16980418733),(1372,7748752016770159183487358692892704),(1373,15369674953),(1374,7121258459103539544200),(1375,139103590449325),(1376,4685981958111478079561),(1377,12987016787981905764384),(1378,72543814291110806080848008),(1379,3219739),(1380,2695489),(1382,89464347758918368374235141),(1383,1572928),(1384,1144053410284159072),(1385,2576128492272046993798200480104454),(1386,102770058275970783453151252),(1387,1531271707766587412),(1388,1544788004811014176),(1389,1445708812874547232),(1390,101166412267655),(1391,1876102),(1392,34155881083312061513310249),(1393,30528955996465789566951449),(1394,136905171460262),(1395,74357461157846844609806505),(1396,12581165904211053412388),(1397,314470926117851349310339678249),(1399,1947311891813782304172406491709446),(1400,1387138925356941332),(1401,1139515171880190106),(1402,9261256434031359631513),(1403,959367887847833757),(1405,1245208),(1406,14056905430107817787460),(1407,68626385290013864731876430773832441957),(1408,75264155635145607010123828),(1409,207996898847158477818741964804),(1410,11437373172956055093273),(1411,1107994371125469286),(1412,10921224649951651635208),(1413,89464679944432381115793433),(1414,1531291499445788692),(1415,8523368657784919367830),(1416,14093884482798926413883),(1417,1134990673343586328),(1418,3136315816840481808389),(1419,1135043453592805429),(1420,9076667381809868628118),(1421,12544348973407935283220),(1422,9187383881097264046233),(1423,828759099801133065),(1424,10330613552982870097937),(1425,1013428677709832349),(1426,99135754568056224639754248),(1427,9335025395928627650708),(1428,11437512780696078565398),(1430,12550840468),(1431,1144019866925113397),(1432,136904701575352),(1433,1400637077976170504),(1434,1144031965311123575),(1435,136901345747092),(1436,1144040761404145783),(1437,5152341173534668555024111376777366),(1438,2393581853172035332874720546177092),(1439,66528373252197),(1440,93696104730988573316489263),(1441,8117346601489669456017),(1442,14093884498194169839678),(1443,1891580571160510556),(1444,1040449724912951465),(1445,12618104419007823659030),(1446,135255433986159),(1447,17046642807),(1448,1531274456680013844),(1449,1876037),(1450,1491065),(1451,14093884496544566927454),(1452,279803768465896887926399508505),(1453,1108012515214614567),(1454,89464347812967061796331528),(1455,172880391634971897449285331096375063085062),(1456,8523395679932774949014),(1457,8121098281),(1458,1058450378587562157),(1459,7932955736791659724959),(1460,1121502422638190758),(1461,986392784549593245),(1462,105560431951936),(1463,1387163114612752404),(1464,9408965512754617630815),(1465,33615953909756450349054972688480033772165342150662),(1466,1080989263015518249),(1467,103374594981762692249215001),(1468,1878051627853185044),(1469,108203214782563847118823462),(1470,13208440776058035019814),(1471,13134568228071808999492),(1472,881516070392483148200608563220),(1473,2292174757820739162940200003551238),(1475,13208332683067693391913),(1476,279807093712908632553433726984),(1477,252563344724350988826827685894),(1478,14093884496544566927422),(1479,1121523315238314168),(1481,8620633217875203537767363846414384),(1482,137455463710854),(1483,34894767849227468366422464835095647484215759716358),(1484,13577880128860883583024),(1485,123314344747336099095494722),(1486,14093884494345342271571),(1487,17614238568164229386743450646725435398),(1488,1121523314097307816),(1489,1040449724912943272),(1490,9372054006909886062790),(1491,945853897755955137763760128054),(1492,16711606453),(1494,1121519464799273012),(1495,123149664657433),(1496,2810137),(1498,6287752498754880331020211216056324),(1499,4685981958108927680553),(1500,314466089639728555113471746068),(1501,1008892082800304153),(1502,14093884482798926438459),(1503,10367525083570372157460),(1504,309519165702428380786294333465),(1505,2271892346101135253292025345753104),(1506,13134568225872584024105),(1507,688333048816540436867087261714),(1508,314466088827954716780368412692),(1509,1445725306757038142),(1510,129661463554701342867070988),(1511,15237830327094399754299),(1512,1720444884832141391),(1514,688333048816540419273290604562),(1515,12080128059),(1516,1139548160047939757),(1518,1531270607986597908),(1519,186922681524244),(1520,19184747949722165832991921955308787927175894593309051931721734),(1521,34155733495848673559027785),(1522,193520556695584),(1523,9224480026828995969150),(1524,1139541005369638956),(1525,1657386792259280944),(1526,16980123774),(1527,153933775577095),(1528,12986944728738533384224),(1529,115457101795695838296940591),(1530,25577148472198889723119323250354501733581555138566),(1531,13134568226422339739683),(1532,118479416146543790589607942),(1533,99516339626008),(1534,127008023060591),(1535,3791545930403809003446374208012030985399115782),(1536,49187399129987718660769329979488223240),(1537,402943173672859391269022351191967524921361),(1538,10920940892388331905032),(1539,89464348029139843910148101),(1540,421969742677092898114105378711087295365124),(1541,107900983327660189825122374),(1542,1139536611080765480),(1543,8117522257819062173820),(1544,3791507817615253956627998588333557120564887568),(1545,1657386792527921231),(1546,186923151433795),(1547,193520556802127),(1548,14020088513050473832525),(1549,35727181041000252258211704600729485446),(1550,115457101795695841316945967),(1551,18445249447015289697669830032568221702),(1552,2048768509300306193827614299308036),(1553,7261949424761318277202483706642470),(1555,277332120402588647808542720049),(1556,10920972448372451778596),(1557,1531270607113715731),(1559,240188780772717486579109855257),(1560,4685909891718796730393),(1561,136903627710648),(1562,38387564205351178317865007),(1563,2810167),(1565,3791270979592536053018604915250385118984011782),(1566,84633994675830989344940040),(1567,14093884496544365551703),(1568,2892057),(1569,314470926191660845255333904446),(1570,2576168112700828914875934930878544),(1571,31133308234815862561234985),(1572,14499438109751106387972),(1573,9076622342513851834518),(1574,14093884494345342009395),(1575,68916889258322026468835528),(1576,2941239),(1577,12064648055249806393410),(1578,11437553318590417379350),(1579,11363649242107861958661),(1581,128654404575399),(1582,267425577257171164430682325012),(1583,136901748498601),(1584,1121501872815267965),(1585,3023169),(1586,12483272769),(1587,102266662002753),(1588,65289927305007552445276183),(1589,1416267480067569535053966754091104943032442886),(1590,89464679944441726964629529),(1591,2892105),(1592,2576168111189487141387865214869552),(1593,14093884498194169970782),(1594,84628386433217747979804692),(1595,1148557009912217778),(1596,292182262238213470250569220116),(1597,35666780080896418228256788),(1598,292183169190855145392598917140),(1599,11806353092076257017881),(1600,29319919496391667547873300),(1601,111225344864155832655675433),(1602,2576145827663652890332513010057222),(1603,12618469227620675018774),(1604,1121523315103834265),(1605,13134568224771864559652),(1606,115465033918153988346789950),(1607,14093884494345342271579),(1608,57430765657770610398552216),(1609,2576170576490284032236265043787782),(1610,4259615215139179625607818890244983145778774022),(1611,990910679707459780),(1612,7969822190145161461783),(1613,11806488226453558517792),(1614,12618104422856248696902),(1615,29319919527918515348176964),(1616,13577835024694687432752),(1617,42207978893596004802757520400305283222),(1618,1042376947105171238961067270152),(1619,63477898215840277688793395428265082942),(1620,74356907868128918665347224),(1621,75263602232841539813818520),(1622,2576145827361679770914531381215273),(1623,279803768797938281252567457817),(1624,12987016787982039982112),(1625,2810206992015150592083740743505054499909124136),(1626,292183169190877664491053121606),(1627,136903627808952),(1629,111225861386506744732852297),(1630,980554900165229981190756499462),(1631,1121531561441304760),(1632,21103644591356310488466182758950109190),(1633,1711436585126092892),(1634,63477776684810690564831013789095395415),(1635,1878051627853299780),(1636,1531349773562060882),(1637,8117540287062857719961),(1638,7971754532725210308949869229817860),(1639,118780098020886115820675078),(1640,2393581843499448031193139580682248),(1641,136904701427878),(1642,8302007727800892956829),(1643,2576168112700828883325445483077654),(1644,1144037465621504158),(1645,75263565330344543872532632),(1646,9187446939738518765720),(1647,314473646569853338256736239648),(1648,2576168106353008928520021565685768),(1649,99516339626068),(1650,215420307215227240267938709524),(1651,74356907868130567932788888),(1652,136902151151794),(1653,51513264203524986388969750141889331220),(1654,215421214057188421827633004564),(1655,172881887523589297107181947861687311925254),(1656,1121517267924459668),(1658,11437535316287005581337),(1659,1585320401456734217),(1660,13577312604388730216457),(1662,107598382910851808959569961),(1663,982954919004746136508650536964),(1664,15503646889),(1665,12148170806),(1666,12987016787982040137801),(1667,881516070650823149021578166292),(1668,11363649242107258019859),(1669,114860497212369227316109332),(1670,16845856892),(1671,135255433863337),(1672,138551350435869),(1674,117658147291287),(1675,84628386370172851560062996),(1676,292172589650866774116155965448),(1677,108203214796077944535818278),(1678,38388006967746293205270566),(1679,2576168112700238546995334984499229),(1680,16980582512),(1681,16711024704),(1682,136897654292544),(1683,38388006967742994066366513),(1684,106390158108042179646136352),(1685,115457101795695840645857311),(1686,65139919988403118505392991128179048454),(1687,13134644792563942072356),(1688,13023932792477858832406),(1689,990910679573217414),(1690,1121513962476322880),(1692,136897520074816),(1693,9076626847213796245663),(1694,1139547609150390356),(1695,1121512863770214484),(1696,1121528257067319408),(1697,1139547609955696736),(1698,1121519464665055286),(1699,17114800224),(1700,101167217483841),(1701,17114800252),(1702,14093884496543895527471),(1703,12148170810),(1704,945879886450987580949023612969),(1705,1121513417351700637),(1706,12986944728737324990481),(1707,12986944727637813633041),(1708,12349513786),(1709,1022612829910917951368129683543),(1710,14362935495),(1711,9076667381809868628134),(1712,1891547581784653856),(1713,569521335108098185618378334308),(1714,529898789746523374932995088436),(1715,11474424317879643684914),(1716,139104126631980),(1717,12550840341),(1718,74356059205296692592320662),(1719,2576175541550174855654607950430237),(1721,9371972910221762240575),(1722,1744480360882367976155257424183302),(1723,100064081485887),(1724,117110539198621),(1725,126041880303552395066245140),(1726,15385147566806989971476),(1727,12147916858),(1728,10330613552982870114321),(1729,14093884496544902397999),(1730,12544200348022960726041),(1731,102816686710932),(1732,1396185707433091110),(1733,628946083992661255283329531944),(1734,99135754568056224639950865),(1735,1121501868788023360),(1736,136903761911961),(1737,8486529193584326156325),(1738,1080989268317118505),(1739,1080990369708310633),(1740,945858734049520399439909863476),(1741,628946083992661247586210603072),(1742,11437373172956055117849),(1743,8412616109903590531145),(1744,14093884498192760496190),(1745,5679703623014914463241523362799636),(1746,8855446054062535483441),(1747,8855247895676850700337),(1748,1080962875004944449),(1749,1108015815964745894),(1750,864791192402313269),(1751,963869284827586612),(1752,309521886043776930732528926745),(1753,232729430778677854476209165504085757659923868658302982),(1754,15975317252734615683097),(1755,101167217746073),(1756,9150611980242299723828),(1757,279807698323486981245152862244),(1758,136904298930375),(1760,136905171460294),(1761,990879888884989980),(1762,89464348029142592689324040),(1763,11437445230550092947478),(1764,1012664271464551554390421651462),(1765,117108257234972),(1766,279807698175818435469571915808),(1767,250080512621206049824081870856),(1768,101167217713180),(1769,309521886228262389718572482633),(1770,240188780588150954005828599833),(1771,38386973832974677137661972),(1772,139104060407995),(1773,14093884491596093440083),(1774,9187478466035421749398),(1775,479136350120297425260912114390314814521350),(1776,123615100264523036400721926),(1777,193140409339130255956431208457),(1778,102762421292397422382063641),(1779,9076640358562769715350),(1784,14647102133782165250066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c063c7cd1729 0xb344a0828584b6 0xa8c2fe868f12d6 0x181c038800911a6) (w 0x96c3e68130871f 0xb644b588af1282 0x181c2fe82e305de 0xe3c50043918d72)) (q (w 0x1c446982a30722 0x140a004c0090c0e 0x2424040719456 0x262ff89970c16) (w 0x25da1c7c09d1545 0xccc5ca43918cf2 0x251c32982cd1282 0x1136166894104b6))) (q (q (w 0xc8c23ec00912ed 0xb344a085fd089a 0xb5c4a044c38012 0xa7c2618ace85af) (w 0x14561dd8b948987 0xd0c5d0448d891a 0x120430786258efe 0x2cbc50644c38986)) (q (w 0x22d4171889c8db3 0xb8c00847119a22 0x19341918be68ea7 0x2436c85fd04b6) (w 0x25c23bbc4c3053e 0x1de64a08c61059a 0x130e261829f0eee 0x130c15c868508f9)))) (q (q (q (w 0x1dfa261c0d504ba 0x19344bb47779742 0x248430889648f43 0x1ede6d689388f53) (w 0x1f6600882e3159d 0x17742ec84a31ba5 0xacc33c87d88fb7 0x25aa261c47d0986)) (q (w 0x195a3ecca0105c6 0x15dc4b847ed96da 0x19143268941059a 0xb7c178484784ba) (w 0x57635c815c9097 0x2cea01cc6b90071 0x1ae418c48958d72 0x8ae35c822a8633))) (q (q (w 0x306a11bc6b9046d 0x1ae411748b98d72 0x1ba635c86e8845f 0x17ba475c6b91945) (w 0x1ae43b645ef8d72 0x4c635c81308edb 0x198a35cc6b911cd 0x352c23e4663881e)) (q (w 0x275c33c89d491cf 0x2496171896291f3 0x8f24e9cd15058d 0x1de4423825b0646) (w 0x17f431b84630d0a 0x11f433c84c301aa 0x19e434189ee940b 0x28445688a0c9423))))) (q (q (q (q (w 0x28b61718d8e9423 0xa044fd4a4f8d0a 0x349434b854d06ea 0x21ac32982e30db2) (w 0x280c2fe89b30092 0x32dc00489e50c1a 0x18344f242818986 0xb8c332897286eb)) (q (w 0x236c4d9828113ae 0x239c50284c30012 0x32dc4e987e88503 0x238c12d8323002a) (w 0xbb43bc884712c6 0x239c261865305c6 0x199606a82810d0a 0x6d24e9c7a51961))) (q (q (w 0xc8c00a87e90162 0x1de4423804911c6 0x128c4af88c105da 0xa04342866505c6) (w 0x239c3298a050986 0x27c434c86d8836b 0x6d447386530012 0x2447381b5149e)) (q (w 0xa0622f8b30836b 0x368c6b98b930dc5 0x275c04e8b591066 0x26cc2a683f30502) (w 0x280c4f2821f171e 0x266c30786111a82 0x236c506893b0d16 0x6d426180d50bfa)))) (q (q (q (w 0xa066a580091422 0x24ec3088cb713c9 0x25e23f4c0090ccb 0x1e1c2de8a7d0dea) (w 0x198458d8d2513f6 0x1fa44eb809d05c6 0x280c4f28b8f1366 0x236c49d860f0c22)) (q (w 0x6d426180090bba 0x183e26d82810ca6 0x130c1718cb70f51 0x183c3428281036a) (w 0x1bf440287ec836b 0x2c6c69288c10226 0x249404e82e30946 0x17643078685036a))) (q (q (w 0x6d614080090bba 0x183e34c868513e1 0x28b2230c4611661 0x2414081b50c1e) (w 0x55e0cf8156836b 0x280a140c2e311cd 0x4c445b437586ea 0x25cc16c894105de)) (q (w 0x242fe886b0502 0x1dfa098c8e7036a 0xa04567415782ae 0x1fd2098c1310d0a) (w 0x1a143d441b59866 0x2a2a330c665196e 0x28744b1809d16a6 0x239c2ec847d0d0a)))))) (q (q (q (q (q (w 0x130c09882810cc2 0x1f6c4af46658012 0x1ea44b189691866 0x1984332847d0d0a) (w 0x349409888e70986 0x363a098c0090502 0x2414081310c1e 0xbc01882868013)) (q (w 0x27c43ed89b28263 0x28344fd89d71412 0xbc01984548503 0x22625180888987) (w 0x265a307c5470c61 0x12e405540098012 0x199617088aa8cc3 0x18c42a7854b1359))) (q (q (w 0x1ea65ba86308dfb 0x17ea3f4c2cd117d 0x1edc4ab833304b6 0x24f2199c2e3059a) (w 0x8b44d845778aee 0x2fa428747ed85c6 0x13f4318854b108f 0x19ec3d448e385be)) (q (w 0x24471847d0012 0x16d45b18a0691c7 0x1f643f689e306e6 0x180c300847d05c6) (w 0x2b3c46288e30012 0x12ec5b2848c8b6b 0x22246c25b0646 0x1bfc0cd47ed96c6)))) (q (q (q (w 0x239e301879491c7 0x264a164c2c90f51 0xd022dac5b50d0e 0x16d21b0c3610776) (w 0x139223ec47d0fda 0xc41a245b587fa 0xd8428947a99142 0x228616c894a8fdb)) (q (w 0x153e2a785471351 0x2522492c60f0ef9 0x11f4462493b85b2 0x252e0ce879e88fb) (w 0xa424bccd0f0901 0x196a4cdc32304b6 0x17f44bc42d585aa 0x11f6004860508fa))) (q (q (w 0x12024bcc5fd1a1d 0x18043bf49e58c0a 0x281617189d49407 0x15dc4b84a1192c6) (w 0x17d4322864d0666 0x24ec4ea433384ba 0x228645089e28aef 0x1dfa297c5b70a5d)) (q (w 0x26004860108fa 0x11f600482a515f5 0x96c53e844b0bf5 0xb3444188750c96) (w 0x17f444888770c12 0x29f2225cb310012 0x2cc422585b79b22 0x224430388888897))))) (q (q (q (q (w 0x181c30489dc8c03 0xddc475437586ea 0xdd423380cb1866 0x2422585fd0c02) (w 0x2bea225c68b08fa 0x17f453948898012 0x24ee2fe863691d7 0x108404584971685)) (q (w 0x1ee45298a3f04c6 0x26941a685070f76 0x1f3401c893b08f2 0x23b44a0864b04b6) (w 0xb340bf85451152 0x277c4ed82e105be 0x17f44e488cd12ca 0x177e2ee85db0bbe))) (q (q (w 0x128424c8c29183d 0x108464185d10286 0x1c3451f87e70662 0x1eec3dc87b5144e) (w 0x26cc1f9834d0a0e 0xbd4039893b08f2 0x23ec4ac844d0072 0x87c0bf8545116e)) (q (w 0xb8416f82cd12f6 0x27c447c8a0913f6 0x271c435897311b6 0x17f43048869133a) (w 0x1a2c32985dd0bb6 0x11f444488eb0896 0x113455085de889b 0x11f42fe888911d6)))) (q (q (q (w 0xdd2225c44b0d16 0x21da226c6011542 0xb8c69a45df9626 0x18242ef8aa113c6) (w 0x16f400485fd0db2 0x112e225847d0d3e 0x11f600482a50bbd 0x177e44886091105)) (q (w 0x11f623e868d0895 0x180430484611105 0x24ea230c0091122 0x112c23e846108ee) (w 0xe411d8a468897 0x23dc4a0858d0c96 0xb8416f82cd1166 0x112c4cb423b90c6))) (q (q (w 0x11866c8852a8897 0xdd40cf85df1216 0x3404300447d8bfa 0x119c48546018012) (w 0x265c004847d0c02 0x182c439444b8896 0x1824496447d9122 0x25da300cb350c16)) (q (w 0x182c49941e183c2 0x21ce59c88698c0e 0x78245bc2b70c6d 0x44c66441e18896) (w 0x236e10f8c828897 0x7860f086790ea5 0x742475c4b91995 0x167446d422f845e))))))) (q (q (q (q (q (q (w 0x23e6259836091b7 0x7864cb81e1159d 0x23ee15a829f08f9 0x16de59885b70bbd) (w 0x11f444786c914f9 0x17f459885b708ce 0x1a1447d868f0d2e 0x18244f1447d8012)) (q (w 0x18244ec45b7941a 0x23ec49d46c993e2 0x21f249dc6850012 0x22144408b8f0fb6) (w 0x24ec0f04885910e 0x276c3ed89a49277 0xa0430489c91a6a 0x16dc364847908e2))) (q (q (w 0x221444742818bbe 0xa04233845f1116 0x1a64195847d1276 0x1a1447d868f0d2e) (w 0x23ec226800903c2 0x78400485fd0d0a 0x7865a78009932e 0x22140c7a908c9)) (q (w 0x2d8c004444d91ce 0x23d4246895288fb 0xe9432d867b1162 0x13f40f085fd08fa) (w 0xb3416f82e105c6 0x17f419982e30022 0x78400486050bfe 0xcce00486050902)))) (q (q (q (w 0x2484140822d12bd 0xccc00488890c0a 0x153c3184281889a 0x2416481e08667) (w 0x1aa2164c0090666 0xa04164433385c2 0x27940044281889a 0x78433f82808593)) (q (w 0x23b40ad822a874b 0x228417782ed1152 0x119437e444d93c6 0x17f40658d6d0bf2) (w 0xc7414e8131089a 0x244448603074a 0xb2414081e10d0e 0x78604f8c808197))) (q (q (w 0x12044bc80cb1189 0x2450180090c0a 0x32e0ee81a48013 0xa060048daf1239) (w 0xb264d986091349 0xc764eb86091391 0x265a1d2c0a906b9 0x100c0f0444d88ce)) (q (w 0x11f63258b9488cb 0x44246c25b0c46 0xa94311825b0f9a 0x2e6a27ec63305c6) (w 0xb8c46c45df8b42 0x32c40918b728c07 0x1e243d587e708ea 0x16a43d887b90f6a))))) (q (q (q (q (w 0x17bc2b28dbb154e 0xd3464f84970932 0x2f8c53e896902fe 0x1a2c4b683f30a9a) (w 0x131c4af883712b6 0xdf2091c9630806 0x204440b8a250ec6 0xd34663437d8806)) (q (w 0xdf45a68c728c0b 0x131c09189710946 0x2594460896312be 0x364423c862309fa) (w 0x160c5d244fd88e2 0x237424b85ef0cff 0x244c1a68ae1193e 0x1a2c48b8a7d07e6))) (q (q (w 0x243448388bb1236 0x139c0588d308bdf 0x368417a832f0516 0x128c633837d04b6) (w 0x243426384030bde 0x13f4480890f120e 0x364423c82a50c46 0x1da433444fd88e2)) (q (w 0x13f400146fd9b06 0x21ac246863289fb 0x13f448e89730db2 0x11962638464891b) (w 0x265a27ec9a51146 0x1182226c44d091a 0x11344cb819f0c46 0x275431d8d6e889b)))) (q (q (q (w 0x123617489d488c3 0x113236cc2e913dd 0x18cc242444d852e 0x1f6e3f488ba8f53) (w 0x139a3f4c7530909 0x1bcc51e48858286 0x1bce1a687b3144a 0x2e0427a84f7173d)) (q (w 0x1132444c5070de6 0x180c45d444d8c5a 0x246c17388dc8c07 0x5fc44448a192aa) (w 0x22261a687b3144a 0x163632d858d0d41 0xd841e8c3d106c9 0x47c323864915ea))) (q (q (w 0xcc2323c4b9014a 0x230635789510422 0x213246ec2d11125 0x239e013802b1696) (w 0x1e2419d8c8d1301 0xf645c548fb94e2 0x254e2638c9c9277 0x139c3a68499006d)) (q (w 0x129404f8b5092ab 0x25a6168894092b3 0x18a24b6c2e90021 0x81c0d245478a8e) (w 0x25e614882c50c53 0x243a4cec84b0909 0xac22444918922 0x16143504449804e)))))) (q (q (q (q (q (w 0x131c22145858cb6 0x26ce19d833d1302 0x139a4e3c4c70f29 0x54a4ebcb45065e) (w 0x139c272812700fa 0x8ec35049e59b06 0x23d24fdc4670477 0x280e4748ac10d16)) (q (w 0x4441de81431925 0x204c27284e70842 0x296424b8a250f46 0x11d45a1878f0f12) (w 0xbd405880e50b5e 0x1cc144828d14ba 0x1f3400a8039034a 0x5620184c704b6))) (q (q (w 0xa9430c87951406 0x69620b864b08f6 0x2b0423dc68b1321 0x11e43ca81a512ea) (w 0xb344a082df0476 0x31a0d2c44d13f6 0x192c4ff82a50c32 0x14fc3e240c784b6)) (q (w 0x11e43ca83dd1342 0x27ec063823b034a 0x6961668941089a 0x273c4d18ac11a7d) (w 0x119c3298aad1392 0xcb408849fb88e2 0x1c3440984470386 0x21043cb8a590a7e)))) (q (q (q (w 0x94014884d11ce 0x69406380270056 0x8ec23389fb08f2 0x31e22682cd1282) (w 0xa220d2c25b12f1 0x8ee12d82c50c52 0x5c2063c62d018d 0x11e445484fd1582)) (q (w 0xb8445988af08ce 0x22cc23888a682e3 0x31c0b882e1088f 0x362a063c62d089a) (w 0x235c23384790d16 0x25dc316844d018e 0x5c617189e2818f 0x26644328d0d0029))) (q (q (w 0x186417187111142 0x14fc3e283dd054a 0x26c200ac46702e2 0x1f643bc801505c6) (w 0x563018b1708f2 0x265c388c4711209 0x11340638977002a 0x128c4eb40158c5a)) (q (w 0x1e8c409868b1236 0x245c221878914b2 0x2434263840306d6 0x11c448789071aca) (w 0x247448a846708f2 0x18b422680151232 0x34444f240158006 0x1a2c69c863b0946))))) (q (q (q (q (w 0x1e2452c87a31026 0x366c1b58ac10886 0x257c4b184c70806 0x119c23c847112ca) (w 0x20dc4b9896712d6 0x54480896f12c2 0xa5c22680d50c5a 0x31e0a48d1e802b)) (q (w 0x5242528ad912a5 0x4244f2444386d6 0x197c28f410989ce 0x16ac569465f8bc2) (w 0xa1a3bcc66b1a9a 0x265a459c1311296 0x5c4487491d8c5a 0x1340ac80ec82e3))) (q (q (w 0x3b61a287ac809b 0x22ca3d6c2cd121d 0xc5e150804d062e 0x1e7a459ca111219) (w 0x4c18b83210f9a 0x4e150804d04b6 0x254a026cd6313e9 0x2ef41b588170ec6)) (q (w 0x119c3ca89051466 0x4c4a0847108f2 0x1dfc48e80150c32 0x11943544013889a) (w 0x4c2428795120a 0x4e48e847108ce 0x110a18bcd65122d 0x241c4868897098e)))) (q (q (q (w 0x27c63e4321921e 0x4e0098ace813f 0x264a221c4670f29 0xa845198ac1045e) (w 0x39c064802f08f2 0x4c48e80150886 0x22c2009c44d0efe 0x100c27e81e11582)) (q (w 0x128c00840c9898e 0xdac4c98c7b0d16 0x22c4828a331582 0x11c423c8443098e) (w 0x247422680130efe 0x1aa431c80c68027 0xffc17a8905172a 0x1f3423880a301ca))) (q (q (w 0x9a4150861904ae 0x204c08440c7898e 0x18ec2518a250f46 0x34e43c7878914b2) (w 0x2b041b5840312a6 0x20dc4b5895f12c6 0x110c26380c712c2 0x5422680d50026)) (q (w 0xc48e847108f2 0x13145f8401392ee 0x31e3758996802b 0x2452072c13b058d) (w 0x103c53440e78fb2 0x2ef4487410984b6 0x167418a413b91fe 0xa8626389dc845f)))))))) (q (q (q (q (q (q (q (w 0x23d21ffc4950829 0x105647688e91582 0x186415280130c6d 0x2b044514013923a) (w 0x23ca152c8af1162 0xc5c48a4415882a 0x4c46f38326862f 0xbc018806d00de)) (q (w 0x244c17088ac889b 0x12560528b2688cb 0x111227ec02d01e5 0x22c54a46399bb6) (w 0x22b6316896e8fb3 0x23fe17e82f9123d 0x247e51a8a711aa1 0x23a246bc6eb11ad))) (q (q (w 0x25024a5c8f1069a 0x2fc517496f859e 0x1c24bcc27904f6 0xc52038c7870bc2) (w 0x1cac40887c308ae 0x36823c3c5491112 0x275e26384a306fa 0xdac2478c3712a5)) (q (w 0x27ee5d0896a93cb 0x54c5fc85ab12a9 0x1bdc3d18d8d0a46 0x254c3c987890dea) (w 0x131c0c9836b0a7e 0x27ec291c30d061e 0x280e31a80c693ff 0x27a2504c25914d1)))) (q (q (q (w 0x30646424a119742 0x1d641b74a2d8c76 0x28f63458a7c8eb3 0x2b04527c68b1269) (w 0x29764938a3d1266 0x44c1bf8b5d0845 0xf2465a8c9f0e0e 0x125c2a6821f07e6)) (q (w 0x23cc3458bd913fa 0x311c42c898d1382 0xbf416f8403098e 0x87c29e83c894bf) (w 0x1a2c24789ad0e5a 0x21044ba89a11356 0x297e17e8a3d14be 0x327c39087b5083d))) (q (q (w 0x87c1f983c91022 0x364c4fe8889069a 0x107e20184c713e6 0x1a2c20f87870ef9) (w 0x107e17e84c7188e 0xce44c883f31679 0x87c65647878676 0x1e32444c3dd1386)) (q (w 0x107a3c6c02714f2 0x1a2c6ca88890f0e 0x91c3c68403098e 0x24c3ac441f85fa) (w 0x261c4a98b150316 0x1c8452c8a4d0abe 0x87c1e487270e0e 0x1a2c0bf89ad1b2a))))) (q (q (q (q (w 0x107c4ba89a11352 0xbf41238a5f0f1a 0x18542f7441f8806 0x17be4838c47122a) (w 0x107c390c64b0c65 0x1e5426384030bde 0x25e220fc65305fa 0x71417d80470082)) (q (w 0x5fc383872d14b2 0x36544e6821f0792 0x273c3458a7d13a2 0x268c12384c7188e) (w 0x21244be89b51392 0x36dc17e841f121a 0x12046c8847908ce 0x27945d08a008083))) (q (q (w 0x11e17e82e31362 0x11c48389d71235 0x11e0b888b305fa 0x11a0b8cd8718c9) (w 0x119c24080411b6e 0x2592020cd9108f2 0x148c4f240478246 0x2584083804712d6)) (q (w 0x25944b1883712b6 0x36dc480404792be 0x24846c880d5008e 0x4c501804108ce) (w 0x275a023c91d08f2 0x257c023897113fe 0x20dc490896312ca 0x354020896112b6)))) (q (q (q (w 0x119c50181070026 0x231448e8d9108f2 0xeec1a240418006 0x15f41b284b1087a) (w 0x47c2c283d50d42 0x11c407586470cb6 0x11e25c80a508de 0x10f2075c64b0b19)) (q (w 0x15fc2fa864906c2 0x1bac47b41238b0a 0xd9639082df0b1a 0xd946dc86311231) (w 0x11c405284b90246 0x294023826d0082 0x1edc47e40478082 0x11c4023869c8247))) (q (q (w 0x1202020cacf0082 0xa413b40478026 0x29043be4365804e 0x9640748b2c8793) (w 0xf56174893881d3 0x22ba20fc1431b91 0xbf42638c471742 0x119c44c88a91146)) (q (w 0x309a258cd9108f2 0xdac291c21f0692 0x254c18a83310842 0x1e245388a27144a) (w 0x1ebc3d2863f0c82 0x100c2738cdf0f46 0x24b449384a5098e 0x15f60a489231256)))))) (q (q (q (q (q (w 0x1e522bfc68b1b4d 0x964133808b1bae 0x2504170857f055e 0x15fe0a482d10662) (w 0x2694561868b13bd 0x1d243d58a75098e 0x15fe0a484a50afe 0x524198821f1a79)) (q (w 0x311c5d089ce8b0b 0x15fc4e489a3098e 0x1f64498457f8afa 0xabc12c8a5d04ce) (w 0x7843d288fd144a 0x249c263840314ea 0xbf447f892b125a 0x11e423384b10afe))) (q (q (w 0xbf44eb41e19b22 0x111c45a88a91146 0x148c21044479132 0x289c51283150662) (w 0x1e9431f864114e2 0x311c66f87a30f5e 0x26c4263840314ea 0x1294174899913c6)) (q (w 0x11844e444b18292 0xf5417e857d0962 0x119c23c81e1088e 0x10400980c70c4e) (w 0xb4407488be83c3 0x361a230c2e11176 0x190c64089410116 0x78423088928963)))) (q (q (q (w 0xabc6c341e18082 0x27c1b589fa88c3 0x99204fc95f12c6 0x24f4291c259055e) (w 0x2ac449e457d860e 0x131c252837d1622 0x27c480857d055e 0x36444b2895f098e)) (q (w 0x2274456846708f2 0x4c0f0892112c6 0x18b44f6409f8082 0x3a44a641e1813e) (w 0x11f2074cd43176e 0x3a4508437d84b2 0x36441708911119e 0x22ac0f086d9125e))) (q (q (w 0x104009809f12ce 0x27e31689ae8083 0x3a610f8a831961 0x11bc04f822d132d) (w 0x11c446b804108e2 0x17cc2b740418082 0x78603d84ec813f 0x2c3c09a85f901c9)) (q (w 0x179444d40e596c2 0x188413b827b0312 0x28d41b98b610162 0x131c53a413594e2) (w 0x2e5c38d8226845b 0x9e2113c07f00ca 0xabc136447d989a 0x18da2bec0a30adf))))) (q (q (q (q (w 0x163647e857f855e 0xc522f7c78d1099 0xf744dc895314b6 0xd2464943d987b2) (w 0x29c43af866d0706 0x2e6c68287a30f4e 0x16843fd86b507e6 0x50c0a88c350b4a)) (q (w 0x153407483f3195a 0x1bdc277414385fa 0xc5440c88150e66 0x2c021c1c2fd0b4a) (w 0x240c48489150286 0x245a0a1c441043e 0x1cb44a244ef8d16 0xbf424785a50a7a))) (q (q (w 0x4c3124647843e 0x27d2312c647123a 0x1a2c4d646478d16 0x24743128d208c93) (w 0x197c5c64625808e 0x1cbc37b81930a7a 0x99a32fc72d1026 0x1212133c0a3055e)) (q (w 0x2474312869d8afa 0x1a861a185248c4b 0x19b236cc57f1235 0x1c6e3218d8914c2) (w 0x18943a9869d1239 0x280430a86d88c4b 0x197c5378a128e43 0x1c9e2d2853d171a)))) (q (q (q (w 0x228236cc6170db1 0x15fc48647599482 0x1c9c2f288208f0f 0x1894354465f8cbe) (w 0x16945e583308c4b 0x185c1be4727843e 0x8b4168892d1282 0x169418a88170f56)) (q (w 0x24ca3c6ca4f1062 0x1e36157878d1662 0x1e343dbcab111fd 0xf5417088fd055e) (w 0x1de21eac0130082 0x1ef453886d30bc2 0x1d041f983f907da 0x131c26583311b9a))) (q (q (w 0x25a2369c5a5043e 0xb842c6478d86fa 0xf54263892d0c2e 0x247402080131256) (w 0xe0c4c943d58c4a 0x148c0a1890e8b1b 0x9e432181891282 0xd94175866d045a)) (q (w 0x1d2451a8a710f56 0x52410f83310e82 0x2cc20a1c2e105fa 0x50c48b89fd055e) (w 0x50e170868b0b1a 0x273c30a82e10f0d 0x50c2c28741123e 0xbc3c6414385fa))))))) (q (q (q (q (q (q (w 0xcc3c6458d8c2e 0x277c30b858d08a2 0x130417e865f122e 0x2b0c483458d898e) (w 0x1d043a481350f56 0x243c2778da70662 0x1fdc2bf82fd122a 0x1294170868b0b1a)) (q (w 0x50c26384c10292 0x274446d852689df 0x6245b0868b1346 0x123c3f580b1139e) (w 0x1d0451a861718aa 0xbf42c287470e2a 0x13bc4e486170f0e 0x50e0a184c1098e))) (q (q (w 0x247c3d1822d107d 0x278a247c2fd05d2 0xabc24784c70db2 0xb84174891b0e42) (w 0x18941ea8143091a 0x50e462891d0082 0x310a1eacab90661 0x32142a18c35051e)) (q (w 0x12360c487ea851f 0xc5433686411909 0x3214649866a891f 0x337c2f184b089df) (w 0x1f2a258c4a50292 0x63c49d457f94f2 0x50e0a18ace8b0b 0x28ba2c6c6150de1)))) (q (q (q (w 0xe8c229462584a6 0x9ec6348b448747 0x1ad236cca3514e2 0x16c43b487e107de) (w 0xba435445b19706 0x1c86053856e8de3 0xeea3b4c3450929 0x125420887690b06)) (q (w 0x192c25c865b079e 0xccc425841191d6 0x160e0a180410c66 0x118624280a708c1) (w 0x12542fc82670909 0xb443908896892b 0x160c2308941092a 0x10606381430082))) (q (q (w 0x1d4a230c8670689 0x31c34e84958082 0xabc6c389408b07 0x246c45a82d1014e) (w 0x29c15781708ed3 0x160c3b482e9112e 0x1040638143092a 0x16745724041959e)) (q (w 0x131c68241438312 0x14fc1b58c22892b 0x115409c8cd88b07 0x10ec1af837714a2) (w 0x160a3b4c61719e2 0x205c40a87630dee 0x195c3738cfc8b07 0xa373c56b0a8a))))) (q (q (q (q (w 0x197c1c140418082 0x564034438385fa 0xf741ed831480d3 0x24e0498c2a8cbf) (w 0x315a3c3c0a31485 0x1fc276478d8142 0x10a23ecc1510662 0x2841aa878d1496)) (q (w 0x13b40fa82268143 0x132c44247e18662 0x3ae0758940906f 0x6623c3c7870d51) (w 0x14b4479483f82ce 0x254c18a836b0b3a 0x2216263878914e2 0x22263458a3d0829))) (q (q (w 0x1a2c281854311e9 0x126432d8c210aca 0x1e3421084970942 0x239438e87810f62) (w 0x28d424688848f1b 0x2224478894b0f1a 0x100c12385ef11d2 0x15fc05f84c707b2)) (q (w 0x14b43bf40bf85fa 0x6242ce851b091b 0x29c43f58953062a 0x131c6c88a350f12) (w 0x164c28b451b85fa 0x12640a8828e8a2f 0xfcc5f184951962 0xcdc51989930efa)))) (q (q (q (w 0x1a2c28d87a30a2e 0x17bc6c88479017e 0xf64201864b048e 0x15fc0608467098e) (w 0x18cc22182df05fa 0x185c45b40bf890a 0x31c147c0410183 0x2adc16f888887b3)) (q (w 0x167424644439aba 0x29c44a9831506d6 0x264a246c4c70f12 0x3c6078813d1962) (w 0x3c40458a950ef9 0x12343c087a301e3 0x28cc26382b70d16 0x1fac05881890f2a))) (q (q (w 0x110c6ae82fd18aa 0x2c40788a32891b 0x1eac3ca84c70afe 0x12343958731144a) (w 0xadc221868b05fa 0xf2c03483de81e3 0x3c40288b1d0736 0x2cc41bc80470026)) (q (w 0x10406382b70d16 0x21c1e583de80d3 0x14458e80f50736 0x22bc2bf80c90162) (w 0xde417e82b71152 0x2cc402383d900d2 0x10406382b70d16 0x11d40ac8c9880d3)))))) (q (q (q (q (q (w 0xe6c3b183cb07be 0x1ab40288b1d102e 0xde44878317098e 0x245444b89170182) (w 0x2fc3458b3100d2 0xbf402080c7056e 0x18144894069808e 0x100c1168a3d0f4a)) (q (w 0xc844878907122a 0x41c23384791b22 0x2a4c1164087894a 0x245453b890f0d5a) (w 0x21c3458b31122e 0x10415b806905c2 0x1a602382fd018e 0x992043c0a3166d))) (q (q (w 0x131c3ca8467013e 0x21c35484b10982 0x10415b80690686 0x1a602382fd018e) (w 0x21e4518c331151 0x212034c069159d 0x1ae1ef806b09b2 0x23f2034c0691209)) (q (w 0xaac242408585c6 0x2fe05186a8813f 0x27e04f8dd10909 0x23f2060c6730845) (w 0x32649c82e30afa 0x275c6328c5f120d 0xbf400882e30f2a 0x119c31384470192)))) (q (q (q (w 0x1082064c96d08f2 0x3c63da81131916 0x41e17180690021 0xa3a0accc5f0909) (w 0x10403480c70192 0x14407b422d8026 0x317c51289071636 0x337c6328811027a)) (q (w 0x131c20189d71b42 0xbf415b822d0f2a 0x18ec00980c9008e 0x31c08380110946) (w 0x26c2023c04100d2 0x2012034c9e31866 0x11c56740c781e2 0x3ac47b4047920a))) (q (q (w 0xb7c166862d06ae 0x11c329841705c2 0xe6c1ad806a8193 0xadc2388051163a) (w 0x24b4560892680a3 0x1242035c933126a 0x10544a08411054a 0x97417082df059a)) (q (w 0xa943ca40eb88e2 0x29dc02880ea81ef 0xadc644868b07c2 0x10400980c908e2) (w 0x29142424013808e 0x1d4c02380410026 0x11c0208a45090a 0x329a009c003159e))))) (q (q (q (q (w 0x1062d287bd14e2 0x206a009c01312ed 0x11e0138849071e 0xce44be897f10f1) (w 0x13143364051867a 0x4c57d40c98c82 0x1745ea8cf681d7 0x1a9c36286d70096)) (q (w 0x9346f2897f06aa 0x2f1a083c5eb0496 0xe041bf84eb12a6 0x1a8c36b874f06b2) (w 0x9344bf80190d4e 0x29aa116c5eb0496 0x16b4367424b82ce 0x18fc336866b0996))) (q (q (w 0x324257879b0d62 0x41e083822c8193 0xf52116c7e10cd5 0x1b8453887450f4e) (w 0x2d04198424d8dba 0x19ac40c8a270e66 0xa3e31f82fd0b5a 0x9e433585ab0331)) (q (w 0x66631f8a3514e2 0x361441b85e30459 0x8b604e894f029e 0x742190ca191af5) (w 0x1284277433d8546 0x12ec2cb865a86ab 0xd6635985de86af 0x32121bfc41f1735)))) (q (q (q (w 0x1284335838f8996 0x98c56a85e505d6 0x19bc211439b929e 0x41c07143cb906e) (w 0x1b043b187ab1546 0xe6c2508819102e 0x2864512832104c6 0x2ae2083c14f013a)) (q (w 0x326c19884ef0996 0x85426e85cc87ab 0x169464a831507b3 0x13bc1ec848e87bf) (w 0x2cc1ac43d9990a 0x37642b283d90b96 0xf2c0dc84970942 0x1c543d58aa301c6))) (q (q (w 0x1d143a387490dc2 0x87c0be817318fe 0x2744a7865f029e 0x6e60cf81c882e7) (w 0x26ac05d8c3313b9 0x27cc126834d1546 0xf141ec83df0996 0x17ec2008d8512fe)) (q (w 0x291c2b285930372 0xa8c22680390466 0x192c1cd8173118a 0x96c30c826f1096) (w 0x197c0a782cd1282 0x21520e4c09d129e 0x145c1f98385069a 0x208c1518c331082))))))))) (q (q (q (q (q (q (q (q (w 0x1d144738331043e 0x1b8c37087890dea 0xac01280470dba 0x286451281c8808f) (w 0x12841f684ec8393 0x541acc3d50467 0x7241c2c7430f4a 0x35d20e4c65f029e)) (q (w 0xcc45518ab90996 0x1b043d389531936 0x1e2c0898789144e 0xcec0058bdf0f02) (w 0x9bc0a7809d0392 0x2c8446241c98cbe 0x1f343a282a30dc2 0x1cc11180390662))) (q (q (w 0xe612d8619029e 0x87c01a833d1189 0x1b0419880e3041e 0xe40e48819144e) (w 0x212c04e8013008e 0x53c16689410c96 0x302201cc91d01d6 0x5f40b98c7f146e)) (q (w 0x1b0a023c65f043e 0x38c2d084cb1876 0x7c360866b0cda 0x108c21487af0bc6) (w 0x326c32f809d045a 0x53c64d8355029e 0x72604e894f0cbe 0xa3c0258b9b1585)))) (q (q (q (w 0x1a9c3598a6b0d8a 0x9e40718167002e 0x1d2451a86e10f56 0x2e40e487410e8a) (w 0x11c2408a8d016a 0x2864512839b04be 0x197c16f814f013a 0x8b632f814f070a)) (q (w 0x6240d58a290d6d 0x326c1988af101c6 0x289c52986c104f2 0x2e43c0878b146a) (w 0x248c5ef8247151a 0x274003800b001a 0x2a344174007829e 0x1c116400b804e))) (q (q (w 0x1e04e814f0016 0x5dc27f80930d55 0x1dbc3eb855304c6 0x17442d285a10ed6) (w 0x12846ec85650b9a 0x13b40228001092e 0x253c55180e31642 0x1b8438a87ab00a2)) (q (w 0x1d1c3a48a19144a 0xfe419887430e8a 0x4c32f80070446 0x247416689410c4e) (w 0x2740a780390016 0x2bc4083400781d6 0x92c13c4093813a 0x97c00b8481020f))))) (q (q (q (q (w 0x2f9410f80790126 0xcc455180e300a2 0x1ccc51287ab1936 0x205c5138a530d82) (w 0x2c00388191022 0x53c04e80130072 0xd4c214400781d6 0x24740038d208017)) (q (w 0x14ec10a8dcc800f 0x132c1e28a8907e6 0xc542f1863f010e 0x22bc2d28b8d0d5a) (w 0x5cc44982a31a02 0x53c16689410736 0x22c444f88a5103e 0x274512894f1432))) (q (q (w 0xa8c043403984de 0x13ac0228893098e 0x1b843d580e31642 0xfe419887450e92) (w 0x53c04e80390446 0x2c0c340399162 0xa3c37c876b1736 0x1aac3598a6b0d46)) (q (w 0x9e40718167002e 0x1d043a28a350dc2 0x91c4a780470392 0x53c54680b9016a) (w 0x1bec0cc400b813a 0x128435586a70ed6 0x2c8427681670002 0x1b843d5827901c6)))) (q (q (q (w 0x1d043a28749146a 0x17c11183f90662 0x2a3405a8af10016 0x253c01c8899048e) (w 0x207c04e8a19144a 0x1a2c458889f114a 0x60a782cd1282 0xcc400a822306b1)) (q (w 0x207c00087430f4a 0x1a2c458889f114a 0x83c19e4001829e 0x87c44980e3006a) (w 0x41c44c400b8662 0x24c12f80170016 0x2a8c071821f0446 0x1b043998c9b0662))) (q (q (w 0x20644088a2714a6 0x227c34588b10002 0xb7c003881f114a 0x3ac0a7809d05c2) (w 0x40428a4001923a 0x186412d8b65058e 0x1204003c64b06ae 0xbd417e800b85e2)) (q (w 0x247416689410002 0xc16f82e10d52 0x15b41014001920a 0x178432085070a0a) (w 0x1d3406484e68073 0x1d243d5874114e2 0x14629e86d2808f 0x1c9a043c0bd0afd)))))) (q (q (q (q (q (w 0xf4071405180a2 0x3262d6876a8127 0x1fc2000c0010ea5 0x382080c7d7081a) (w 0x4567410799ee 0x19ac1c7866c8003 0x5ce0fc851e82cf 0x16d2010c03d0041)) (q (w 0x61e35a8ad30ef6 0x1e940a681e10e3d 0x66604e84a30642 0x12120e4cbfb166d) (w 0x18fc60e42038002 0x1dd43b980370d7e 0xf04078422d87fa 0x25543ba40f1877a))) (q (q (w 0x13ac33683fd0c7e 0x1524379424b97ca 0xbcc39d877084bf 0xa3e321863f0c82) (w 0xcf641b87e10cd6 0xa3e1478bf3142d 0xd561c081670459 0xb1432d81d30215)) (q (w 0x3022085c64b04b2 0x36413b43579892 0x4aa1acc18f037a 0xd521c0ca4f06ae) (w 0x10a45868bdd0672 0xd565f7865f01c6 0x197c36584ef0701 0x9645108354870b)))) (q (q (q (w 0x14221c7c4ed002a 0x19ac2f68557083a 0x1dac2a8863f09ea 0x9c466786ab0f92) (w 0x7140de81930316 0xe6e048809b0cbe 0xe3c03d8a2101c5 0x1b843d5883709da)) (q (w 0x1d143a48a71144a 0x53c19887410e86 0x87c527438f84b2 0x17942f843cb917a) (w 0x20dc05c8cdf0f46 0x34621eac14f0996 0xf7e01380250052 0x29c451286e106a9))) (q (q (w 0x543a087430e8a 0xd5c02543e189da 0x1abc36583490d8e 0x19ac26281f5070a) (w 0x191a1c2c01919be 0x1dec1fe8ae3108e 0x28d41ab43ed8d6a 0xf0c3c0878b0042)) (q (w 0xfb41d08bdd077a 0x1b3c365873905e6 0xf2c3298211043e 0x38c6f184288043) (w 0x206440886c1144a 0x235410a8ac3044e 0x13b401088c30d16 0x860a78be5002a))))) (q (q (q (q (w 0x10a458683390709 0x1b04512865f01c6 0x1ebc3d28a3514e2 0x53c1e580210f46) (w 0x96415f8ba90186 0x2c32010c38f1ad6 0x20dc66f87a5144a 0x87c42e42278996)) (q (w 0xbce62f868b1046 0x203a1c2cc4101c5 0xbcc010807f00f2 0x53c1c78d6b044e) (w 0x8cc60a81668043 0x1e63218cdf098a 0xe0400683a903b1 0x93c6c481fb0d96))) (q (q (w 0x9a4006c643149e 0x24403c8b3703b3 0xf8404580970136 0x1b843d5866b17de) (w 0x28d439a8a71144a 0x1d043a187450e92 0x337c26584c507b6 0x75436840798c86)) (q (w 0xcf43b884fb1022 0x171c35a86b71186 0x85410f82330b8a 0x337c26584c507b6) (w 0x25e27683310c86 0x2fa434581eb11e9 0xfa41b685210a6e 0xb043bc84f903a6)))) (q (q (q (w 0x1cdc37b881303ee 0x1aac395872f0e5a 0xf6c3218381145e 0x1d5c12784c70996) (w 0x1b3c36586ed01fa 0x13141ed82111182 0xf2c10782d10996 0x4ac23d814f0662)) (q (w 0x1df429b850a8257 0x7dc3bc83bd0782 0x1cb439b87b31026 0xf6c321898f0e56) (w 0x4aa0eac24f0996 0x190c66f8653012e 0x26c4a0807905a2 0x13b404582690122))) (q (q (w 0x5ac16042f3829e 0x1adc07e824f1b12 0x1b3c10f86ed117a 0x29c433581f503b2) (w 0xbcc3d18a350e6a 0x26c0488269166e 0x132c26283db0116 0xb44198864319be)) (q (w 0x5ae4a0814f00f2 0x25c07180190851 0x204405a86c1144a 0x230c19e8bc91032) (w 0xf6c10f8233117a 0xcc43218cdf098a 0x2f8204bc2d1029e 0x1b7451a873514e2))))))) (q (q (q (q (q (q (w 0x31720ecc03d01c6 0xea44c483fd0af2 0x190c66f81d50742 0x3f428781d9029e) (w 0x12041278bc9016a 0x1dec3ea86ed1ad2 0x194c10886b50d9e 0x337c26584c507b6)) (q (w 0x1e416883310c86 0x29846c441d5829e 0x285c0fa81f10cd6 0x25c0ea88bd03b3) (w 0x132c1ed86531752 0x1e4198864319be 0x13b4010816b1282 0x118c2284097829e))) (q (q (w 0x7561a18a330f2a 0x2c40ea83f303b1 0x6a45d484811792 0xf6c26084ed012e) (w 0x190c66f84c70996 0x25040a780790662 0x12a04bc02102d6 0x6410f8c850692)) (q (w 0x263c24041d98672 0x1b1c5d481d9142e 0x7d400c83390d5e 0x289433580e30852) (w 0x1e9451a8a710d82 0x5ac04b87a30f5e 0x337c26584c507b6 0x53c03c83310c86)))) (q (q (q (w 0x1e633a80211282 0x88c1fc8adb0661 0x120423d839a812f 0x3842768d5707de) (w 0x1ecc37087070f56 0x1d143a48a2714e2 0x87419887410e86 0x9a459b88c50086)) (q (w 0x25c02d86270116 0x784071416b829e 0x1d143a486e10f56 0x13a41c287d883b3) (w 0x131403c816b03b2 0x844a0864319be 0x5b45354021829e 0x1ccc36a80f904f2))) (q (q (w 0x93c0b388191022 0x232441188bd1186 0x1e63218215043e 0x2fa44c78c211acd) (w 0x93c321865b08f6 0x5ac34589c282d7 0x120446283df0bee 0x125c0a78d7f00f2)) (q (w 0x24404d84990942 0x22c59b82690836 0x19ac0b3800c80f3 0x35fc321830b179e) (w 0x29c4370865f17de 0x1d043a28a350e6a 0x9a459b80790662 0x53c045809b0122))))) (q (q (q (q (w 0x8424c84a1094a 0x40758203123a 0x5ae06188c4801b 0x7664a08259043e) (w 0x14405d87f71729 0x53c491883107b2 0x392028c65f04b2 0x26044ba81e188c6)) (q (w 0x2e41c183d9131a 0x53c5ac80511772 0x2c432f84990942 0x1b845f780dd02d6) (w 0xcc43a0874514e2 0x9640a78ba903b2 0x2504325865b0aca 0x1463458993092e))) (q (q (w 0x1ccc0718b1f1b11 0xcdc0b388190d82 0x2314156848107be 0xcc4107821f1752) (w 0x30420fac643029e 0xc2c33583090b42 0x29c451286e10cbe 0x7d43a087430e8a)) (q (w 0x4c60741f58c86 0xa3a10ac2bf0ca6 0x7c450b428f8cbe 0x1ccc3d58d8917ca) (w 0xcc41478819102e 0x7da147c14f07be 0x7ec3bc86cf0076 0x362432f866b0cda)))) (q (q (q (w 0x1d0451a873514e2 0xf7c05c80b5051e 0xcdc240824f1792 0x7d410a81a91752) (w 0x194c00680510c86 0x12842528497029e 0x80c48e80210932 0x4d2006c00101d6)) (q (w 0x2c40ea403b88c6 0x14607180dd008a 0x13ac26084c71ad6 0x1d143a486e10f56) (w 0x53c11183f90662 0x7564a0868b1326 0x1bbc12a80fd02dd 0x2f3c5cd876b0d56))) (q (q (w 0x26c048841b04d2 0x126425084a50116 0x130402880fd8e6a 0x2c44335866d0b42) (w 0x1d043a28a710dc2 0x16c0a782230662 0x146321805d00c2 0x87402dc6e11ac1)) (q (w 0x348202ec14f1642 0x8400681d500a2 0x247407582030002 0x865d48480801b) (w 0x80c006805185fa 0xec4c6400d923a 0xe0c277898112ea 0x29c432f8a3506b2)))))) (q (q (q (q (q (w 0x9e40cb88d28077 0x13bc23185e5026a 0x230c46688c702ce 0x2b0c26084c70076) (w 0x28d404b883709ce 0x1d04538865f0e0e 0x543a286e117de 0xcc43a487ab0466)) (q (w 0x1794696403b829e 0x18632f8c0906ae 0x196c2b28bdf07b1 0xf7c32583e1092e) (w 0x29c432f8743144a 0x1eac11980150e82 0x1b8406e80b90e92 0x5be0a781678e8a))) (q (q (w 0x3942f2877913f9 0x53c11383e0832f 0x1dfa0eac7490f56 0x22c0b3419f833e) (w 0x7844694167829e 0x73a0f0c8cd118e 0x82410281e1055a 0x74c16581330652)) (q (w 0x15942e681e50b4a 0x1d424b810b0cb6 0x25c1fc805d008a 0x37401a80b102ce) (w 0x1d1438986e101c6 0x53c10d83310e86 0x2ee413782590c96 0x1d6596808b0042)))) (q (q (q (w 0x30241258463032d 0x1a2c4c889df135a 0x3744cf803d0162 0x1eac250865f01c6) (w 0x75451a8a710dc2 0xcc43a087450e92 0xf7c5dc864b042e 0x30c462805d029e)) (q (w 0x2cb4045802100ea 0x34028896f04b2 0x3648e80eb0406 0xa010c3f31539) (w 0xac4268400d801a 0x9dc54781bc807b 0x24406d80d7145e 0x257419840758136))) (q (q (w 0x42e17e8d4481af 0x21d412c8bfb04d5 0xba4169813390da 0x3c45a34167911e) (w 0x31c32b40f18aea 0x2a241fe8569069a 0x18ec00a84ed01e2 0x31e35a877b0946)) (q (w 0x15d42b484871511 0x28ec531865701f6 0x31c3d187a5144a 0x128c31d86cb158e) (w 0x1dac6f880e081f7 0x31c2ba856900f6 0x1ee251801509da 0x12140b3c01302cd))))) (q (q (q (q (w 0xd520cbc00d0002 0x1d04538814f00ba 0x1d143708743144a 0x36041f7839a837b) (w 0xd6403080431aae 0x1b8438381bd0136 0x289c51a8a710f66 0xcc43a087430e8a)) (q (w 0xf540a784ed002a 0x19ac35580c8839f 0x1842f2825304a2 0x3265388a351812) (w 0x182049c09b0125 0x24a0e9c21d0422 0x1d043a280c90dc2 0xc14530830a8193))) (q (q (w 0x31fc04981d283c3 0x28d45388a270d82 0x7960a787a30f5e 0x16e40faca5b05d5) (w 0x1ea0fbc4c70482 0x24432b822d00be 0x29c451d825f0dc2 0x1d043a18745037a)) (q (w 0x131c26584c507b6 0x53c27680f119be 0x3ea02fc4a30c76 0x31fc3ec807b8422) (w 0xf6c16982e900be 0x18ec2518cdf0996 0x87403d405f829e 0x17c3d78a2718fe)))) (q (q (q (w 0x1a7c2de8a411262 0xb4c66f84cb07b6 0x237c491882f0c76 0x53c25182e905ce) (w 0x17e14c88bd0532 0x16f41fe837b0fe9 0x74a03dc6bf0ee6 0x1ffc04d8a3514e2)) (q (w 0xf041de86571516 0x23c2078c4a30c76 0xf7c20b83c900f6 0x87410880f1018e) (w 0x132c1ed82e7039e 0xf7c313863b19be 0x424282ad00be 0xcac20b800d123a))) (q (q (w 0x128c0a784ed0cba 0x83c2eb407b8b7a 0x19ac63f86570b3a 0x44c5388a27100a) (w 0x1ec60a87810f16 0x53c27683e70c76 0xec0de407b8946 0x132c0b48c7f039e)) (q (w 0x189c31d8cdf098a 0x128c0a784ed07be 0x87c6da878a8077 0x1ec01d8991182a) (w 0x1214156805f0946 0x105c006891d0002 0x305201dc65d0656 0xec3d281e5144a)))))))) (q (q (q (q (q (q (w 0xab402f83df0946 0x3448e8001090a 0x53c32e832b082e 0x247424282ad118a) (w 0x197419584170002 0xb4c4a0825904ca 0xcac20b8001090a 0xcac20b81970cba)) (q (w 0x144242403b8cba 0x247401d800100bf 0x4432e832b082e 0x19741958417001a) (w 0x6dc0ea8c7e801b 0x19740b3403b80ba 0xeb203dc6530656 0x13b42ab8501077a))) (q (q (w 0x87c3358c150852 0x29c45128d7d0f4e 0x1b7436f86e118fe 0xec02e80e303aa) (w 0x964135808b118a 0xb4c1ed84c51282 0xa646bb82e719be 0x53c251863b055a)) (q (w 0x1ec6a4800d123a 0xcac20b8001090a 0x1eac5f2407b8cba 0x3c6028891c818f) (w 0x3ae195865d01d5 0x118c5198b591a41 0x441a1879508aa 0x12045e48bb90162)))) (q (q (q (w 0x9b42f985f90116 0x2504078807b04ca 0x3ee55880eb1752 0x21bc0e482d110d9) (w 0x5a65498cb082cf 0x30cc2608a330cda 0xd0c3ca8d2108b2 0x22c0fb8bc90162)) (q (w 0x9b42f985f90902 0x53c00882651752 0x250432180fb02ce 0xcac32e80131562) (w 0x10a207dc0f100f6 0x29c451281d3003e 0x31fc36e86df146a 0x53c01d81d501c6))) (q (q (w 0x1ec008401f80ba 0x38c3948d8882cf 0x32463f81b70356 0x5402e801f0942) (w 0x1202064c14f03ca 0x1b7a0cbc0fb0532 0x7c071833916f2 0x7e0a783df0076)) (q (w 0xafc63f81d91a41 0xec0b78d208077 0x9ac045805d032e 0x59c07580f104b2) (w 0x7c24b80048077 0x4c20b808b0902 0x1ec006832b0cba 0x3ec01d829901e2))))) (q (q (q (q (w 0x4ac276400581d6 0x1b94064809300f2 0x79439883db016a 0x11ec6c4871b1a32) (w 0x6dc0d5821d043e 0x12041ef8c7f059e 0x59c01d8941001a 0x3ec07882ad0532)) (q (w 0x157200fc0eb029e 0x3e00785b10dda 0x26341c386bd1465 0x1e619d83391302) (w 0x13b420d855b01f9 0x16740718079001e 0x2d40c581af035a 0x2f443358093002a))) (q (q (w 0x3e41818d891042 0x29c4370875f0f56 0x1d143a48a350e6a 0x7dc0f0801f0e82) (w 0x9ac122848107be 0x250432182d1000a 0xa64078800d0076 0x2314075814f01f6)) (q (w 0x1648e80fb055a 0x3604880b301ad 0x197419584170405 0x2b9a002c003000a) (w 0x36f4598400f8c46 0xb8c242401594fa 0xee0088ba9003f 0x39c19583830245)))) (q (q (q (w 0xec6a48da90656 0xe0c49c4079918a 0x1e446c8a071402 0xe0c240403b8076) (w 0x2faa03cc2990efe 0x2bba03dcbd114ca 0x90a048c0430092 0x2ce0f781ed03ba)) (q (w 0x264c01d8079003d 0x1d4c48d4079918a 0xe0c49c82990193 0xec50388d91402) (w 0x1240e1403b80f2 0xba4099887080f3 0x225a06bc2e305a6 0xba44a0869d0a46))) (q (q (w 0x35e06b82e305a6 0x9406d8bdd0121 0x1a9c203842681b7 0x1b2c2568353199e) (w 0x2fdc2e880430122 0x1ed438a8c070386 0x2014403870d0226 0x1212073c5451016)) (q (w 0x3c600a80eb8532 0x1fea07dcaab18d9 0xcc41c38a1b027e 0x29c4513875f168a) (w 0x3f63ff880b100a 0x2a24355813f0019 0x3f432b849f0ed6 0x2e240ba83eb07ee)))))) (q (q (w 0x1684024834d01f6 0x87c2a2874b0b52 0x238c073400d8c76 0x2fdc09f814b00ca) (w 0x201451387b50662 0x39e2a2821f1016 0x1d1457287071611 0x3f60a580430662)) (w 0x4fc2e88c630661 0x87c07e8a8907f6 0x240c35287731056 0x1fb)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76775054641742657115570229),(1,1835104),(2,1008876143438897217),(3,76473745424960748476801181),(4,974901),(5,76473745424960746730995756),(6,52251047520106140312886592676915100782398727087838710266943553540),(7,8523251547150365376681),(8,2064508),(9,1144037463540572278),(10,76775977105068579482247352),(15,12080619585),(16,34155881083312061513179161),(27,14499618272979467206722),(28,32519827695370398645336601050457457119171851878404),(29,623997044287575744877664583745),(30,1947346557762028715567063146561542),(31,10330505473189352775685),(32,1022576860198437436877838008382),(35,240212319150661702159406772497266782716208152337055750),(37,9740205152083120300036),(38,594280740504334594718378745956),(39,7416419876731041923217),(40,1121495821540925503),(41,7969898772232433631384),(42,60453080175277038141374608),(45,1265547233580154912),(46,29318849481630058291560465),(47,1121466130566209588),(48,285874654246208552100099184605023467126382968501747716),(50,14942214005766452543494),(52,9298280510620221227080),(53,594280739987717656666369171510),(56,12581233460404688822340),(58,7765097267228011947006065856595022776752176013328),(60,89464347903039054343880729),(61,38387896309805346844172336),(64,129660245848911147956273160),(65,900821091886612632),(66,819754096617070646),(67,314472436869225418940817514521),(68,37783433354953238615048212),(72,15952379017738503676527144149654249478),(73,10330559509787811454981),(75,34155733486830477845463057),(79,92919000629276),(80,3726656680787848871941),(87,111225861386506744800010320),(89,594282552564731787626704666764),(91,1764762774112797123438590556241924),(95,99516071190556),(96,12544614731965908295762),(97,136901345820841),(98,76775054659769705780699190),(99,235851754364960),(100,138550545711169),(101,8486344542155944820903),(102,628941247846624910751009652919),(103,100066162573463),(104,117658348617879),(105,3800421132487614603289),(107,136897586798616),(109,462799971472631115473171297037757012189193),(114,5152351079170898174805638609592470),(115,156740586879349071180143520313334117798571204911264606776201519110),(116,279803768797938281253171437600),(117,136901614297140),(118,120960574455942),(119,12544348970109400285204),(120,628948804444721803118570299444),(123,594280739987717642372718010396),(124,1396185707433091094),(125,2292179710789637620605844568965145),(126,6874941514853677168386323286803880350787823484029971271027147541225742361),(128,37729437877603243063081003623757857707406319992836),(129,119857371897885),(131,871594416043372443829702672401),(132,9335160505017161965751),(133,75263897227577045989990463),(135,1585320400517308437),(136,14093884496543493054526),(137,3449173),(139,8707655931443618734229),(147,14093884496544901898271),(148,10330460425648139870228),(152,104465954168967),(154,68626081068725392844500248379781529655),(157,945850874408379425862156034100),(161,136904700715047),(169,1582186419313723367543556622385158),(171,75264709028462819206832230),(172,136901748400180),(174,869299743993495686),(177,9187491964736656031880),(180,14130714920552032182304),(181,136901345820712),(184,828761847171620929),(185,886400735498763035597200678959),(193,13134590743870720876589),(195,263409273004556988532299134591587058890872691609436166),(204,37782510914142569163333649),(205,10847144912193109418018),(207,100616656707686),(209,100067236446375),(210,619044377066954497796020174998),(211,126456052408487),(217,42207532678108844387468964806379626630),(218,1121522215726776504),(220,1121523313090625705),(221,16980418781),(227,66528037609527),(235,562195986370959680856852267883732960378914),(237,609136322764451669309830643864),(241,2695449),(250,1544804497485185075),(255,594280135451020834569070125081),(261,609136322764451670959098110135),(262,16040960191),(265,21103786607843360405955800021114101766),(276,122105640140007374858846224),(277,58337570702943275355152518),(279,1720506457818644542),(282,153933305774087),(283,869292046472691846),(285,619044377066954497796087406760),(286,5071211532096787967487031337435288),(294,695760689642557540473227427872),(307,1121495824964231321),(308,136901480063124),(315,1396149973036613654),(319,107599010140682712871411717),(320,139652339499127),(322,1139545958205817015),(323,855785096552431766),(331,12282405017),(336,8486466114052485292127),(338,594280739471010633980314312732),(353,104466155389082),(356,1144031966519025736),(362,1139548159443574896),(363,12482682909),(373,1720444882952634419),(376,1409068),(381,103374594995273491332653087),(388,14093884494345543311407),(389,14093884494344469569567),(394,1720444884026638398),(395,594280739987717655566857543732),(396,869299743725060230),(398,1144031967324332116),(399,9076640358562769789097),(400,15384998935372285378580),(409,10469515317),(411,67),(416,1613958),(417,199),(418,1728646),(427,4382518401253944540209882745913572929877098500),(430,9335025397028340605076),(432,1053968221517553861),(433,116561924391109),(434,170428463505415),(435,8412688191692790612104),(438,179226167279687),(439,179227241021511),(440,179227241136199),(442,139653413519479),(443,15436677319),(444,15436792007),(446,1139545958205792390),(447,17614238568164229386743457244600606726),(449,38387748713329258855325737),(456,16980582526),(462,3300891446511098657377077607645892431837339656),(463,9335174019114578346012),(465,6288156110734699188960037119156279),(466,9335025397028340801693),(467,1139545959749345463),(469,1139545959749312570),(471,1679494),(474,1794182),(475,1925254),(476,500914421643819640010762882085025894088710),(477,128657491853447),(482,1531270608053706772),(483,76473634857100590554030133),(488,125357748953229),(490,2576158202832879112918561481547801),(497,1144037465621479582),(498,1080995317913796782),(504,111225344855152481960067089),(509,12396644407632368042000),(511,117661972979867),(516,12618104424505784590406),(522,594280739987717651168811032620),(533,125908645748947),(537,125908645748885),(548,1540295950055694343),(549,1896141343379071058),(552,999917878962077846),(555,127006881472551),(560,16913162364),(562,1026919681556774977),(574,945879886451055143739527192614),(575,279803768023152512159233417241),(576,1490998),(577,16644038775),(578,1474612),(581,9076793500193768792262),(583,519972560543231193803855317375378369150982),(584,963869286773473345),(590,12986944727088997072925),(609,1108004270019068039),(612,108203030288100962167349295),(617,77078097811945552831226054),(619,1008928926708973726),(638,7969822186296669536391),(648,1139536614571597997),(657,136901748498585),(663,9408947492308324499622),(665,8121016421),(666,2292184664666116057855129167724617),(668,8121098343),(675,66528373153833),(679,1026930674324283433),(684,616563963000060352773223678104),(687,89464680070535919931039782),(689,1067482317055287474),(695,136901345616020),(696,14020088513050473889869),(699,1135023666812846133),(701,107598567396306946577735716),(705,948297737204732587516178538534),(706,2068984064398590102679008219103238),(708,1261096408027676692),(710,76776124719558513741570246),(716,1135039063399366828),(717,17114816570),(719,17978342792608882045847998855509549887244278937122912692387844),(721,16175194341),(723,13577312601638340780073),(731,1144052858179518583),(732,12617996332616766644249),(733,1144046262788374702),(735,126941897095542867908812885),(737,874024055299688328855720280096),(746,111225344855152483302383633),(768,139652339515511),(769,1135006073418686504),(775,8120999977),(777,16712130686),(786,1582191373794627735529869023510532),(788,126455314186407),(789,8121024567),(796,7748727257969558015385141793972246),(804,1139547608345083976),(812,1535756613347213332),(815,210015244378174),(816,9335047913924751196309),(817,1031445275377049801),(818,1008892084880941109),(819,314470925711887851907893633044),(824,107599010140683813456879657),(825,12349513749),(826,7),(831,628950013591942883427355246765),(848,16510730471),(851,14499438098204019703812),(852,1277980),(853,14647012050793696116740),(854,115457101755155197662519358),(855,14610172612439680614406),(856,14794766178158820032578),(858,15089787958356128956422),(860,869292046204256390),(861,12483272757),(862,130857387614409),(864,3547417),(865,193140408490553001469529890820),(868,1144037465016688736),(869,14462598659850004201478),(870,14757800630218742456338),(871,14794640053176776130566),(874,15385134061506068627506),(876,4605397923188855557512458529186760954520985650),(880,3449113),(883,309521886228262389717431394345),(884,69822587350213885338714246),(885,1040505),(888,10470006849),(890,3481929),(891,3481959),(894,519972560624373217060128007931353023217730),(896,3350823),(899,3449129),(900,1022612829910598193043928178770),(902,3547433),(903,3219755),(904,136903761535060),(906,3481969),(907,1582186420220897410657437207363590),(912,136903493329049),(915,314470925933343356385992450080),(921,3547447),(927,79),(933,2576168112700828914875934930616368),(934,1585320401457225760),(936,9777152703221035737092),(937,16911966261),(939,3252551),(940,1135039612617916481),(941,314473646385228250089387319337),(943,3449161),(944,3514697),(945,3514711),(947,285879952189649324631225289022997450960780896705519622),(948,42208039755684025570193541756507275412),(949,14610298737421724516418),(950,532372554352735999789439778950),(952,15053020595190753755202),(955,1121505171081592934),(958,1867876),(959,1884262),(961,108203546837467422882717769),(962,864776898751234107),(963,99517144965148),(964,3383639),(968,2892119),(970,1753174),(972,127006882062505),(974,1481701871268823048),(975,95668115996806),(976,16845856894),(980,12483723329),(981,3514721),(982,963869282075680827),(985,3416421),(986,3449189),(987,6789221573771622096959),(990,3383655),(992,314467903545007346266996662313),(993,11437512784544503603238),(994,38387453524891685003911241),(997,11437512784544503603222),(998,1107986675685277831),(999,135802438246554),(1000,139103053717532),(1001,5679763009678207904344244589051912),(1005,837768498012233768),(1006,67103352950441143751065734),(1007,2695465),(1012,16912908353),(1014,128658230165717),(1016,15237560108916392214578),(1017,102266125385793),(1018,15369666760),(1020,16980582464),(1022,10957874945921974403120),(1024,37783433354953239219109968),(1025,111225344855152482161369129),(1030,14130642845363660521497),(1049,3726625148993387438105),(1050,837765198806908986),(1053,1582191373794258791633498526580740),(1055,10847144907794660253733),(1076,126456052047991),(1081,139653413257335),(1085,991287),(1087,12987070831176964505632),(1098,628947897159993720095179522198),(1116,4361195967071038955705380956799110),(1122,1376296),(1134,756690503667769384),(1136,99136086609449551411879961),(1139,1540348728224423943),(1148,8634107672321068671133),(1149,15237974445029845393470),(1154,1736788),(1157,136903694672041),(1166,2031734),(1170,15301812265),(1183,12953510069),(1184,1523770),(1185,111225861386506195044180016),(1187,855784546460819582),(1191,1531277205727518740),(1192,119688341966159519812812806),(1196,12544222867120810532893),(1206,16911966237),(1207,12482781229),(1211,2080894),(1213,16980598910),(1217,10469515323),(1219,11363649243207575085076),(1221,1135009371148746817),(1225,1966192),(1227,2031736),(1229,9408947465916823945366),(1230,12081004609),(1231,10330505466592283009044),(1241,12618536786564498595907),(1243,954858789118541908),(1246,84628386370166254490329113),(1251,117656267792479),(1257,15348200029416862588960),(1282,1135023659967586357),(1284,1139545959749345461),(1287,16577396917),(1290,1121531561642467497),(1292,3416373),(1293,2576128491667288936085706539925510),(1294,1876077),(1295,2150185509078721673959301611405318),(1297,16980517093),(1298,3416405),(1299,3547457),(1301,3481957),(1302,517250301749840558460161341250384785702918),(1303,1582191373794258791636246970105860),(1304,257511175503540295367609548808),(1305,1638472),(1306,3383607),(1308,2941285),(1309,3416445),(1311,3514709),(1312,16175112365),(1316,117110136520861),(1318,89464680070535919931039752),(1319,1139547607137124406),(1320,1121518367436087494),(1321,3547445),(1322,2292179711696774761222180664901661),(1323,1108005919152103602),(1324,3449175),(1325,3137879),(1331,7748452462183015252642955118198902),(1333,1582191373794443236556237485244420),(1334,12282405033),(1336,3383679),(1337,1121531561441165465),(1340,93998668479510228742160406),(1341,1661896990164615260),(1342,9372067517708566831302),(1343,9076770979996407218326),(1344,1535780805556273184),(1346,8302007727800892760212),(1347,972894631593811989),(1348,2150158270771006118235229424582662),(1349,37783433354953238614933524),(1350,292172589650934328110566522900),(1352,10957897434779428896790),(1353,3137889),(1355,13134590746069945851940),(1356,977365239832690760),(1357,15385071003414905503780),(1359,136903694672053),(1362,991319),(1364,93393098625440303915671572),(1367,27808503967441503524167700),(1368,12550865077),(1369,2292162365120612586711660286345224),(1370,102816485286041),(1371,16980418733),(1373,15369674953),(1374,7121258459103539544200),(1375,139103590449325),(1376,4685981958111478079561),(1377,12987016787981905764384),(1378,72543814291110806080848008),(1380,2695489),(1382,89464347758918368374235141),(1383,1572928),(1387,1531271707766587412),(1388,1544788004811014176),(1390,101166412267655),(1391,1876102),(1394,136905171460262),(1396,12581165904211053412388),(1397,314470926117851349310339678249),(1400,1387138925356941332),(1401,1139515171880190106),(1403,959367887847833757),(1405,1245208),(1406,14056905430107817787460),(1407,68626385290013864731876430773832441957),(1409,207996898847158477818741964804),(1410,11437373172956055093273),(1411,1107994371125469286),(1413,89464679944432381115793433),(1414,1531291499445788692),(1415,8523368657784919367830),(1420,9076667381809868628118),(1421,12544348973407935283220),(1425,1013428677709832349),(1426,99135754568056224639754248),(1428,11437512780696078565398),(1430,12550840468),(1432,136904701575352),(1433,1400637077976170504),(1435,136901345747092),(1439,66528373252197),(1442,14093884498194169839678),(1444,1040449724912951465),(1445,12618104419007823659030),(1450,1491065),(1451,14093884496544566927454),(1452,279803768465896887926399508505),(1453,1108012515214614567),(1455,172880391634971897449285331096375063085062),(1459,7932955736791659724959),(1460,1121502422638190758),(1461,986392784549593245),(1463,1387163114612752404),(1464,9408965512754617630815),(1467,103374594981762692249215001),(1469,108203214782563847118823462),(1470,13208440776058035019814),(1471,13134568228071808999492),(1475,13208332683067693391913),(1478,14093884496544566927422),(1479,1121523315238314168),(1482,137455463710854),(1484,13577880128860883583024),(1486,14093884494345342271571),(1488,1121523314097307816),(1489,1040449724912943272),(1490,9372054006909886062790),(1491,945853897755955137763760128054),(1492,16711606453),(1494,1121519464799273012),(1495,123149664657433),(1496,2810137),(1498,6287752498754880331020211216056324),(1501,1008892082800304153),(1502,14093884482798926438459),(1503,10367525083570372157460),(1504,309519165702428380786294333465),(1505,2271892346101135253292025345753104),(1506,13134568225872584024105),(1510,129661463554701342867070988),(1512,1720444884832141391),(1515,12080128059),(1522,193520556695584),(1526,16980123774),(1527,153933775577095),(1530,25577148472198889723119323250354501733581555138566),(1531,13134568226422339739683),(1532,118479416146543790589607942),(1533,99516339626008),(1534,127008023060591),(1535,3791545930403809003446374208012030985399115782),(1536,49187399129987718660769329979488223240),(1537,402943173672859391269022351191967524921361),(1538,10920940892388331905032),(1539,89464348029139843910148101),(1540,421969742677092898114105378711087295365124),(1541,107900983327660189825122374),(1542,1139536611080765480),(1545,1657386792527921231),(1546,186923151433795),(1547,193520556802127),(1548,14020088513050473832525),(1552,2048768509300306193827614299308036),(1559,240188780772717486579109855257),(1560,4685909891718796730393),(1561,136903627710648),(1562,38387564205351178317865007),(1566,84633994675830989344940040),(1567,14093884496544365551703),(1568,2892057),(1570,2576168112700828914875934930878544),(1572,14499438109751106387972),(1573,9076622342513851834518),(1574,14093884494345342009395),(1575,68916889258322026468835528),(1576,2941239),(1577,12064648055249806393410),(1579,11363649242107861958661),(1581,128654404575399),(1582,267425577257171164430682325012),(1583,136901748498601),(1586,12483272769),(1589,1416267480067569535053966754091104943032442886),(1591,2892105),(1592,2576168111189487141387865214869552),(1593,14093884498194169970782),(1594,84628386433217747979804692),(1595,1148557009912217778),(1596,292182262238213470250569220116),(1599,11806353092076257017881),(1602,2576145827663652890332513010057222),(1603,12618469227620675018774),(1606,115465033918153988346789950),(1607,14093884494345342271579),(1608,57430765657770610398552216),(1609,2576170576490284032236265043787782),(1611,990910679707459780),(1616,13577835024694687432752),(1618,1042376947105171238961067270152),(1620,74356907868128918665347224),(1621,75263602232841539813818520),(1623,279803768797938281252567457817),(1624,12987016787982039982112),(1625,2810206992015150592083740743505054499909124136),(1627,136903627808952),(1629,111225861386506744732852297),(1630,980554900165229981190756499462),(1631,1121531561441304760),(1632,21103644591356310488466182758950109190),(1633,1711436585126092892),(1634,63477776684810690564831013789095395415),(1638,7971754532725210308949869229817860),(1639,118780098020886115820675078),(1640,2393581843499448031193139580682248),(1641,136904701427878),(1642,8302007727800892956829),(1643,2576168112700828883325445483077654),(1645,75263565330344543872532632),(1646,9187446939738518765720),(1647,314473646569853338256736239648),(1648,2576168106353008928520021565685768),(1649,99516339626068),(1650,215420307215227240267938709524),(1651,74356907868130567932788888),(1652,136902151151794),(1653,51513264203524986388969750141889331220),(1654,215421214057188421827633004564),(1655,172881887523589297107181947861687311925254),(1656,1121517267924459668),(1658,11437535316287005581337),(1660,13577312604388730216457),(1662,107598382910851808959569961),(1663,982954919004746136508650536964),(1664,15503646889),(1665,12148170806),(1667,881516070650823149021578166292),(1668,11363649242107258019859),(1669,114860497212369227316109332),(1671,135255433863337),(1674,117658147291287),(1675,84628386370172851560062996),(1677,108203214796077944535818278),(1678,38388006967746293205270566),(1681,16711024704),(1683,38388006967742994066366513),(1684,106390158108042179646136352),(1685,115457101795695840645857311),(1686,65139919988403118505392991128179048454),(1687,13134644792563942072356),(1689,990910679573217414),(1693,9076626847213796245663),(1695,1121512863770214484),(1699,17114800224),(1700,101167217483841),(1701,17114800252),(1703,12148170810),(1705,1121513417351700637),(1706,12986944728737324990481),(1708,12349513786),(1709,1022612829910917951368129683543),(1710,14362935495),(1711,9076667381809868628134),(1717,12550840341),(1723,100064081485887),(1724,117110539198621),(1727,12147916858),(1728,10330613552982870114321),(1729,14093884496544902397999),(1732,1396185707433091110),(1733,628946083992661255283329531944),(1734,99135754568056224639950865),(1737,8486529193584326156325),(1738,1080989268317118505),(1739,1080990369708310633),(1740,945858734049520399439909863476),(1742,11437373172956055117849),(1743,8412616109903590531145),(1744,14093884498192760496190),(1746,8855446054062535483441),(1747,8855247895676850700337),(1749,1108015815964745894),(1752,309521886043776930732528926745),(1753,232729430778677854476209165504085757659923868658302982),(1760,136905171460294),(1761,990879888884989980),(1762,89464348029142592689324040),(1763,11437445230550092947478),(1765,117108257234972),(1766,279807698175818435469571915808),(1767,250080512621206049824081870856),(1769,309521886228262389718572482633),(1770,240188780588150954005828599833),(1772,139104060407995),(1774,9187478466035421749398),(1775,479136350120297425260912114390314814521350),(1776,123615100264523036400721926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f407d81810019 0x39c60c8657093e 0x1d2c2ce85a10b52 0x240c41589130a8a) (w 0x146400284db1752 0x39e137863b043e 0x39c2b58ba91225 0x17c002865d01e2)) (q (w 0x1b2a073c03b01ae 0x301c09f814b06ae 0x28d4513870d0662 0x9ea078c7ff1016) (w 0x2fdc35580b504a6 0x1d0c51a87b304fe 0x140a07dc5450e82 0x3c407ec339067e))) (q (q (w 0x19437f819b01e3 0x52c06d81c30052 0xcc45fb85d1027e 0x1c3408987b50e2a) (w 0x202c4028807144e 0x151410f800509b6 0x3ec60183fa81b7 0xdc3b587010eea)) (q (w 0x1426d800d0ee2 0x195c24f8c190b42 0x18ec3a585a901b6 0x2fdc13f87450e0e) (w 0x1c542e887430f66 0x3610f85450e8e 0x3f40068365105d 0x1d043a18a350f66)))) (q (q (q (w 0x3344417400d8a8a 0x28b401380250052 0xcc409f814b066e 0x36c32b849f001a) (w 0x87c2a2874b0b52 0x363be856b0c76 0x87c3a5859d0d41 0x2f447640db8c76)) (q (w 0x237c47482771746 0xd8c5d1879481f7 0x22c2ca834715ae 0x3ec596850f0a26) (w 0x19ac2ce85270312 0x1d0c51a8a71144a 0x18ec30a84170e82 0x3ec2c28b4a81fb))) (q (q (w 0x209c28c8a350f12 0x23a45d188ed017a 0x1d45fa412391be 0x3ec58281af031e) (w 0x1b743ff8c191b66 0x2e8c47680bd0246 0x237c472882711d2 0x4fc2a6821f0c76)) (q (w 0x213401e40758296 0x2d140778ad70b52 0x201453881130cd6 0x1e5201ec63b0ffe) (w 0x2d144088a2515ae 0x195c24b84f10982 0x11cc5d1838d007a 0x16041a38363174a))))) (q (q (q (q (w 0x143c289808b0b2a 0x4fc0a58075165a 0x153407e8331027a 0x87c30a84db01b6) (w 0x1400a82b90c76 0x35419584170cba 0x2504073800d143a 0x146402f82e705a6)) (q (w 0x3617180d70076 0x151438a8ca1137d 0xf745e8807b102a 0x18ec10f800d07ae) (w 0x149a006c993118a 0x4200ac50f1732 0x3014600400d801a 0x3434a80048077))) (q (q (w 0x193c0658c5a801b 0x96c144823b0586 0x1ccc0588dc6807b 0x1d652088de80bf) (w 0x36002868d0019 0x317c065cc650021 0x11cc485400d801a 0x1a3400687e881af)) (q (w 0xab46a44005800a 0x20e1568082801b 0x1dfa06dc005132d 0x88c19840e78c46) (w 0x18b406d40ef8296 0x3ee10381a281b7 0x14ba07ec37b1b3d 0x187c4cd41238c36)))) (q (q (q (w 0x4ce25a80028257 0x1f2a0b3c0090f85 0x17cc687416f8012 0x65e0048a8c8317) (w 0x30820cdc6151b55 0x18342c141a3867e 0x10630380408357 0x22e20d7c30d0eb5)) (q (w 0x14ec29a41318262 0x42e08589f0836f 0x335a048c0250121 0x117410541bd8c0e) (w 0x31622f80c48393 0x32ca09ac60b0269 0x17742cf41cf90d2 0x61e60b818683a7))) (q (q (w 0x25a0eac6070705 0xf5c048409782a2 0x54631181c88123 0x11f20e4c40303a5) (w 0x29c451a85a9031e 0x2ea424180da83a7 0x7865ac892683b3 0x36c30581d90901)) (q (w 0x796004848483b3 0x2c1206dc0db03b2 0x182c51a8a71189a 0x13045fe831483b3) (w 0x7940024135826a 0xac014852083cb 0x80e06d890483ef 0x8164cb8afb0e42)))))) (q (q (q (q (q (w 0x119c23b82810025 0x826102801e840f 0x22d405284611509 0x4c10382e10d1a) (w 0x121419580090cba 0x8241028afb0406 0x19441b08436840b 0x265a103c5f50c9e)) (q (w 0xbfc5af4205840a 0x197406d831c8413 0x229c6718b2c8417 0xb4c1748949042b) (w 0x36c48689d50437 0x76422b82768447 0x2432113c0bd146a 0x2f4670422d81b6))) (q (q (w 0x338c136423385fa 0x92e1a883868483 0x2412127cd0304c9 0x88c0048255800a) (w 0x11a407586368447 0xa6457b40eb8c32 0x22ac13cc25704bf 0x1224627427f9222)) (q (w 0x103c52880cd0762 0x9e445440cd88be 0x2a4354428f921e 0xb0622f8a9e8563) (w 0x260449182331309 0x245c66a88b08597 0xbce25b8d32859f 0xba414c8af70d51)))) (q (q (q (w 0xd14179430384b6 0x20b418ec897060b 0xc0e17484690606 0xca62758c6f0711) (w 0xcee204849b15b1 0x330454480bb19c1 0xca41f483f50676 0xdac3e285ab0b5e)) (q (w 0x53c304863b0a6e 0x1c0a19ec049098e 0xcfe30c863b1ab6 0x1b8410487a71aa9) (w 0xcb41ce8c050386 0x1240a7826f05ea 0x2a241a88b7e8413 0xcc4108821d016e))) (q (q (w 0x2ec51387b317ee 0x204425386550936 0x368466f8ce11032 0x24542a4833f0412) (w 0x24244838049067a 0x131c5d4882b1206 0x1824181827f029e 0x18ec1118d5d051e)) (q (w 0x96c30c820505d2 0x31205dc2d31282 0x103c26182f304de 0xb0444b845f0c32) (w 0xba4111865d0176 0x22a205dc2d31282 0x228a062c2591492 0x3342104c2591492))))) (q (q (q (q (w 0x87c13fc74b16b6 0xbf431d88b10ad6 0x1dfc30a86951646 0x824024854901a6) (w 0x11a40628481017a 0x19743008d5d05d2 0x22ac0248232851f 0x35e4160c8991146)) (q (w 0xba431d828f018a 0x369c2b5827e851f 0x244430a8695122e 0x2f40698233122a) (w 0x23f4024854905fa 0x18041478907121e 0x6a431d865d1aba 0x117c66a86a884ff))) (q (q (w 0x2b2463f428f881e 0x70a179c21f11c2 0x1b8438380e104e2 0x31fc3a087450db2) (w 0xd5a138c60b05fa 0x1b8c51a86f50496 0x1f7405880e10dba 0xf5466f86cb0982)) (q (w 0x84430582fd0c76 0x1242a48271043a 0x84424b8d328423 0x22ac40f889f114a) (w 0x130c44c88a31776 0xda422f8617081e 0xa3c52480d519ba 0x33741bb855904b2)))) (q (q (q (w 0x6a405d827f08be 0x88c10280d50656 0x2ee169894105d2 0xc120b5c25902d5) (w 0x2dda108c82d08d2 0x121210eca7914b6 0xb4c4a080bb02d6 0x16c07040bb8efa)) (q (w 0x88e1e8843e80b7 0x92e1198a7919e9 0xe1a05dc0bb0021 0x1b843af8d17150e) (w 0x2ec422442718092 0x53c063427f97de 0x18ec5e889bb102e 0x4417180ba818f))) (q (q (w 0xa3e00480868177 0xc0e48682810009 0x2ea01ecd150079 0x2400043058fea) (w 0xcf62608a50865b 0x17ea075c0eb0609 0x144c2168435040e 0xb3a103c259165a)) (q (w 0x34c062840f0d2a 0x81a167c46903aa 0x2312103c4690c2a 0x824103877f059e) (w 0x75448a42078902 0xae434a8b31122e 0xba4103860311fa 0x81406a832b01d6))))))) (q (q (q (q (q (q (w 0x3ae18284690176 0x560e181890029 0x52075c0eb18c9 0x87c30a80490a9a) (w 0xba41088896802b 0x360068484840f 0x3aa104c61714fd 0x32aa006c2e3001a)) (q (w 0x2ea444b40eb88d2 0x97e12d825e8423 0xb8c1748211090a 0xfa41fa8cee8423) (w 0x14fc19d83290f8a 0xd82167c4c706d6 0x144c2b085fb0ca2 0x1854292850f0856))) (q (q (w 0x1240a782cf1266 0x20bc496892f04b2 0x22f447e89271246 0x357417e830105fe) (w 0x117c32e8601018e 0x24bc06989e88653 0x31219dc9a713b2 0x117c19fc90f05d2)) (q (w 0x2ddc6bc88fc8693 0xba439987630582 0x131c0888819102e 0x117c31d833b0692) (w 0xca40e782110652 0x35741088ba101aa 0x81463282e308be 0x84600683050176)))) (q (q (q (w 0x97e487825f1151 0x241c48a8049059d 0x131c13f8a9f1206 0xdd406382e904be) (w 0xc045d6814f0cba 0x7405b42c185fe 0x36340c8818d133e 0x1b043b08ce1070e)) (q (w 0x1241b5853f0356 0x241c48a8819102e 0x2a7c26381111206 0x31c16082e904be) (w 0xdd431d8bad029e 0xd8200ec2e30cba 0x174c2d9850d14ae 0x96c30c85250d3e))) (q (q (w 0x64617188ba831b 0x35740c6801d153e 0x1fb200ec65d0656 0x6362fd864f0ca2) (w 0x186412d801d081e 0x1240a782ce803b 0x20bc496892f1266 0xbfc45e89271246)) (q (w 0x180406382fd0602 0x1d403540c78cba 0xb9c399876316ee 0x131c0888819102e) (w 0x73c19d863b067e 0x1d617180d5018e 0x185429285a30d3d 0x19741958d5d00ea))))) (q (q (q (q (w 0x9640c64075803a 0x33741bb8b310572 0x7403a840f0c2e 0x294200ec0d50656) (w 0x186420784c30366 0x84400e8c6480eb 0x3418280bb040a 0x242c2198268803b)) (q (w 0x1974195869f0eb2 0xb8c62f8910818f 0x131c10e8110831b 0x243c17e80bd0357) (w 0x1974300863b11fa 0x6341718c5f0367 0xd0c66e418d818e 0x354063818d039f))) (q (q (w 0xc14006801d18ca 0x3600880bb040a 0x7612d803d0515 0x2922006c00d132d) (w 0x316c148403d84ae 0x196c1628d150ac6 0x96c32584b915e6 0x31e17088a28177)) (q (w 0x1e30c80070175 0xb9447e890d112e 0x2c19940bb85be 0xa0400280bb090a) (w 0xbd402880d50cba 0x1a34000418d85fa 0xcac24280090423 0x12e4699421d8cba)))) (q (q (q (w 0xb0617088b084bf 0x130c12f42cf8d16 0x9c43d3425f881e 0xfcc3338369021e) (w 0x245c44b80cd1b2a 0x197447e88bb1222 0x97c199840f08be 0x87422f868d0d16)) (q (w 0x634028861705fa 0x117c12f80c6819b 0x241c00480051346 0x63430b8051019a) (w 0xab45d487b6819b 0x636108890c821f 0x1a3448842118656 0x96c345800f062e))) (q (q (w 0xa92007c8fd0546 0x22a444c88ab1a02 0xa9620a88ee84e3 0x192c151825b0479) (w 0x2c3458270847b 0x3c05d82e10d1a 0x1417e82f501aa 0x1974066810f0502)) (q (w 0xa8c1a18ce68017 0x185c10e845f196e 0x354066810f0016 0x1432e82108017) (w 0x3dc04a8666801f 0x19746c580c70cca 0x357432e8a7d0582 0x354003868d0d16)))))) (q (q (q (q (q (w 0x1974140800f090a 0x2e17a800b00a2 0x293a007c68d0019 0x3c49784c7195e) (w 0x2c45e8927125a 0x250417e8051090a 0x2e102800d05f2 0x2ee2078617074d)) (q (w 0xae4598837719b9 0x87422f80bb019b 0x354195800b00a2 0x81400682f91282) (w 0x35430c823c8017 0x2ec0e740518902 0x2c0878051043a 0xbd417c82fd1282))) (q (q (w 0x2e006820501aa 0x53c26380e913a1 0x268c34689cb0d16 0x180400288cb1392) (w 0x632028c65d1752 0xcac0288281000a 0xa8407440518cba 0x362c19d81d5029e)) (q (w 0x35ac33340f78cba 0x2ddc3c88cb0821f 0x233405e84c714f2 0x92a087c14f021e) (w 0x23544ef8049017a 0x18d4111410f821e 0x12e40548af7023e 0x2f402d813d1776)))) (q (q (q (w 0x233c6d289d90092 0x2ea42408601021e 0x144346865d04b2 0x47e2638dd4821f) (w 0x26944d689a7043e 0x2ea4240810f118e 0x2442087c68b0d1a 0x9840c6c90f1a52)) (q (w 0x1d2437087ab01c6 0x2eec1988a310e8a 0x846024821f01fa 0x88e263814f01d1) (w 0x1d1211ec90f1222 0x12410f8331194a 0x16a450d848e8497 0x33f454b85cb0696))) (q (q (w 0x1c1c53887b30fce 0x5fc52687030e0a 0x27644f38851130a 0x92c09f814b029e) (w 0x12e432d8565047a 0xa0410f80490422 0x2da0a5c0fd0cba 0x1704282844502ee)) (q (w 0x3bc2f085e30423 0x1ecc08883150662 0x1e943c48a71144e 0x30d401f87a30f5e) (w 0x53c1f9824d1962 0x22ec46688cf098e 0x52c46888c91186 0x1974140864b01fa))))) (q (q (q (q (w 0x12e416a88f481fb 0x3f448b82cf05be 0x10c02340fd8c96 0x53c63f82e11462) (w 0x365410f817f098e 0x26a44d289ad134e 0x241c4d089751082 0x105c32980fd118e)) (q (w 0x43c346865d0502 0xb0448b404780a2 0x31e063890680a3 0x952023c68b008d) (w 0x144e840fd8416 0x144d1410f8416 0x272a0a5c65d0592 0x1446589c90446))) (q (q (w 0x272a105c20b021e 0x22c2111c6c9000a 0x2ccc07c424b85a2 0x22c402480bd028a) (w 0x3e646a89df126a 0x13b2138c21f0495 0x2044ec88a9021a 0x2e9c41d80bd07ee)) (q (w 0x70c00d82cb01f2 0x1eac32f80e3187a 0x1d2453886e10e0e 0xcc402d87410e8a) (w 0x190c5dd82711462 0x18d421c401b8092 0x105c120826b0bf2 0x6c040c0a90972)))) (q (q (q (w 0x3e634680fd1b2a 0x131c5de814f02d1 0x3e446688d5119e 0x228a07cc68b0d1a) (w 0x20345de410d85a2 0x5a610f868d134e 0xb4449382791145 0x269434689a71862)) (q (w 0x245a07cc0fd01f2 0x3e45eb40fd859a 0x9ae166823c81f3 0x9c632e80011219) (w 0x2502150c2cd120d 0x34102804701f2 0x34c4fe40478016 0xcec03580f713be))) (q (q (w 0x357432e8ba90b1a 0x249a07cc68b0d1a 0x131c5d4821f1baa 0x3e44d289ad134e) (w 0x24ba07cc68b0d1a 0x1f44288406b80d6 0x5404a82a50583 0x1b84383871501c6)) (q (w 0xcc40bc87450e8e 0x87c2a680491462 0x56346823d175e 0x23d428882e1073d) (w 0x1a2c00a891705be 0x5e6538822e802b 0x31fc4d587410a4a 0x19240a7821f0e4e)))))))) (q (q (q (q (q (q (q (w 0xa3c26389270c32 0x5448389a5134e 0x357407c821d0d1a 0x14940bc87a2802b) (w 0x197446a8d8b1962 0x233c26388c71aba 0x5446240f9919a 0x52e105814a802b)) (q (w 0x9a42c680f700d5 0x19742a6801b0152 0x6e346814b1aba 0x30c445882791269) (w 0x3de4ef89eb05a2 0x3dc00d81691349 0x6e345868d0296 0x1a2c07e826b0541))) (q (q (w 0x3e200dc01b0d1a 0x233c6c5814f0c2a 0x1a2c00d868d0cba 0x81402380151282) (w 0x268a00ac00b001a 0x7fc48b401b81b6 0x13142ea8c84808f 0xd2c28087150996)) (q (w 0x1d1c51880e91b9a 0x31fc0a783f308fe 0x2734424897d1396 0x3a602480db043e) (w 0x6c07480db13a1 0x130c1be40f79b2a 0x3e622f8617081e 0x185c07b840f1411)))) (q (q (q (w 0x6c07480468297 0x199448840479b2a 0x32c41b4833c81d3 0x1d243d580e905e6) (w 0x5a65dd821f0662 0x31c0b482cf122d 0x52c023845f04be 0xb4445540c78c2e)) (q (w 0x5e61b48cdc8297 0x1b840a582f3187a 0x35410f83310e8a 0x12422f83a51776) (w 0x43422f83a50496 0x3de07b845f074a 0x199c086c2cd1221 0x117c0b4835d0116))) (q (q (w 0x3dc07e80470542 0x3400780c71282 0x11e10280150016 0x31e486800904e1) (w 0x11e006868b008d 0x250422f83a511b9 0x3de06d88cb01f2 0x52e023800d002a)) (q (w 0x185c170825f1125 0x22ec004800108be 0x1a3432e832b0296 0x11e00a800d008e) (w 0x273c4e881d51255 0x169453e89ce8297 0xbcc0a78dcd06d2 0x272c10f854d07e6))))) (q (q (q (q (w 0x197400d80db13a2 0x34023868d0016 0x11c0068a23040a 0x5a606d80c68037) (w 0xe9407c8ab70fe5 0x11c006801b08be 0x117c0664047802a 0x3f4179810c819b)) (q (w 0x25041b48a330d16 0x1a3406680bb00ea 0xcac00d845f008e 0x3410280d50cba) (w 0x3dc00dc0150016 0x1f6a023c015001a 0x232c02380cd0176 0xcac00a801b01b6))) (q (q (w 0x56006820501aa 0x229c00dcce3166d 0x317c4a080db05a2 0x2540cb4047802a) (w 0x11c10e40bb828a 0x354c4544047801a 0xc16884811862 0x317c4a0868d14da)) (q (w 0x3400a8047040a 0x11c00a82ad196e 0x18641518284819b 0x5bc628878281ef) (w 0xc5a07cc91113d2 0x1e5405e80f9051e 0x269414789a681f3 0xa3c48b410d920e)))) (q (q (q (w 0x43407c89df13d6 0x13602680f700d6 0x196c6e085611749 0x243c17088a90972) (w 0x3de32e86150c96 0x12e4477867f0cb5 0x244417088ab05be 0x84207cc64b0cba)) (q (w 0xcc42f085e3007e 0xc5447e893101de 0x1ecc61a865f174e 0x29c411388fb144e) (w 0x1ebc3d285c30f12 0x131c658824d0f46 0x3dc07c814f07e6 0x197468086150502))) (q (q (w 0x3be0868926807f 0x27ac48b828f1269 0x3404077803f13be 0xfe3458d5d009a) (w 0x53c09d8a930319 0x3f416689071222 0xfc4a0868b009b 0x2c0068205001e)) (q (w 0xfe0668047002a 0x144207bc3171221 0xa9207ccabf085e 0x1a2c07b80f905be) (w 0x3e66ae87991216 0x53c11387a30319 0x245c48888fd01ee 0x3be0778d5d121e)))))) (q (q (q (q (q (w 0x2f447780bb0581 0x1e5403582df051e 0x3bc6ae865d0b1a 0x134035c68b01f2) (w 0x3c03589410d16 0x2c0068205007e 0x2e0668047002a 0x2c65b82a3039d)) (q (w 0x81406a8015008e 0x5ec518400b932e 0x7d45bb400d842e 0x2f4007ca79160a) (w 0xaec132401585fa 0x28040ea8938807f 0x16dc002404791b2 0x232a026c65d13aa))) (q (q (w 0x1974111406b81b6 0x432e83028177 0x632e832b0502 0x2e3a066c0db0295) (w 0xae465b40ef82a2 0x3e6002821a81ef 0x1345d4865d0c02 0x11e0238a06809b)) (q (w 0x2f44c981bd1189 0x12043bf80c505fa 0x81416982e91282 0x14a023c0470c76) (w 0x11c026405386be 0x9da023cba90d2a 0x2f451a81d90286 0x15b41f8410d8e82)))) (q (q (q (w 0x133426786af0ed6 0x94417582530d56 0x1c5458285a1180e 0x29c40ec81d30e0e) (w 0x1d043a28747146a 0xefc09f80908277 0x1c543a085d10662 0x9dc668872f146a)) (q (w 0x24610f8ae50312 0x28d43da836501e1 0x24432b87ff100a 0x2f43a5859d0b52) (w 0xbf42a2856b00f6 0x12043be821f018a 0xb4c17489931282 0x81434a84db0c76))) (q (q (w 0x4ea03dc65d0c02 0x2c8c45a40918a8a 0xbf40488331028a 0x281c4fc8939043e) (w 0x27144cc886513c6 0x1a54026846d00f6 0x19741028ba90c02 0x2aec462800b008e)) (q (w 0x34ca023c00b009a 0x35e444c407b868a 0x4ee6bc88aa81e3 0x4ea09fc1b11ba9) (w 0x3c417e80bd0356 0xb4c1748941018a 0x197430082050c76 0x4fc2f28232818b))))) (q (q (q (q (w 0x3c653c827704f6 0x24e405e84c705fa 0x3144f788d913c6 0x11b40238a9f0c02) (w 0x2c102865d009a 0x3e2023c011003e 0x36c5d4892b0c16 0x1dfc1b980ea809b)) (q (w 0x224c5d4848103aa 0x264c026840f19aa 0x81406a869505d2 0x136005804708c6) (w 0x31602682e30459 0x130c17182e90639 0x185c02680c5081e 0x136005804708c6))) (q (q (w 0x2a7c43980050429 0x1974005804708c6 0x316169894105d2 0x33c07d81370589) (w 0x76c2fa852b01ca 0x250412c80c506e6 0x185c10280d505a6 0x11c231804d153e)) (q (w 0x114a062c65d0016 0x2e1c26087c700be 0x73c062405f8f82 0x118c10280d5153e) (w 0x31a062c00b008e 0x1d2067c32b03ca 0x30cc15c84630686 0x11c026865d019e)))) (q (q (q (w 0x81406a80c50016 0x1a34023c0110656 0x87c345810e809b 0x24ac26382fd1baa) (w 0x2ea430080051392 0x13432e80bb0002 0x1d6102804700d6 0x31fc3a08a710269)) (q (w 0x24ac69f82fd043e 0x194c06d80cd1396 0x1a2c231820500d6 0x134005804700ea) (w 0x1ac5d4816880d7 0x24ba035c04d0656 0x14a03ac9e903aa 0x244198405388da))) (q (q (w 0x27ac6d289e7125e 0x21444c289bb0216 0x2ee32e860113b2 0x24d449984c70e4d) (w 0x2444f940c5925a 0x27044ee898d10b2 0x24610f81d518fe 0x27f405e8a791b8d)) (q (w 0x35dc062809113be 0x18040268bbb0176 0xde4029865d1752 0x81406a800b00d6) (w 0x1a2c03580470102 0x131c00a4091808e 0x180446788cd117a 0x12746ef40158cba))))))) (q (q (q (q (q (q (w 0x2045dd40bb9286 0x3694497810d0662 0x35dc023868b13b2 0x2ea402680150122) (w 0x314a040c20500d6 0xdbc2d080c58c82 0x323418a81110e9a 0x1d243c48a710f56)) (q (w 0x131c10f8c7f0e82 0x24b44948923126a 0x8140a7800b06f6 0x7bc1008242819b) (w 0x15c2b288ed03da 0x10c5e685d5001a 0x1514603806100e6 0x260410f814f0656))) (q (q (w 0x28d43a489db109a 0x1c1c3a081d314e2 0x31fc3a387150e8a 0x33e10f811f043e) (w 0x39626380bd01e1 0x3944ef8abb019d 0x1a2c6bb8081019a 0x180400a80910a32)) (q (w 0x11c102865d1752 0x206005806b009a 0x96c1638d150349 0xbd417c89410c96) (w 0x3762048c20501aa 0xb844a088ab0972 0x279c5758565059a 0x27ac6d289e91222)))) (q (q (q (w 0x301c4a18038819b 0x243c4ed8b8d02fe 0x33e32f898113ba 0x27cc31f8c070071) (w 0x1ab408889b31b26 0x1c1c38a865f019e 0x1d1c3c48a710f66 0x31fc3a087430e8a)) (q (w 0x2c1bd8205043e 0x3344c9865d0502 0x231401ccd97082e 0x3541bc80530122) (w 0x186434582050102 0x134005804700d6 0x1eac3f380ba8123 0x2ee263870b0e0e))) (q (q (w 0x1aac046840b18f1 0x10c0ba8951016e 0x2ec60381c3037e 0xc0417089091206) (w 0x131c13f821f05fe 0x197414086a90a8a 0x2eec028849108ca 0xb1c68a82910312)) (q (w 0x1c074825b0c96 0x35417a82f91282 0x20402386190d16 0x2aec102804d00d6) (w 0x2b92028c00b00d6 0x1c6ec820d0506 0x3a425c82cd1282 0x20410280d51222))))) (q (q (q (q (w 0x24465f804d008e 0x23603586190016 0x1c6ec81890335 0x12444a0855f0972) (w 0x20406a87ad121e 0x31fc3a287070122 0x1ac0288205043e 0xdba003c08d008e)) (q (w 0x44447d874d018a 0x250c00384c7191a 0x24428c837b0a8a 0x1d1c38a8789029e) (w 0x29c432f87490f56 0x81410f8c7f0e82 0x1e028800b011a 0x1d341b7863f0189))) (q (q (w 0x276c2638c8d0222 0x1eac32f80071312 0x1d043a4878914e2 0x2c1bd821f18fe) (w 0x53c02880910a32 0x1a2c4c98205011a 0x164c4ce4007808e 0x204003835f0a1a)) (q (w 0x2314035800b008e 0x14c6bb8038800f 0x1a2c026801506f2 0x81406a8081000e) (w 0x2cc4005804700d6 0xcac04080070572 0x1ac236820501aa 0xbe41d540078016)))) (q (q (q (w 0x29c41668d98802b 0x3f410f8c7f0e82 0x33408489410c86 0x103c30b80151752) (w 0x11c003868b00d6 0x198200ac205009a 0x543318769153e 0x11c10280d50cba)) (q (w 0x103c005846d009a 0x22ea00ac06b000e 0x3bc00a8ba9078e 0x1c00580470c2e) (w 0x1d44f5401580d6 0x159405988f28073 0x2f342ea800d00ae 0x74c03080730086))) (q (q (w 0x216449989f3180e 0x1043838715131a 0x1d1c3a48a3514e2 0x87c63f87410e8a) (w 0x365c32e88730656 0x24d402f89fc801b 0x13041d1405193ea 0x29c4020866d1266)) (q (w 0x25043a08643146a 0x14410f800d18fe 0x103c30b8d971aee 0xdcc01c887306d2) (w 0x5406a865d19ba 0x1c1d28bbb0d16 0x11c035800b08da 0x198a006c205009a)))))) (q (q (q (q (q (w 0x1ac023800d0376 0xcac07b800b000e 0x81406a806b002a 0x28244a0400d800e) (w 0x103c1d2889305a2 0x540068c330572 0x1ac23680070c2e 0x81406a832b008e)) (q (w 0x2ea400040078016 0x18641518cbf01ae 0x2852000c00b000e 0x952006c2ad141e) (w 0x5632e80010c02 0x1a007c4c7001d 0x36005846d001a 0x3400882e3040d))) (q (q (w 0x21449c4039802a 0x27bc17189108083 0x13617181b2808f 0x1344f180871235) (w 0x10432e860105fa 0x81401c800d008e 0x1202006c0150002 0x2f400740158002)) (q (w 0xbf40018795001f 0x43008205002a 0x6006868d0cba 0x8b400480051409) (w 0x185c0058463142a 0x31a002c0070002 0xcac00280db0d1a 0x185c0058463142a)))) (q (q (q (w 0x73a002c0070002 0x14485820501aa 0x2c003800108c6 0x163758001932e) (w 0x246a003c5ff0a8d 0xb444ab8ab505c2 0x3617382f08017 0x231400acc5f132d)) (q (w 0x176c0b6827c8073 0x11e3098b948083 0x187434188531729 0x25dc4cb879504b2) (w 0x1463418996809b 0x14e4cb86130bf5 0x251c02bc61f1729 0x18612c805f8902))) (q (q (w 0x132035c0db0f42 0x14a026c0db10f6 0xb1c22083ff01b6 0x2a9412c82f5082e) (w 0x25dc17a806b009a 0x13606d87a101b6 0x165408b86810485 0x118c1b340538656)) (q (w 0x28cc5df8d1680d7 0x105c029877d00d6 0x1e52029c3430116 0x19c1dd8053155e) (w 0x265c3098b95005a 0x5425182590116 0xcbc59680db0072 0x7740ef8b6b009a))))) (q (q (q (q (w 0xbd416382c5001a 0x182006c87b04b2 0x1bc417a800d01b6 0x36c3d080db12ee) (w 0x36c4bb400d98ca 0x312402086d4802b 0x342424041999e 0x1360928128801b)) (q (w 0x3600882e30019 0x9644a3825900ad 0x19e45aa899680a7 0x25ec0294061801a) (w 0xbd403080db001a 0x303446840539282 0x17a030c54b0a82 0x340c06d897b05ea))) (q (q (w 0x1214006805305ee 0x13ac2ce8b7080a7 0x19e44cb405f8b9e 0x14c004891c80d7) (w 0x14c33c800c80a7 0xa54412400d802a 0x1892029c2570f9a 0x2c1417d82771b02)) (q (w 0xf9c2e44073817a 0x206340899680eb 0x10a45f2834f1769 0x28d451287a71636) (w 0x267c36e86df0dc2 0x128c0a7800d00ba 0x176596808b1466 0xc02e81e11269)))) (q (q (q (w 0x176006868302d6 0x10841a383430725 0x21fc5f28bb507ce 0x289437087ab0126) (w 0x1d0c3a28749146a 0x87c04b8c7f0e82 0xc0a784a31326 0x120402e8463001a)) (q (w 0x265c12c80c3118a 0x14404082d31282 0xb4c01c894080bb 0x195c2f0857a8073) (w 0x2f940398794810b 0x1b843d58c150126 0x1d2451a8789144a 0x31fc3a087430e8a))) (q (q (w 0x53c2518993043e 0xe4240800d0006 0x2ea4040805100ba 0x114a006c011132e) (w 0x7a01cc41309aa 0x3600680c9001a 0x3202eccc30a09 0x29b45aa400d80d6)) (q (w 0x4ac01f406b801a 0xcac06a802f0062 0xfe00682590c4e 0x2e54039c5fd0c59) (w 0x34035803f0103 0x32c3a9848504b2 0xfe00882d30b36 0x15a035cb550019))))))))) (q (q (q (q (q (q (q (q (w 0xfc4bd894704b6 0x1ac12d832301b6 0xfc33d899280af 0x29b40308630810f) (w 0x15c006808712de 0x2502006c03f00d6 0x540068bd700ae 0x560c28cfe801b)) (q (w 0x265a01fc45b09a5 0x12ac561405782b2 0x15e02b8c6480c3 0x246c62f801b1315) (w 0x6e4cb8057001a 0x15e21d88f90871 0xd0c01680671589 0x23143a9801a80d7))) (q (q (w 0x21e4cb86790037 0xc4c506800112e1 0xa643e6408d8646 0x24612b8997172a) (w 0x13f2049c02d15b9 0x7cc6494097805e 0x325a059c669062a 0x191400940b788be)) (q (w 0x17a42bd40bb8d1a 0x31657e86568187 0x289458d809b0081 0x1e5c3c786cb0e66) (w 0x16e4187830d029a 0x100c00780bd185e 0x128c305863b098e 0x26e19689728083)))) (q (q (q (w 0x13cc29b8c0b1789 0x14fc03c40c78012 0x32e04a8c7480f3 0x26e34686790135) (w 0x18e2066c2210385 0x33e304878914e2 0x1ea06bc1ad107d 0xb8c433407b8776)) (q (w 0x35a06dc839105a 0x1b0c032836b0dfe 0x7e4675801700ee 0x98c06f80dd009a) (w 0x1b046ce827d1696 0x1e2c51a878914a6 0x27412380090f02 0x150c2814017817a))) (q (q (w 0xd41c540778ad6 0x1ed403b403583a2 0x37e2b9880281af 0x39631e849b0cad) (w 0x4a074c0090201 0x30ca075c68f0cf2 0x2cc2e540ef8566 0x5454b40b3990a)) (q (w 0x1860a4806081e3 0x3c635780f11511 0x3de251856b1a15 0x21207cca3f1619) (w 0x1742042c8090f72 0x218a07dc3f90442 0x20c407ec61900e6 0x4ac002886a8203))))) (q (q (q (q (w 0xc41488313159e 0x20d4080825b005e 0x20c4037806d00ce 0x26dc01e86f0800b) (w 0x2bec1498acf001a 0xbc6818c4b0f9a 0x1bc03680670062 0xb6441641019062)) (q (w 0x40600288670202 0x215a084c03d1305 0x2443d4410b8a1e 0x2b3c00282bf1062) (w 0x43608089770c8a 0x1441881090579 0x4260868627159e 0xbc0848c4b0f51))) (q (q (w 0x1415f88310062 0x1ea2084c1a9159e 0xafc418810900a6 0x20b2029cacf000a) (w 0x3440e8c4b059a 0xc40178053120a 0x14e56780051062 0xa34084c2570f51)) (q (w 0x20c4018802f00a6 0x14e5678005057e 0x197419381090521 0xc40178acf00a6) (w 0xafc418806f00da 0x56c3544005800a 0x218c29c8b0680a7 0xc4349868f10be)))) (q (q (q (w 0x3f400281010066 0x3f643d80059062 0x315a080c11b0d51 0x53408341098132) (w 0xb411f81ca820f 0x1a04431410d8062 0xadc0e6410f81fa 0x4345678087103a)) (q (w 0x218c018802d0352 0x19e406d411181fa 0x213a08bc0fd10c6 0xcc57d8cdd01a6) (w 0x3f4431800504de 0x47e0068afa8237 0x9b2092c90508f2 0x334c42d41298552))) (q (q (w 0xcc0188cd28257 0x348a09ac0fd10c6 0x218c087886b0002 0x4aa09bc5bd01fa) (w 0x218c01980310a7e 0x4435413b81fa 0x3f40868111159e 0x4466a78ce8821b)) (q (w 0x1a3c4338671105a 0x1ccc07e88631b12 0x2df43df87b30f8e 0x213a09fc0050326) (w 0xc1f18ac11bba 0xcc016802f02c6 0x21ac07e886300da 0x1dfc09f810a8287)))))) (q (q (q (q (q (w 0x21ac01980310a52 0x217c03783b30b76 0x12ac400410b826e 0x219c354863b0ad6) (w 0x182c07a80eb02b6 0x58c00182b5000a 0x3f4431802f005a 0x218c342810a827f)) (q (w 0xb74354410b81fa 0x3f434288628293 0x408b89768297 0x219a08bcacf01fa) (w 0x218c05d864d18ca 0x3f4567800112ee 0x19dc29183248177 0x25dc137806f0176))) (q (q (w 0x3f443180010c26 0x213c308806d09ae 0xf9408b8005159e 0xcc23384771742) (w 0x218c002826f00de 0x3f40d483b30762 0x19e408580da8177 0x2b3c000897710c6)) (q (w 0x5920a8c0fd0216 0xabc07a809717f6 0x207405d81510d06 0x1b4033802d005e) (w 0x44bb813710c6 0x3d607e810b159e 0x1e9c41a864d00bd 0x1b8417a82f70e2a)))) (q (q (q (w 0x53c070805b0dc6 0x1bc036806707e6 0x218c000861312ee 0x16e00280bd01fa) (w 0x213c02d868310a5 0x87c019802f14fe 0x1534000861312ee 0x210c024813710be)) (q (w 0x2b3c07a800d136e 0x19c037806d0216 0x213a02fc0fd10c6 0x11a422f800300b6) (w 0x344db80fd10c6 0x17c033806f00da 0x210c2a680f50092 0x2b3c09b885f043e))) (q (q (w 0x11b41cc405f8216 0xb400689b706b6 0x1bc03680670066 0x1aa07ac0fd10c6) (w 0x2b3c07a881d08f2 0x17c02880fd10c6 0x42c567800112ee 0x25da028c13701fa)) (q (w 0x3f443180010d06 0x17c34c883880bf 0x24a02fc0fd10c6 0x218c02888250566) (w 0xacc0e640f581fa 0xc401680fd10c6 0x49209bc8250217 0xcc0168ac508da))))) (q (q (q (q (w 0x49607e886300ce 0x3f4000808712ed 0x218c15b8092810f 0x21c40e809381fa) (w 0x209407a814f959e 0x50c3bf405180a2 0x3ac177886681eb 0x1430880fd10c6)) (q (w 0x29405386a9105a 0x11c405b843f109e 0xf3c1e980fd10c6 0x2fec04b415180a2) (w 0x29543548117055e 0x43c42f80bb043e 0x1442b288630276 0x2b3c0008977103a))) (q (q (w 0x11e41ca409781fa 0x3f44318033005a 0x2ee02883cd079e 0x216c53e813f10ad) (w 0xcc2de83f30286 0x21ac42180fd10c6 0x213c2638d230296 0x52c43583e308a2)) (q (w 0xec40368033005e 0x2ec42180970656 0x24c4128151120a 0x207407e88630006) (w 0x5ec5748420821f 0x215c41484a3069a 0x162c2c3858f10ce 0x45e09d80510aca)))) (q (q (q (w 0x128c6e980710841 0x2e8407a4071869a 0x100c08b885f0296 0x25c0878467109e) (w 0x54448280bb1086 0xcc40e8093104a 0x3f4431800504de 0x1e2049c0030762)) (q (w 0x1dfc3f781930e1a 0x2e8409d821901be 0xbb44168083104a 0x16442ca88671052) (w 0x1413780330062 0x35402880fd10c6 0xc1f9809306f6 0x2a2c04e882c80f3))) (q (q (w 0x166441285e3157a 0xb43298bc100e2 0x3441c85650062 0x215c1a685430b7a) (w 0x3434788388107 0x20c43380fd10c6 0x144001809300f2 0x3174154867280f3)) (q (w 0x5ec41984a3105a 0x209443388571052 0x4342c585870b1e 0x3441c807910be) (w 0x1442b280fd10c6 0x4aa03cc0930006 0xc408688250236 0x26dc04980d50066))))))) (q (q (q (q (q (q (w 0x19c037806d00f2 0x4da041c0fd10c6 0x1409a877f01a6 0xf4c1e780b7109e) (w 0x1b403c89b700a2 0x3f4431806700de 0x4ec02d40978126 0x2b3c043821f0092)) (q (w 0x20c42f809700b7 0x1e44db80b7109e 0x218c037806d00ce 0x1441e783d301fa) (w 0x210a03cc0930006 0xcc0168079072e 0x17c02883cd079e 0x1e628c837680a3))) (q (q (w 0x69a041c5290efd 0x18543bf40878a32 0x25e310877e8127 0x1dfa05bc3730efd) (w 0x2c3c3bf40bb8342 0x3d6374877e81bf 0x1dfa086c7090efd 0x1af43bf410f9662)) (q (w 0x46e533877e822f 0x18a2095cb490efd 0x48c3bf41378a32 0x4ee0c5877e8247) (w 0x1dfa09fc5190475 0x146400e41438372 0x4d609a877e803b 0x218a0a5c5ff0001)))) (q (q (q (w 0x169c1bf415181fa 0x1e943f28cb109ca 0xfcc41e88450046 0x4920acc05f0006) (w 0x3f400089770d02 0x1aa0adc05f02a2 0x10457d406b80be 0x1ac23184790f2a)) (q (w 0x1a3c34b89770022 0x8c0ad8acf0d0a 0x544002883d108a 0x1b44db805f0006) (w 0x32ea011c06700de 0x4d4286856514f6 0xcac6918bc10efa 0x18ec02f80030946))) (q (q (w 0x1a144bb868f0022 0x2b0409a406b82a2 0x56e02f8003026b 0x1e5423386171129) (w 0x25dc0358afb02b6 0xbc19586851a46 0x17c0a8806d0066 0x22c59680da80d7)) (q (w 0xb4c51289411636 0x10042aa812302b2 0x114422a83bb0982 0xc401784670072) (w 0x184c4bb80510066 0x2bec0a880fd0002 0x17c0018011001a 0xabc06d4031959e))))) (q (q (q (q (w 0x544016802f01e6 0x18405f80da8073 0x22c21181130f4e 0x128c567800d15f6) (w 0x186008805f0006 0xe431a817101b5 0xc43ca840300c2 0x19e434080111326)) (q (w 0x4006897715f6 0x28cc1b1806b159e 0x1b403389b70046 0x54402880fd00de) (w 0x16c3ca4023918a 0x353c1338afb19ba 0xba406d82d30d52 0x1413781510066))) (q (q (w 0xcac329805f0006 0x117c10440318046 0xbe0a88033005e 0x2b3c342813512ed) (w 0x54402f80030062 0xc6011802f0f2a 0x1a0401cc00112ed 0x54407e89931a46)) (q (w 0x3ac02d8afa80a3 0x14401880110d1e 0x184402f800302a2 0x14011802f0f2a) (w 0x1a040928ace800b 0x28cc02f89770d0a 0x2b12017c151000a 0x19c019802d0d2e)))) (q (q (q (w 0x5440028a3308da 0x4567805f0046 0x53a002c0fd005e 0x1408580050352) (w 0x178c2f380c4800b 0x150c1a6856b00e2 0x2431640238946 0x4cc03d402d890a)) (q (w 0x25da017c4db08d6 0x2f467240318d12 0x2ac0a28d0305ee 0x1e54122808b0d52) (w 0x2bec0068905007e 0x1ea2019c3430be6 0x241415f80330152 0xce57d8acf001a))) (q (q (w 0x353c242867d0ea5 0x25dc0188acf0066 0xce00280468063 0x166c0198081132d) (w 0xc6002803112ee 0xd144a080731411 0x338c35482d1000a 0x35fa019c00d005a)) (q (w 0xcc07687d105a2 0x140068905005a 0x446bf801e8067 0x1bc200fc2d30066) (w 0x1214006801f19c6 0x5242cd401f85c6 0xb8c2428091007a 0x265c309800d120a)))))) (q (q (q (q (q (w 0xf600f800112ee 0xc201fc45f1951 0x1aa425f814519da 0x34cc21d808b19c6) (w 0x194c1d78341076a 0x1e5405e82e3090a 0x265c0008613007e 0x3540068905003e)) (q (w 0x142408343068a 0x28cc06987768063 0x6c0d4803108da 0x184c01f87950ca6) (w 0x241400f89970002 0xd0c1a280d5001a 0x6e01e80050902 0x4431380010721))) (q (q (w 0xcc4cb401f8036 0x6e00d8011003e 0xed41db802f0405 0x52c32e8013075e) (w 0x14195801b15f6 0xbe22e844e803f 0xc6265812709cd 0x572019c0050f3d)) (q (w 0x141da403d800a 0x11e0028318807f 0xeba028c0050455 0x141a2405b800a) (w 0x18600283b680bf 0x8da033c0050681 0x1407a406b800a 0x1be002876c80db)))) (q (q (q (w 0x1ae2038c0051a65 0x140764073800a 0x160028ade8103 0x46a048c0451649) (w 0x29c430b846315fe 0x2ae22e80de8153 0x10ea036c16100d9 0x39c6af40c580ce)) (q (w 0x2bec00d8ace81a7 0x4e004801301b7 0x1c2026c04d1a55 0x172206fc40f08be) (w 0x1a3400940eb8fce 0x3372009c6790d1e 0x1a2400140ed816e 0x3d634c800281e7))) (q (q (w 0xa07ec67d0005 0x11ac001410b8d22 0x46e26d83e28007 0x12fa091c4db0979) (w 0x136c34d412589b6 0x4ce26d869e824f 0x212007c611001d 0x304c05940858ad6)) (q (w 0x4d6033843e8167 0x47a017c0b7005d 0x2b3a08fcacf0146 0x4567401f803e) (w 0x26e347809a828b 0x29aa0a5c73f0d85 0x1cfc3b5414f8e7e 0x19639f806482a3))))) (q (q (q (q (w 0x1b3a0acc73f0d95 0x1cfc35a415b8e7e 0x58639f877082bb 0x1ac201bc73f006d) (w 0x1cfc54441638e7e 0x5a639f8bf882cb 0x28ba0b5c73f1811 0x1cfc696416d8e7e)) (q (w 0x5c639f8c6a82df 0x1c5a0bdc73f143d 0x1cfc5ff41858e7e 0x63639f81c88317) (w 0x68a0a9c73f02a5 0x1cfc5e1419b8e7e 0x5e39f80168343 0x3c2020c73f0081))) (q (q (w 0x1d4402540f18e7e 0x25c207802e8097 0x2c2c3ef88e0805f 0x245488dc4812f) (w 0x338c05641a3848e 0x33602180cc834b 0x2b320d3c0091651 0x3e46d841818302)) (q (w 0x2740bf856b010a 0x196458640f98946 0x128c04e8db10bca 0x5f404c8af08357) (w 0xa6c0cf80d282fb 0x1f603e84e481a7 0x6241398c870105 0x1f603e84e68107)))) (q (q (q (w 0x139a0d6c1dd05e1 0x265a03ec07d02a6 0x49403d41538d1e 0x1ee030803f00b6) (w 0xc6c0238073009d 0x32443e7404f8536 0x49612d8d5f00e7 0xb6419a83131281)) (q (w 0x100c263810c8363 0x2a5c072817a821b 0x28ec6848bf719fa 0x15ac2a68a190f66) (w 0x18ec6938c7082f7 0x2c0c2f481088367 0x5ec2bd850b17ee 0x6e668485450f66))) (q (q (w 0x64c3388a3916f9 0x43e236810e8327 0x6ee0c48b7b033d 0x6120dcc56b0371) (w 0x67c027407f80fe 0x6f60978032809f 0x1fe2e5807f0b91 0x17220e1c045029d)) (q (w 0x17c21e41c989ba 0x5ce0fe81728397 0x53a0e6c4c5191d 0x73e13980cd0302) (w 0x20120e8c23905e1 0x374c32b85e701ae 0x35e1a6863b0ad6 0xc3c0b4816d1999)))))))) (q (q (q (q (q (q (w 0x128c32b416d8c16 0x756253857083a7 0xfe02d803f0245 0x9b4120843100f5) (w 0xaa407a803f082e 0x1ee39080da80b7 0x21f40118cb71101 0x221c34b8c331116)) (q (w 0x8c466288830566 0x29c43d582ed05e2 0x15ac32b87ff1012 0x128c15986971116) (w 0x221c34288910c76 0x21dc15981b50247 0x112c2df41b59102 0x220c20186971116))) (q (q (w 0x105c43b8123036a 0xb744a041238946 0x21b415981b59562 0x48c4388b3717f6) (w 0x15ac0d941238656 0x204c27f80b28367 0x62c4a7814d0e2a 0x29641318425078a)) (q (w 0x2aa41878c790f26 0x2f42dc8247002e 0x131c2018609001e 0x2a044ac4017813a) (w 0x3d407b89c88167 0x261c48782a9021e 0x1ed45298a3f100a 0x15ac2bd87bb0f72)))) (q (q (q (w 0x5d427b868f13c6 0x18ac4f040f7934a 0x12406c896501ee 0x5d40df81c1043e) (w 0x26040668181029e 0x1df2066c545017a 0x1941144005800a 0x3660f482f080cb)) (q (w 0x3de0fd81fd02cd 0x2ce25284c70165 0xbc2087c313027d 0x7ac178413f83de) (w 0x5d611882f0829f 0xbc20c0c1e705e1 0x144178405980b2 0x1ae03582f080a3))) (q (q (w 0x512098c13105e1 0x6fe4bb80f50c4e 0xe20ecc2d30f09 0x76e56780398c4e) (w 0x1ea0eecd47037d 0x6c57d41df8656 0xc1c4e38cde83c3 0x117c32184ab0c16)) (q (w 0x1c44bb80111a06 0x1aa42fc8afb028e 0x16c67482410e42 0x7744a0807b0552) (w 0x33a4567405b882e 0x1a3c0ef805b04b2 0x31044cf405b80f6 0x1a1403d40719586))))) (q (q (q (q (w 0x15bc57d405b80b6 0xb74436407b801a 0x241403d8ace83bf 0x1df203dc12900b6) (w 0x118c2898a3301ae 0x128c3ca86171952 0x1a3c4bb80110082 0x17c08f8d230d0a)) (q (w 0xcdc03386750686 0x7740568ce303c2 0x354137807b00b6 0x2a605489c88083) (w 0x1a3c5fd81490021 0x4206bc04100f6 0x2b3c01c867903b2 0x28e03d80a301ae))) (q (q (w 0x2204447811f03bd 0x2b3c01c86790146 0x10403d805b01ae 0x2b201cc24f1ab2) (w 0xabc154807b023e 0x692020c05b0072 0x1ec01c8041055e 0xacc462403980b6)) (q (w 0x1a0434b81da8083 0x1ee176848480b7 0x1df2051c2ef1271 0x6e2003c997000e) (w 0x96c03640ad82fe 0xad431b405180a2 0x103c055406d8126 0x35e0a580e08157)))) (q (q (q (w 0x172c0f881f302cd 0xa6c0ab40f781ee 0x53467c80e2823f 0x12ac6e5843e8253) (w 0x195c1a38149892e 0x1f943d98a3b00ee 0x13cc2b5863b1976 0x13843ab8cbc80ef)) (q (w 0x7342e483b906da 0xc428e8669171a 0x29c438a87ab0366 0x201c40480290f7a) (w 0x52432b8d1d0ffe 0x181c31d83470672 0x14c4279856b0b4a 0x72432b407780ee))) (q (q (w 0x29c440287e70cd2 0x1dc28187b10f6a 0x18ec2b584f30a62 0x1df203bc5a50c0e) (w 0x29402f806100ae 0xe424282ef0d52 0x18602d899280af 0x25dc03b809314e5)) (q (w 0x194c02d8133056a 0xbb4035405780ae 0x15c4c940778362 0x15e07a890500b6) (w 0x76a03fc12d00fd 0x1a3c008871100ae 0x25dc3138001159e 0x26c456089e280af)))))) (q (q (q (q (w 0x4cc233806c814b 0x4ca096c1bf00b6 0x1b60df806d00b6 0x131c4ac8d8300f9) (w 0x35454c88e70062 0x4b403680090002 0x128c01c84850c4e 0x1ffc53887890046)) (q (w 0x20243d588050226 0x15ac02b863b03a6 0x25dc0df80050022 0x5cc1fc818480db) (w 0x2e3405785cb0996 0x60c33881f716ae 0x1b427985310b4a 0x1ef453887b50e2a))) (q (q (w 0x74c3ff8805100e 0x6fc008863b0ad6 0x401c84850012 0x1402b89770c4e) (w 0x15e0f985ca800b 0x189c00087f90009 0x1602d899312ee 0x182c47e406d9a8e)) (q (w 0x964016407d8012 0x265c6a58004815f 0x96424282e3015e 0x163428004825b) (w 0x265c002812d159d 0x7c4bb40af815e 0xa2c05d81bc803f 0x2f449540bb8512)))) (q (q (w 0x12cc354412d9392 0x26bc2a489f68267 0x222a0a4cd9500b6 0x7020a5c8870a8a) (w 0x20ba0abc0250052 0x5ce0138029034e 0x265a07ec0fd12ed 0x2bc016805f18ee)) (q (w 0x97416687531282 0x7843a9832b003e 0x265402d8990803f 0x223402d888a805b) (w 0x218402d885c815f 0x307 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,119311307055200),(2,16711688345),(3,136354743705641),(4,974901),(5,9297920205607601184797),(6,5704785945),(7,4685909891718998056985),(8,2064508),(9,16980582453),(10,119989614136321549866778630),(11,172882219790040758009811963820598228099078),(13,532505),(14,4990002658266001409790081838022759),(15,532533),(16,34155881083312061513179161),(17,4612194980717128228937),(22,8053981251),(23,999917329072070758),(24,945892580172179116144766713887),(25,11678236816),(26,812144282852926812738623709252),(27,1769972933713297474),(28,2039989),(29,6004321182859828938082193601011720),(30,106115691405456),(31,138553297895521),(32,136902151184424),(35,106115691372688),(37,207996898847158481117142654980),(38,7748573753404834224698339352584212),(39,7416460417374965014630),(40,7121285486197787639852),(41,106113677860892),(42,60453080175277038141374608),(43,111225344864161882050125871),(44,86321394720812),(45,2040049),(46,940942028867007175288410570788),(47,211),(48,2039920),(50,277317913421027124641863434246),(51,197),(52,9298280510620221227080),(53,106114751643692),(54,16711360608),(55,64986884076261718724296848),(56,279803768724151291762180300820),(57,611599810283320597202035064984),(58,13577744952702140252264),(59,58337460022471686137815093),(60,13423403111),(61,12080619565),(62,100067638763639),(63,4103490942438558622028087761364929183310217222),(64,14765695124),(65,6937173379574646363809607282253863),(66,129359674893746038485884964),(67,100067035111527),(68,37783433354953238615048212),(70,9298019303495060914296),(72,99135754568056224639819793),(73,16712130662),(75,279803768023161510011229995033),(77,1139547609149997109),(79,92919000629276),(80,3726656680787848871941),(81,1135007165279805469),(82,623986464710450696023807156321),(84,4605442839962828625444056516183480568413601876),(85,968391031363125350),(86,4650124622541161117714914776411208050513485830),(87,83570937692184),(89,38386973832974676332380189),(91,118210990497894),(93,609123930094064865860432035942),(95,99516071190556),(96,12544614731965908295762),(97,107598567396306943423619108),(98,118761551708308),(99,33249445000048515221987369),(100,138550545711169),(101,84628386433217749590450201),(102,402929881575443242748294981825814988005399),(103,124826276857168573565165590),(104,117658348617879),(105,869297544702009446),(107,46524440299866092525081645345975435268),(108,96768432898092),(109,1573016),(111,136903963369685),(114,1711436585126076507),(115,16577388646),(116,4605644272167958963723432663503527904781844484),(117,15495773989154304360528),(118,75263565330339594996220006),(119,1121514518205702313),(120,32519671564290554878401720823532250727829821587462),(121,17114341472),(122,16711688288),(123,911217564834510622683205902383),(124,309519165702428380784952156185),(125,111225344855152483302187025),(126,16979574880),(128,990879889287708700),(129,119857371897885),(131,106395802739669487302393873),(132,11363649242107861999621),(133,16980516960),(134,1022612826073652896719289638997),(135,619044375701881923893363802215),(136,136902151151674),(137,3449173),(139,130856313757798),(141,1144036915529629793),(143,75264709028467767009157222),(145,5050797887247154353291345630240792),(146,58337681401428164979507352),(147,1144052860462170209),(148,7464620014721953898227416669782033),(149,968384433085554790),(150,7896161326729886113815),(152,532372554574101435022629404716),(153,121510733455388),(154,120960776315028),(155,94019519832167),(157,100617327812710),(159,129754184384556),(161,1121496924341739622),(162,12885942392),(164,1026930674257174569),(165,8855464059665555726360),(167,129754184630316),(168,1783483732595408962),(169,16980123768),(171,1333122667058069511),(172,1765436344710070278),(173,1805968741356404742),(174,1841997538375368710),(176,1837526928123854914),(177,1806001730732261442),(178,262470491963644309505084358662),(179,1396149973036736550),(180,14462819345579271913478),(181,51509978324425546537373823031492870148),(182,421971237815191811144269818851914223239172),(183,7951650389209365051915210374381574),(184,172884213875435734259517426033762584698886),(185,170436516552711),(186,106114751733804),(188,9187446939737444778055),(189,567611759503721874787141960905917011795974),(190,11363442076524398977029),(192,97318255829036),(193,8053981191),(195,32154452271064085514196671098464081357266514739206),(197,462835196582496216241012422513626070589446),(198,32702359268957250212457692545293912996525304233988),(200,810740300292562984),(201,314474553079777633935093571625),(203,18740379584583234373206036),(204,37782510914142569163333649),(205,30529029805961730265759748),(207,100616656707686),(208,277330608654923735874344075280),(209,257522055577684927996519170056),(211,1396146124611698710),(213,37782916796572979628900377),(214,102816082649132),(215,38387896287255459245973545),(218,101167217483805),(219,279807698323495990643430916169),(221,886420382720331309042683936869),(225,1480779325776184884436501228756996),(227,66528037609527),(229,120960574849172),(230,14093884494345342296155),(231,3300664114294393121133774712814990047507062807),(232,132504104607788),(233,14020088513050138386517),(234,14020088513050473930829),(235,562195986370959680856852267883732960378914),(240,1245249),(241,2695449),(251,13208400238713586335751),(257,14228119617),(265,21103786607843360405955800021114101766),(282,153933305774087),(295,12349513782),(323,855785096552431766),(331,12282405017),(344,117110136283164),(353,104466155389082),(363,12482682909),(388,14093884494345543311407),(389,14093884494344469569567),(399,9076640358562769789097),(400,15384998935372285378580),(411,67),(417,199),(440,179227241136199),(488,125357748953229),(576,1490998),(578,1474612),(581,9076793500193768792262),(612,108203030288100962167349295),(665,8121016421),(668,8121098343),(675,66528373153833),(679,1026930674324283433),(687,89464680070535919931039782),(699,1135023666812846133),(708,1261096408027676692),(775,8120999977),(824,107599010140683813456879657),(826,7),(851,14499438098204019703812),(852,1277980),(861,12483272757),(864,3547417),(870,14757800630218742456338),(874,15385134061506068627506),(880,3449113),(883,309521886228262389717431394345),(885,1040505),(891,3481959),(894,519972560624373217060128007931353023217730),(902,3547433),(903,3219755),(906,3481969),(939,3252551),(944,3514697),(947,285879952189649324631225289022997450960780896705519622),(958,1867876),(963,99517144965148),(964,3383639),(970,1753174),(974,1481701871268823048),(981,3514721),(985,3416421),(986,3449189),(990,3383655),(1000,139103053717532),(1001,5679763009678207904344244589051912),(1016,15237560108916392214578),(1020,16980582464),(1022,10957874945921974403120),(1049,3726625148993387438105),(1122,1376296),(1136,99136086609449551411879961),(1154,1736788),(1170,15301812265),(1183,12953510069),(1184,1523770),(1206,16911966237),(1211,2080894),(1219,11363649243207575085076),(1225,1966192),(1227,2031736),(1246,84628386370166254490329113),(1257,15348200029416862588960),(1298,3416405),(1301,3481957),(1305,1638472),(1306,3383607),(1309,3416445),(1321,3547445),(1336,3383679),(1349,37783433354953238614933524),(1355,13134590746069945851940),(1357,15385071003414905503780),(1369,2292162365120612586711660286345224),(1383,1572928),(1400,1387138925356941332),(1405,1245208),(1420,9076667381809868628118),(1430,12550840468),(1439,66528373252197),(1442,14093884498194169839678),(1450,1491065),(1451,14093884496544566927454),(1459,7932955736791659724959),(1460,1121502422638190758),(1463,1387163114612752404),(1470,13208440776058035019814),(1478,14093884496544566927422),(1486,14093884494345342271571),(1526,16980123774),(1531,13134568226422339739683),(1561,136903627710648),(1567,14093884496544365551703),(1570,2576168112700828914875934930878544),(1575,68916889258322026468835528),(1576,2941239),(1593,14093884498194169970782),(1602,2576145827663652890332513010057222),(1624,12987016787982039982112),(1627,136903627808952),(1629,111225861386506744732852297),(1631,1121531561441304760),(1645,75263565330344543872532632),(1656,1121517267924459668),(1667,881516070650823149021578166292),(1668,11363649242107258019859),(1677,108203214796077944535818278),(1687,13134644792563942072356),(1693,9076626847213796245663),(1728,10330613552982870114321),(1729,14093884496544902397999),(1761,990879888884989980),(1765,117108257234972),(1767,250080512621206049824081870856),(1776,123615100264523036400721926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6164d7805b1359 0x69646c82d3117d 0x265a0a4c54f0291 0x6402541b18072) (w 0x12e18981248033 0x20a05dc0e70175 0x3e4056408384ea 0x4962f3818c815b)) (q (w 0x25da0c6c68512ed 0x1a1c4bb41b38cf6 0x3ce07989768373 0x49a08dc65d0235) (w 0x45435441278cba 0x3fe07f86a8822b 0x1aa20afc15f0d51 0x554354405980b2))) (q (q (w 0x47608e86a882ab 0x46a08cc1190d51 0x4e622a811b8272 0x32c2067c0cf0db9) (w 0x1ecc3d38a970426 0x1c436f86e10952 0x2540a389bd1566 0x1c6024817f0a8a)) (q (w 0x131c0078083034d 0x20e3c48a35017a 0x20c222859d1739 0x1e2400480bd098e) (w 0x1fc5c6408394e2 0x29c438a84c916ae 0x16943ff88070f7a 0x1c3c0eb803680ff)))) (q (q (q (w 0x346c11281950e32 0x2451a87bd01ee 0x3de29885cb09e6 0x140c130801901c5) (w 0x3dc36e87b11a5e 0x13cc2e483f909c6 0x39416c853105da 0x662b5865703aa)) (q (w 0x3de08e81810585 0x2ae055811b005d 0xc053805f0189 0x29e0d884848007) (w 0x24e2062c5411325 0x924123895701a6 0x46e2c4833481a7 0x96c0ce8073063d))) (q (q (w 0x656158826c80e7 0x3da0cec15f0065 0xa6c19a40f781fe 0x45406c41a782ea) (w 0x1ac01981ad0586 0xce0af8155007a 0xb0c0c0803f0239 0x14c19a806b01fe)) (q (w 0x16401f8dc281b3 0x4640998104807f 0x7c56740ff9b86 0x1b60368996820b) (w 0x2b3c08ac01f0909 0x2fe05f8b2c8233 0x69208ec92500d9 0x4743298191017e))))) (q (q (q (q (w 0x3f400840bf959e 0x25b205fc0db017e 0x2fe56780bf01fa 0x3f617487870229) (w 0x3f400587870191 0x2b3c482800d15f6 0x1844cb400b817e 0x340368afa817f)) (q (w 0x326155824e80db 0x241403681c70901 0x42c4c98acf0efa 0xa5c08a400b8016) (w 0x24140068afb0016 0x2bec08c8003159e 0x265a001cacf0036 0x3cc001400b831a))) (q (q (w 0x3608182c28007 0xa1a036c0c50ef9 0x16c49a40c581a2 0x7c05340d1926e) (w 0x2b3c3be860f003f 0x16c4ef40f3918a 0x21c02a410393c2 0x15609f814f00b2)) (q (w 0x2bea00fc01f159d 0x4456780f301fa 0x7a00dcacf0036 0x45200fc77d038e) (w 0x3cc00f81e10192 0x6cc4c9401f959e 0x4d200dc01b003e 0x14cc3be401f88de)))) (q (q (q (w 0x144cb4087817e 0x21e04385390193 0x6a079cbed0035 0x5540ce400b8016) (w 0x282c02d8a0681fb 0x3ce07980108217 0x238208ac06d0c61 0x2f43b089e302f2)) (q (w 0x1df44c38dcf0e4a 0x46644789b10092 0x17651d87b300b9 0x2b208ec29f132d) (w 0x294c02e8173094e 0x1f8c3f787e5146a 0x4d62b5854502fe 0x4fe004862d0015))) (q (q (w 0x2f405a815b0d99 0x2d607180dd008a 0x30209fc13f0909 0x177432b88050226) (w 0x2312060c62f0bb2 0x128c0604113854e 0x3040ca89048183 0x6e403689930ad6)) (q (w 0x4fc089800b0efa 0x6d4001801b01e6 0x6c09f80f30226 0x4cc24981008007) (w 0xc307800a8037 0xa7c65f40038efa 0xa036c0930017 0x3ce05f80c18dd6)))))) (q (q (q (q (q (w 0x6e055801b005d 0x2b3a039c07301f9 0x4ac46c40ab8192 0x1fe204dc09b1272) (w 0x4400180fd8002 0x4445674101932e 0x40403d800105b6 0x26c2000c9970006)) (q (w 0x1ee3be85430026 0x3cc00085bd0229 0xc10180aa8003 0x3ce0e681648157) (w 0x28943d9818b1a0d 0x2064408810194a6 0x78c1c54111813a 0x80c3fc411381c6))) (q (q (w 0x30cc4f141158006 0x1df400bc0170267 0xc4cc88650566 0x4fe4d88039090a) (w 0x190c1598c3f0265 0x5dc09241338006 0x106429880a10642 0x44436a86f706a6)) (q (w 0x9240998811102a 0x14c427980090c86 0x266443285a50efa 0x2864d8809d0006) (w 0x2c640d3812f0339 0x2844a0808d063e 0xacc09f89390c32 0x2860008039090a)))) (q (q (q (w 0xdec000826f00a9 0xc2d281b70aca 0x44a02ac3f30efa 0x3ca089c045029a) (w 0x924088830b0612 0x3ce00480030efa 0x96c0d3815f00dd 0x3cc4a0808d063e)) (q (w 0x185c02a89390226 0x6dc052856d0ace 0x2841bd834d07e6 0x14c456782b302ea) (w 0x266443285a50efa 0x1214447809d0006 0x1a202ac0010072 0x1540a380b30042))) (q (q (w 0x1df408a89d5111e 0x80c56782b30156 0xe4242800300c2 0x34ec0624021932e) (w 0x67c027c04f0276 0x24c00989390136 0x21943be80170566 0x4c44789d51332)) (q (w 0x80c56782b30042 0xc01c80ab090a 0x1d7200bc99700c2 0xd404e87650202) (w 0x26c403d834d07e6 0x275444780d3002e 0x8400988651332 0xe403082b3090a))))) (q (q (q (q (w 0x43be8175132e 0x2ac0018203159e 0x1340c34017918a 0xc8436f87a51022) (w 0x86251863b0332 0x321407880570cd5 0x101c11a804d0252 0x13fc19c8353080a)) (q (w 0x29c436087b50e2a 0x201c0d58a8b0112 0x2743ff880b100a 0xc31d812303a6) (w 0xd6004877d0ad6 0x1fc461f84010151 0x1fc00c87e314e2 0x80c27985310b4a))) (q (q (w 0x243be856b0c76 0xc000897d1092 0x1364d1824700c2 0x20c17a86dd0235) (w 0xc09689c9001e 0x4f406b405584de 0x1b743d18335020e 0x26417a830f061a)) (q (w 0x15400784c70106 0x134619812d1392 0x220415981751346 0x2b3c00b8485006a) (w 0x401c80ab0406 0x9bc4cb80610006 0x34bc13080b4809b 0x1b043d984df0992)))) (q (q (q (w 0x39426587bd0fe2 0x1f8c3f787e50cae 0x169465d807f188a 0xc31d800109e6) (w 0x150c12380090ad6 0x70a02bc3f30efa 0x374071830d02ee 0x1b04335810915e2)) (q (w 0x1f8c3f78a7114a6 0x18ec62285c909be 0x91c004856b0006 0x1a61f9877d0a86) (w 0x1140a6879d0121 0x50405c8196808b 0xdc4022816902ba 0x16840b080370eaa))) (q (q (w 0x15422080690b52 0x5c4253849b0a86 0x21243be800312fa 0x1f941308a9a808b) (w 0x3a202ac56b0b92 0x5428287b10106 0x66c02a85a102a2 0x129c0228099011e)) (q (w 0xfcc02b81710936 0x5d431d804d0a86 0x21243be856b0566 0x121401a888112fa) (w 0x2ac1018acf002e 0x18400180010072 0x12c2bb4015932e 0x30fc40a86f70376))))))) (q (q (q (q (q (q (w 0x14c42d280ef1392 0xacc001863b0ca6 0xd44d180090efa 0x67c095804e808b) (w 0xd415989a3008a 0x6ec02540458c32 0x32ec3f185770f7a 0x15ac00186530b4a)) (q (w 0x50c3be85430012 0xd400a892b008a 0xe403082b3090a 0x2b3c0008175132e) (w 0x5c05580030406 0x5600186eb118a 0x122c00bc139089d 0x1160608996806b))) (q (q (w 0x3040a2404b81ea 0x1d9a025c0030096 0x31c53887e70056 0xae2d287b10f6a) (w 0x1aa026c0c10361 0x30c131404f81ee 0x202c4028a530f6a 0x18ec3be856b0cae)) (q (w 0x5402540558006 0xd4c5454069882e 0xc31d877d0aea 0x1c001406b8096) (w 0x1544c9400780d2 0x36401e803f0116 0x128c32982d91282 0x12140bf805b0096)))) (q (q (q (w 0x1df403480010072 0x1c5678053056a 0xf600184170406 0x2dc2ce80750725) (w 0x4344418463022e 0x1f943da86710126 0x1741a387ff100a 0x15ac373887d03a6)) (q (w 0xf4057814b0046 0x128c001863b05de 0x5fc02d86270096 0x1a40038039090a) (w 0x63c0b340238efa 0xc4c098403d82d2 0xf4068829f04b6 0xdc0d084ed027a))) (q (q (w 0x360c26384c513be 0x1cac3d288110042 0xb40c1806b0ad2 0x6640d589410642) (w 0xb6407c809d1066 0x1214004817f0046 0x189c02d8acf0072 0x18ec2518069000e)) (q (w 0x80c02580010efa 0x1212003c003082e 0x1c0084021927e 0x80c56789970d1e) (w 0xea003c003082e 0x1bec0ac80430442 0x105c2a380148047 0x1c2ff877d0096))))) (q (q (q (q (w 0xd1c37340078006 0x103c678843b092e 0x1c482401588be 0x2d540648afa805b) (w 0x372c3e8801e8073 0x7c1e881ca803f 0x1f440298dcb1b86 0xc6c02c80fe803f)) (q (w 0x49c0e88335008e 0xa746e58051000a 0x4025800300a6 0xe601c802d15f6) (w 0xe457d801f0059 0x73a00fcafb010e 0x1ed40b5816d17ee 0x264402872b0e0a))) (q (q (w 0x15432b805d011e 0x15140bf856b0c16 0x18ec12381af0efa 0x2a5c01b40398006) (w 0x1c8c5388a2b02de 0x12c001877d0e3a 0x1743828156806f 0x15142b5817f0072)) (q (w 0x28d40b940398efa 0xc31d871d006e 0x5b413980cc806f 0x2b4395870502d6) (w 0x18ec12381af0012 0x12c01c84a70006 0xee3be8d0902fa 0x9c01280290345)))) (q (q (q (w 0x261c04580150076 0xe424d84a7006e 0x5fc31d8247035e 0x15ac2a2813501f6) (w 0x120402580030efa 0xb44cb8061003e 0x64c0304015814e 0x12044cb80030efa)) (q (w 0x560088015014e 0x6c65b82b3118d 0x32fa00dc04b0006 0x6c46689a50566) (w 0x28d40b981710106 0x20424b86570ffe 0x7c02580030c76 0x6e049877d0ad6))) (q (q (w 0x24c21880410c6d 0x13c0208334804b 0x12c001800f05ea 0x37c3ca400f8002) (w 0x7c00d8025001e 0x265c35d80010066 0xb400a81b1090a 0x98406e400f817e)) (q (w 0x2d5c697827309be 0x1b043d98b7d171a 0x1fbc3f287bd14e2 0x1fc32b80190fc6) (w 0x18ec003800100ae 0x14c42b584f30096 0x6600185a50efa 0x640b98c5103ed)))))) (q (q (q (q (q (w 0x2fc3be84f30a62 0x121403e832b001e 0xc00f80150362 0x3e06080110902) (w 0xa6c1898073034d 0x66010800e802b 0x35400080151281 0x6400782d9118a)) (q (w 0x1df42a38015803e 0x6600880030bfe 0x1304263802f0205 0x1c482804b0006) (w 0x241400589968037 0x5400c80070292 0x1f4a005c00f01ce 0x1d9452986c11a12))) (q (q (w 0xdc40c280490712 0x132c26e84df0036 0x12c001877d098e 0x14146f08b6e8037) (w 0x204452987b317ee 0x1d5c00d86fd1032 0x58c0b081510db6 0x1df40bf80090006)) (q (w 0x1b44cb401b8306 0x3840a080648043 0x62414880b11b02 0x1240e281c103e2) (w 0x1b043868021030a 0x6c27a85050f76 0xb644a0825b0626 0x9bc19581830caa)))) (q (q (q (w 0x126c07380030c76 0x7c005804b094e 0x3c0d8848502fe 0x1df400a80190002) (w 0x26bc10980968003 0x6e025800310c2 0x2ea012c7fd0abd 0x83c19a802782be)) (q (w 0xa7c5b48189004a 0x131c26e83710036 0x96c2b5817f0016 0xc16c89410626) (w 0x643be8015003e 0x126c0a88757001e 0x274a00dc04b094e 0x1df40bf804b02f6))) (q (q (w 0xa7c0138076804b 0x4840a08025135e 0x2d146c1831100c6 0x58c39e80210036) (w 0x126c31d826f0656 0xc4c12d8009094e 0xc00082d91282 0x121400a801f0096)) (q (w 0x6e00780190362 0x31cc3da84dd01d5 0xc00d85a1152e 0x5fc004800b0096) (w 0x5400c81b1090a 0x6e3be80010ad6 0x294c38681570159 0x400d88191022))))) (q (q (q (q (w 0x1df40d8848502fe 0x129c00a8019003e 0x6016800b0096 0x16a435380310045) (w 0x1ed40ab876717ee 0x201438287e51022 0x1743d5808f0132 0x151404280550cae)) (q (w 0x5fc16c80bf0ad6 0xcac0d884850012 0x64007826f003e 0x12c001863b0efa) (w 0x2fa000c001002a 0xb6401540098032 0x1214004856b0ce2 0x3c137832b0362))) (q (q (w 0xc303863b0032 0x1df400a80010a6e 0x186408f40018022 0x2cfc34989928013) (w 0xc2ff877d0002 0x619b800102a6 0x2312005c0d501b6 0x2c57d8105013e)) (q (w 0x17fc3be85470002 0x400181450006 0x1b72005c2ef0003 0x32dc4f180cb0106) (w 0x402588d90566 0x223c00180c1028a 0x51402280050026 0x13424280030016)))) (q (q (q (w 0x3b44f1400f8182 0x4644c3871d0106 0x1df4085888f012a 0x51400280010096) (w 0x11434780030182 0x12140a2800b001e 0x3e001804d0182 0x24dc00080130145)) (q (w 0x134242800f0182 0x32c05e80ce801f 0xc0258001098e 0x17c66d87948023) (w 0x18457d83430022 0xc0608145000a 0x3c0268485008a 0x3e00389050902))) (q (q (w 0x5144cb80091189 0x313a004c0030182 0x103c01a80170762 0x32fc03c80a508be) (w 0x46030804b0006 0x4e00180c101f9 0x2400982ef0021 0x44cb811d0c32)) (q (w 0xc0a281b1090a 0xb5c00040098182 0x4606081b1090a 0x28cc4c9867500e1) (w 0x16c002806d15f6 0x4025877d008a 0xc0a281b1090a 0x5600780090182)))))))) (q (q (w 0x2d9c09b86510019 0x23412d8b69021e 0x3040a2829f0002 0x416b86190006) (w 0x72000c00b0352 0x2c0008011011a 0x240d481b1090a 0x186414f8005002a)) (w 0x11400180c1028a 0x24140228013001e 0x19c2898337000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1158 71),Z4160,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2064,(R u57 Z3001 57)⟩,⟨⟨Z360,Z3951,Z360,Z360⟩,Z1369,(R u37 Z2285 37),(R u128 Z3295 128)⟩,⟨⟨Z635,Z4019,Z635,Z635⟩,Z1563,Z2560,Z3506⟩,⟨⟨Z880,Z4087,Z880,Z880⟩,Z1831,Z2786,Z3707⟩⟩,⟨⟨⟨Z61,Z3898,Z61,Z61⟩,Z1201,(R (R Z2138 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z460,Z3967,Z460,Z460⟩,Z1428,Z2340,(R u128 Z3315 128)⟩,⟨⟨Z705,Z4035,Z705,Z705⟩,Z1591,Z2618,Z3566⟩,⟨⟨Z961,Z4103,Z961,Z961⟩,(R u37 Z1874 37),Z2808,Z3757⟩⟩,⟨⟨⟨Z157,Z3915,Z157,Z157⟩,Z1227,Z2170,(R u57 Z3117 57)⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,Z1473,Z2382,Z3339⟩,⟨⟨Z765,Z4052,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),Z2658,Z3614⟩,⟨⟨(R Z994 u28 28),Z4122,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1908 37),Z2863,Z3787⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3933,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1305 30),Z2255,Z3228⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4001,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u30 Z1512 30),Z2444,Z3434⟩,⟨⟨Z801,Z4068,Z801,Z801⟩,Z1755,(R u101 Z2729 101),Z3656⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4144,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),Z4164,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1389,(R u101 Z2304 101),(R u128 Z3300 128)⟩,⟨⟨(R u30 Z664 30),Z4023,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1568,(R Z2566 u58 58),Z3512⟩,⟨⟨Z917,Z4091,Z917,Z917⟩,(R Z1843 u44 44),Z2792,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1206,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z485,Z3972,Z485,Z485⟩,Z1433,Z2344,Z3320⟩,⟨⟨(R u7 Z722 7),Z4039,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1604,(R (R Z2643 u113 113) u116 116),Z3572⟩,⟨⟨Z970,Z4108,Z970,Z970⟩,(R u37 Z1883 37),Z2815,Z3761⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R u57 Z1242 57),(R Z2195 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z525,Z3988,Z525,Z525⟩,(R Z1497 u94 94),Z2389,Z3382⟩,⟨⟨Z774,Z4056,Z774,Z774⟩,Z1723,Z2663,Z3618⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4132,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u37 Z1913 37),(R Z2880 u64 64),Z3794⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3937,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1338 u82 82) u122 122),Z2261,(R Z3232 u64 64)⟩,⟨⟨Z588,Z4005,Z588,Z588⟩,(R u30 Z1516 30),(R Z2459 u64 64),Z3443⟩,⟨⟨(R u1 Z817 1),Z4073,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1765,Z2758,Z3663⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z4148,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2022,(R u57 Z2927 57),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3882,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1187,(R u121 Z2096 121),(R u57 Z3015 57)⟩,⟨⟨Z444,Z3959,Z444,Z444⟩,Z1393,(R u101 Z2313 101),(R u128 Z3304 128)⟩,⟨⟨Z674,Z4027,Z674,Z674⟩,Z1574,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3524⟩,⟨⟨Z924,Z4095,Z924,Z924⟩,Z1853,Z2796,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1219,Z2156,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z493,Z3976,Z493,Z493⟩,Z1437,Z2361,Z3324⟩,⟨⟨(R u71 Z742 71),Z4044,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1631 u28 28) u64 64),Z2648,Z3578⟩,⟨⟨Z976,Z4112,Z976,Z976⟩,(R u101 Z1891 101),Z2829,Z3775⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,(R u57 Z1250 57),Z2218,(R u121 Z3150 121)⟩,⟨⟨(R Z541 u73 73),Z3993,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1503 30),Z2404,Z3388⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,Z1728,Z2668,Z3633⟩,⟨⟨(R (R Z1022 u82 82) u116 116),Z4136,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u101 Z1938 101),(R Z2885 u64 64),Z3810⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3942,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1355,Z2265,(R Z3236 u64 64)⟩,⟨⟨Z595,Z4011,Z595,Z595⟩,(R u30 Z1520 30),Z2483,Z3454⟩,⟨⟨Z833,Z4077,Z833,Z833⟩,Z1791,Z2767,Z3670⟩,⟨⟨(R u7 Z1135 7),Z4152,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2027,(R u121 Z2937 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,Z2122,(R u121 Z3029 121)⟩,⟨⟨Z454,Z3963,Z454,Z454⟩,Z1424,Z2330,(R u128 Z3309 128)⟩,⟨⟨(R Z699 u94 94),Z4031,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1584,Z2594,Z3546⟩,⟨⟨Z940,Z4099,Z940,Z940⟩,(R Z1868 u116 116),Z2801,Z3733⟩⟩,⟨⟨⟨Z153,Z3910,Z153,Z153⟩,Z1223,(R Z2166 u122 122),Z3105⟩,⟨⟨Z499,Z3980,Z499,Z499⟩,Z1441,Z2374,Z3333⟩,⟨⟨(R u71 Z749 71),Z4048,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2652,Z3602⟩,⟨⟨Z986,Z4116,Z986,Z986⟩,(R u101 Z1901 101),Z2855,Z3782⟩⟩,⟨⟨⟨Z287,Z3929,Z287,Z287⟩,(R u121 Z1268 121),Z2222,(R u128 Z3198 128)⟩,⟨⟨Z548,Z3997,Z548,Z548⟩,(R u30 Z1507 30),Z2432,Z3425⟩,⟨⟨Z795,Z4064,Z795,Z795⟩,Z1735,(R u37 Z2710 37),Z3651⟩,⟨⟨(R Z1046 u5 5),Z4140,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),Z3820⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3946,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1363 u28 28),Z2269,(R u128 Z3291 128)⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,Z1557,(R u57 Z2503 57),Z3488⟩,⟨⟨Z875,Z4083,Z875,Z875⟩,Z1817,Z2777,Z3692⟩,⟨⟨(R u7 Z1146 7),Z4156,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2031,(R u121 Z2944 121),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),Z4161,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1372,(R u37 Z2291 37),(R u128 Z3296 128)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4020,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1564,(R Z2562 u58 58),Z3508⟩,⟨⟨Z882,Z4088,Z882,Z882⟩,(R Z1839 u44 44),Z2788,Z3708⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,Z1202,(R (R Z2140 u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨Z478,Z3968,Z478,Z478⟩,Z1429,Z2341,Z3317⟩,⟨⟨(R u7 Z710 7),Z4036,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1592,Z2619,Z3568⟩,⟨⟨(R Z964 u81 81),Z4105,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 Z1875 37),Z2810,Z3758⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,Z1233,(R Z2191 u44 44),(R u57 Z3118 57)⟩,⟨⟨Z514,Z3985,Z514,Z514⟩,(R Z1494 u94 94),Z2383,Z3351⟩,⟨⟨Z768,Z4053,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),Z2659,Z3615⟩,⟨⟨(R Z995 u28 28),Z4124,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1909 37),Z2866,Z3789⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3934,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1312 u28 28) u58 58),Z2257,Z3229⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4002,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 Z1513 30),Z2450,Z3436⟩,⟨⟨Z803,Z4070,Z803,Z803⟩,(R Z1760 u66 66),(R u101 Z2736 101),Z3658⟩,⟨⟨Z1076,Z4145,Z1076,Z1076⟩,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1174 71),Z4165,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨⟨Z440,Z3956,Z440,Z440⟩,Z1390,(R u101 Z2307 101),(R u128 Z3301 128)⟩,⟨⟨(R u30 Z668 30),Z4024,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1569,(R Z2567 u58 58),Z3514⟩,⟨⟨Z919,Z4092,Z919,Z919⟩,(R Z1844 u44 44),Z2793,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2145,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3973,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1434,Z2345,Z3321⟩,⟨⟨(R u7 Z723 7),Z4041,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1606,(R (R Z2644 u113 113) u116 116),Z3574⟩,⟨⟨Z971,Z4109,Z971,Z971⟩,(R u37 Z1885 37),Z2817,Z3762⟩⟩,⟨⟨⟨Z164,Z3922,Z164,Z164⟩,(R u57 Z1244 57),Z2198,(R u121 Z3138 121)⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,(R Z1498 u94 94),Z2392,Z3384⟩,⟨⟨Z775,Z4057,Z775,Z775⟩,Z1724,Z2665,Z3619⟩,⟨⟨(R (R Z1019 u82 82) u116 116),Z4133,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u101 Z1932 101),(R Z2881 u64 64),Z3795⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3938,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2262,(R Z3233 u64 64)⟩,⟨⟨Z591,Z4008,Z591,Z591⟩,(R u30 Z1517 30),(R (R Z2460 u44 44) u64 64),Z3445⟩,⟨⟨(R u1 Z823 1),Z4074,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1773,Z2764,Z3665⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z4149,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2023,(R u57 Z2928 57),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1189,(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨Z450,Z3960,Z450,Z450⟩,Z1421,(R u101 Z2317 101),(R u128 Z3305 128)⟩,⟨⟨Z679,Z4028,Z679,Z679⟩,Z1580,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3528⟩,⟨⟨Z926,Z4096,Z926,Z926⟩,(R Z1865 u116 116),Z2797,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1220,Z2158,(R u128 Z3084 128)⟩,⟨⟨Z494,Z3977,Z494,Z494⟩,Z1438,Z2362,Z3327⟩,⟨⟨(R u71 Z745 71),Z4045,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u128 Z1652 128),Z2649,Z3579⟩,⟨⟨Z977,Z4113,Z977,Z977⟩,(R u101 Z1892 101),Z2833,Z3776⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3926,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u57 Z1251 57),Z2219,Z3158⟩,⟨⟨(R Z545 u73 73),Z3994,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u30 Z1504 30),Z2414,Z3390⟩,⟨⟨Z779,Z4061,Z779,Z779⟩,Z1729,Z2671,Z3635⟩,⟨⟨Z1023,Z4137,Z1023,Z1023⟩,(R u101 Z1939 101),(R u128 Z2887 128),Z3816⟩⟩,⟨⟨⟨Z334,Z3943,Z334,Z334⟩,Z1358,Z2266,(R u128 Z3245 128)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,(R u30 Z1525 30),(R u57 Z2490 57),Z3469⟩,⟨⟨Z866,Z4078,Z866,Z866⟩,Z1799,Z2768,Z3689⟩,⟨⟨(R u7 Z1137 7),Z4153,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2028,(R u121 Z2938 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1197,Z2124,(R u121 Z3036 121)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,Z1425,Z2332,(R u128 Z3311 128)⟩,⟨⟨(R Z701 u94 94),Z4032,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1585,Z2613,Z3550⟩,⟨⟨Z943,Z4100,Z943,Z943⟩,(R Z1869 u116 116),Z2805,Z3746⟩⟩,⟨⟨⟨Z154,Z3912,Z154,Z154⟩,Z1224,(R Z2167 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z500,Z3981,Z500,Z500⟩,Z1445,Z2375,Z3335⟩,⟨⟨(R u71 Z751 71),Z4049,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2653,Z3604⟩,⟨⟨Z989,Z4118,Z989,Z989⟩,(R u101 (R Z1904 u69 69) 101),Z2856,Z3783⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3930,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u121 Z1274 121),Z2250,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,(R u30 Z1509 30),Z2435,Z3427⟩,⟨⟨Z796,Z4065,Z796,Z796⟩,Z1749,(R u37 Z2712 37),Z3652⟩,⟨⟨(R Z1047 u5 5),Z4141,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57),Z3821⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3947,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1364 u28 28),Z2270,(R u128 Z3292 128)⟩,⟨⟨(R Z620 u5 5),Z4016,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1559,(R u57 Z2506 57),Z3500⟩,⟨⟨Z877,Z4084,Z877,Z877⟩,Z1818,Z2778,Z3696⟩,⟨⟨(R u7 Z1148 7),Z4157,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2033,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),Z4162,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1375,(R u37 Z2294 37),(R u128 Z3297 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4021,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1565,(R Z2563 u58 58),Z3509⟩,⟨⟨Z884,Z4089,Z884,Z884⟩,(R Z1840 u44 44),Z2790,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1203,(R (R Z2141 u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,Z1430,Z2342,Z3318⟩,⟨⟨(R u7 Z713 7),Z4037,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1600,(R (R Z2641 u113 113) u116 116),Z3569⟩,⟨⟨(R Z966 u81 81),Z4106,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u37 Z1876 37),Z2811,Z3759⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,Z1235,(R Z2193 u44 44),(R u121 Z3132 121)⟩,⟨⟨Z515,Z3986,Z515,Z515⟩,(R Z1495 u94 94),Z2385,Z3352⟩,⟨⟨Z770,Z4054,Z770,Z770⟩,(R u101 (R u65 Z1703 65) 101),Z2660,Z3616⟩,⟨⟨(R Z996 u28 28),Z4128,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1910 37),Z2869,Z3791⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3935,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),Z2258,Z3230⟩,⟨⟨Z576,Z4003,Z576,Z576⟩,(R u30 Z1514 30),(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨⟨Z808,Z4071,Z808,Z808⟩,(R Z1761 u66 66),Z2753,Z3660⟩,⟨⟨Z1099,Z4146,Z1099,Z1099⟩,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),Z4167,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2086,(R u57 Z3013 57)⟩,⟨⟨Z441,Z3957,Z441,Z441⟩,Z1391,(R u101 Z2310 101),(R u128 Z3302 128)⟩,⟨⟨Z670,Z4025,Z670,Z670⟩,Z1571,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3515⟩,⟨⟨Z921,Z4093,Z921,Z921⟩,Z1845,Z2794,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1213,Z2152,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3974,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1435,Z2346,Z3322⟩,⟨⟨(R u7 Z725 7),Z4042,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1608 30),(R Z2645 u116 116),Z3575⟩,⟨⟨Z973,Z4110,Z973,Z973⟩,(R u37 (R Z1888 u5 5) 37),Z2821,Z3763⟩⟩,⟨⟨⟨Z184,Z3923,Z184,Z184⟩,(R u57 Z1245 57),Z2205,(R u121 Z3144 121)⟩,⟨⟨Z538,Z3991,Z538,Z538⟩,(R u30 Z1501 30),Z2394,Z3385⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,Z1726,Z2666,Z3620⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z4134,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R u101 Z1934 101),(R Z2883 u64 64),Z3801⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3939,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),Z2263,(R Z3234 u64 64)⟩,⟨⟨Z593,Z4009,Z593,Z593⟩,(R u30 Z1518 30),(R (R Z2461 u44 44) u64 64),Z3446⟩,⟨⟨(R u1 Z827 1),Z4075,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1787,Z2765,Z3666⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z4150,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2025,(R (R u57 Z2929 57) u58 58),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1191,(R Z2112 u73 73),(R u121 Z3027 121)⟩,⟨⟨Z452,Z3961,Z452,Z452⟩,Z1422,(R u101 Z2320 101),(R u128 Z3307 128)⟩,⟨⟨Z680,Z4029,Z680,Z680⟩,Z1581,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3540⟩,⟨⟨Z932,Z4097,Z932,Z932⟩,Z1866,Z2798,Z3722⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,Z1221,Z2161,(R u128 Z3097 128)⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,Z1439,Z2367,Z3328⟩,⟨⟨(R u71 Z746 71),Z4046,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1653 u94 94),Z2650,Z3589⟩,⟨⟨Z980,Z4114,Z980,Z980⟩,(R u101 Z1898 101),Z2837,Z3778⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3927,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u57 Z1253 57),Z2220,(R u30 Z3178 30)⟩,⟨⟨Z546,Z3995,Z546,Z546⟩,(R u30 Z1505 30),Z2420,Z3397⟩,⟨⟨Z787,Z4062,Z787,Z787⟩,Z1732,Z2700,Z3644⟩,⟨⟨Z1041,Z4138,Z1041,Z1041⟩,(R u101 Z1941 101),(R u128 Z2905 128),Z3817⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3944,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1359,Z2267,(R u128 Z3246 128)⟩,⟨⟨Z597,Z4013,Z597,Z597⟩,Z1553,(R u57 Z2493 57),Z3479⟩,⟨⟨Z868,Z4079,Z868,Z868⟩,Z1813,Z2770,Z3690⟩,⟨⟨(R u7 Z1139 7),Z4154,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2029,(R u121 Z2940 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1199,Z2126,(R u121 Z3037 121)⟩,⟨⟨Z456,Z3965,Z456,Z456⟩,Z1426,Z2333,(R u128 Z3313 128)⟩,⟨⟨(R Z702 u94 94),Z4033,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1586,Z2615,Z3563⟩,⟨⟨Z948,Z4101,Z948,Z948⟩,(R Z1870 u116 116),Z2806,Z3754⟩⟩,⟨⟨⟨Z155,Z3913,Z155,Z155⟩,Z1225,(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z503,Z3982,Z503,Z503⟩,Z1446,Z2376,Z3337⟩,⟨⟨Z758,Z4050,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),Z2654,Z3610⟩,⟨⟨(R Z991 u28 28),Z4119,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1906 37),Z2859,Z3784⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3931,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1288,Z2251,Z3211⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3999,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 Z1510 30),Z2437,Z3432⟩,⟨⟨Z797,Z4066,Z797,Z797⟩,Z1750,(R u37 Z2716 37),Z3653⟩,⟨⟨Z1051,Z4142,Z1051,Z1051⟩,(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57),Z3823⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3948,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1365 u28 28),Z2271,(R u128 Z3293 128)⟩,⟨⟨(R Z621 u5 5),Z4017,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1560,Z2541,Z3501⟩,⟨⟨Z878,Z4085,Z878,Z878⟩,Z1819,Z2781,Z3701⟩,⟨⟨(R u7 Z1149 7),Z4158,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2034,Z2999,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1167 71),Z4163,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1388,Z2299,(R u128 Z3299 128)⟩,⟨⟨Z652,Z4022,Z652,Z652⟩,Z1566,(R Z2565 u58 58),Z3510⟩,⟨⟨Z887,Z4090,Z887,Z887⟩,(R Z1842 u44 44),Z2791,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1205,(R Z2142 u58 58),Z3052⟩,⟨⟨Z482,Z3971,Z482,Z482⟩,Z1431,Z2343,Z3319⟩,⟨⟨(R u7 Z714 7),Z4038,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1603,(R (R Z2642 u113 113) u116 116),Z3570⟩,⟨⟨(R Z969 u81 81),Z4107,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u37 Z1882 37),Z2813,Z3760⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R u57 Z1239 57),(R Z2194 u44 44),(R u121 Z3136 121)⟩,⟨⟨Z519,Z3987,Z519,Z519⟩,(R Z1496 u94 94),Z2388,Z3353⟩,⟨⟨Z771,Z4055,Z771,Z771⟩,Z1712,Z2662,Z3617⟩,⟨⟨(R Z1017 u82 82),Z4130,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u37 Z1911 37),Z2875,Z3792⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3936,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1337 u94 94) u122 122),Z2259,Z3231⟩,⟨⟨Z581,Z4004,Z581,Z581⟩,(R u30 Z1515 30),(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨⟨(R u1 Z814 1),Z4072,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1763 u66 66),Z2754,Z3661⟩,⟨⟨Z1105,Z4147,Z1105,Z1105⟩,Z2011,(R u57 Z2926 57),Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨⟨Z443,Z3958,Z443,Z443⟩,Z1392,(R u101 Z2311 101),(R u128 Z3303 128)⟩,⟨⟨(R u30 Z671 30),Z4026,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1572,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3519⟩,⟨⟨Z922,Z4094,Z922,Z922⟩,Z1846,Z2795,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1215,Z2154,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3975,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1436,Z2354,Z3323⟩,⟨⟨(R u71 Z736 71),Z4043,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1609 30),(R Z2646 u113 113),Z3577⟩,⟨⟨Z974,Z4111,Z974,Z974⟩,(R u101 Z1890 101),Z2824,Z3764⟩⟩,⟨⟨⟨Z186,Z3924,Z186,Z186⟩,(R u57 Z1248 57),Z2217,(R u121 Z3149 121)⟩,⟨⟨(R Z540 u73 73),Z3992,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1502 30),Z2401,Z3386⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1727,Z2667,Z3632⟩,⟨⟨(R Z1021 u116 116),Z4135,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u101 Z1937 101),(R Z2884 u64 64),Z3803⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3940,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1341,Z2264,(R Z3235 u64 64)⟩,⟨⟨Z594,Z4010,Z594,Z594⟩,(R u30 Z1519 30),(R u128 Z2481 128),Z3449⟩,⟨⟨(R u1 Z830 1),Z4076,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1788,Z2766,Z3668⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z4151,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2026,(R u121 Z2935 121),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1193,Z2117,(R u121 Z3028 121)⟩,⟨⟨Z453,Z3962,Z453,Z453⟩,Z1423,Z2329,(R u128 Z3308 128)⟩,⟨⟨Z683,Z4030,Z683,Z683⟩,Z1582,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3545⟩,⟨⟨Z935,Z4098,Z935,Z935⟩,(R Z1867 u116 116),Z2799,Z3724⟩⟩,⟨⟨⟨Z152,Z3909,Z152,Z152⟩,Z1222,(R Z2164 u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z497,Z3979,Z497,Z497⟩,Z1440,Z2368,Z3331⟩,⟨⟨(R u71 Z748 71),Z4047,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1659,Z2651,Z3591⟩,⟨⟨Z982,Z4115,Z982,Z982⟩,(R u101 Z1899 101),Z2843,Z3780⟩⟩,⟨⟨⟨Z247,Z3928,Z247,Z247⟩,(R u121 Z1265 121),Z2221,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,(R u30 Z1506 30),Z2430,Z3424⟩,⟨⟨Z790,Z4063,Z790,Z790⟩,Z1734,(R u37 Z2703 37),Z3645⟩,⟨⟨(R Z1044 u5 5),Z4139,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 (R u7 Z1962 7) 37),(R Z2908 u116 116),Z3818⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3945,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1362 u28 28),Z2268,Z3263⟩,⟨⟨Z598,Z4014,Z598,Z598⟩,Z1554,(R u57 Z2497 57),Z3486⟩,⟨⟨Z873,Z4080,Z873,Z873⟩,Z1814,Z2776,Z3691⟩,⟨⟨(R u7 Z1145 7),Z4155,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2030,(R u121 Z2941 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1200,Z2135,(R u121 Z3038 121)⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,Z1427,Z2335,(R u128 Z3314 128)⟩,⟨⟨(R Z704 u94 94),Z4034,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1590,Z2616,Z3564⟩,⟨⟨Z952,Z4102,Z952,Z952⟩,(R u37 Z1873 37),Z2807,Z3756⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,Z1226,(R Z2169 u122 122),(R u57 Z3116 57)⟩,⟨⟨Z509,Z3983,Z509,Z509⟩,Z1447,Z2379,Z3338⟩,⟨⟨Z764,Z4051,Z764,Z764⟩,(R u37 (R u1 Z1678 1) 37),Z2657,Z3613⟩,⟨⟨(R Z992 u28 28),Z4120,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1907 37),Z2862,Z3786⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3932,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u30 Z1293 30),Z2252,Z3225⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4000,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 Z1511 30),Z2439,Z3433⟩,⟨⟨Z798,Z4067,Z798,Z798⟩,Z1752,Z2722,Z3654⟩,⟨⟨Z1058,Z4143,Z1058,Z1058⟩,(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57),Z3824⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3950,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1366 u28 28),(R u37 Z2278 37),(R u128 Z3294 128)⟩,⟨⟨Z628,Z4018,Z628,Z628⟩,Z1562,Z2557,Z3505⟩,⟨⟨Z879,Z4086,Z879,Z879⟩,Z1822,Z2784,Z3703⟩,⟨⟨Z1151,Z4159,Z1151,Z1151⟩,Z2061,(R u57 Z3000 57),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
