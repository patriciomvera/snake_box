import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2482207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12482895930) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 1679555) (lf 7449927727)) (node (node (lf 385055) (lf 138552693194836) (lf 385055) (lf 385055)) (lf 16040468655) (lf 120960776315076) (lf 1153061708313116862)) (node (lf 7895918115861830975622) (lf 279256166205636650) (lf 139103053766813) (lf 3260747)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 128108474179749) (lf 92369177608216))) (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 7315496973) (lf 7382630448)) (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 532529) (lf 122060220711062) (lf 3293443)) (node (lf 1269787) (lf 1564735) (lf 53332690001951) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 55531042086981) (lf 130857454854342) (lf 92369446043676))) (node (node (node (lf 1368199) (lf 15301640259) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 909391) (lf 7986798679)) (node (lf 1237139) (lf 1507492) (lf 6376104027) (lf 3227927)) (node (lf 51129505521691) (lf 69823216672799) (lf 53332555735073) (lf 10469212167)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 7315742819) (lf 102265856147496))) (node (node (node (lf 110511187370117) (lf 14228774996) (lf 110511187370117) (lf 110511187370117)) (lf 270242368740163596) (lf 941365585509941392) (lf 8389492796)) (node (lf 47830433718291) (lf 101167352037526) (lf 53332555767885) (lf 3244349)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 7181475939) (lf 1695879)) (node (lf 55528088969221) (lf 119310502125765) (lf 8389501005) (lf 12214362166)))) (node (node (node (node (lf 1106053) (lf 123157785346106) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 1794243) (lf 140203773485287)) (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 531476438915366982) (lf 141304224555201)) (node (lf 18143619768329) (lf 12550758555) (lf 123709890863261) (lf 3211601)) (node (lf 53330676293663) (lf 565315) (lf 129757741613220) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 139650862661696) (lf 13221568645) (lf 13221568645)) (lf 216195324652584968) (lf 14027432077) (lf 974899)) (node (lf 5436219409) (lf 3288670225) (lf 123709622509769) (lf 3211529)) (node (lf 50031738707987) (lf 69823350956091) (lf 69825364418591) (lf 3309923)) (node (lf 106113677910169) (lf 117111747322053) (lf 1071984270166769830) (lf 10469531676))) (node (node (node (lf 22541129293829) (lf 16912449603) (lf 22541129293829) (lf 22541129293829)) (lf 3959775267) (lf 1958095) (lf 2072811)) (node (lf 1286291) (lf 30239992635415) (lf 423388948615282714) (lf 3277083)) (node (lf 414364153214640140) (lf 106115691405495) (lf 53332622835744) (lf 12214255623)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 7181459499) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 15034081376) (lf 110512261177481) (lf 110512261177481)) (lf 486421747923714060) (lf 5704933395) (lf 17249050861)) (node (lf 47832446984211) (lf 12416639145) (lf 53332555702301) (lf 3350935)) (node (lf 10805829783) (lf 35738356260897) (lf 7181459491) (lf 14362402902)) (node (lf 15369281699) (lf 128107668971721) (lf 8389501005) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 5436448837) (lf 7449976913)) (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 401455) (lf 122610110881943) (lf 3162371)) (node (lf 2147688456) (lf 4094124061) (lf 9298167940976811344076) (lf 3277139)) (node (lf 35736342732817) (lf 1614019) (lf 61029808365607) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 15906611405) (lf 64877763379250)) (node (lf 11879587985) (lf 97318457376912) (lf 123709622493337) (lf 3244301)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 140202833862871) (lf 3285391)) (node (lf 106113677893777) (lf 125907571875973) (lf 128108608430249) (lf 116558702215196))) (node (node (node (lf 40134925950981) (lf 116561655005256) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318601250) (lf 6510223437) (lf 2089179)) (node (lf 1745049) (lf 531458844581576726) (lf 14967070875) (lf 3277089)) (node (lf 990879889489084556) (lf 106115691372719) (lf 123709890961569) (lf 12885426183)) (node (lf 11476983971) (lf 44535120453701) (lf 7315742821) (lf 117659019165736))) (node (node (node (lf 1155085) (lf 16912449615) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 1744981) (lf 69826975227967)) (node (lf 100615582834835) (lf 101717107875993) (lf 68725718556701) (lf 3293509)) (node (lf 12819095707) (lf 35738289045536) (lf 55531981545509) (lf 15301927012)) (node (lf 15369281669) (lf 8560262138234951729288) (lf 130307833233612) (lf 125356540198966)))) (node (node (node (node (lf 873787397950718084) (lf 12885549120) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 6241755205) (lf 7382859856)) (node (node (lf 1140957193) (lf 138553766936676) (lf 1140957193) (lf 1140957193)) (lf 4362477609) (lf 999917878962077846) (lf 3227907)) (node (lf 14563877015) (lf 8389140541) (lf 53332690034775) (lf 3211615)) (node (lf 53328528744465) (lf 55530505183301) (lf 531485236082262054) (lf 125354526933016))) (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 1695823) (lf 974903)) (node (lf 1204243) (lf 3691405331) (lf 1008925627905638552) (lf 3260687)) (node (lf 981886983952621714) (lf 69823216705591) (lf 9371950412022486253726) (lf 3187075)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 128108541313192) (lf 126454307012636))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 4094042149) (lf 6510223377) (lf 1144052859522465978)) (node (lf 954848893111255172) (lf 105015642742935) (lf 53332555816989) (lf 3326247)) (node (lf 6375612447) (lf 140200686117023) (lf 9445746397716005126304) (lf 1597575)) (node (lf 55528088969251) (lf 43985364631620) (lf 8389501035) (lf 138549740404776))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 5704925252) (lf 69826907979838)) (node (lf 118209782161559) (lf 106115288604825) (lf 123709890978005) (lf 3342663)) (node (lf 14966841503) (lf 141300197630113) (lf 55531914428452) (lf 16912539772)) (node (lf 30239321546787) (lf 876621) (lf 7449960551) (lf 105565599039546))))) (node (node (node (node (node (lf 286725) (lf 13893058618) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 1925325) (lf 8523735087)) (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 1761367) (lf 141304359002337)) (node (lf 7896026202252887867526) (lf 279256166205636634) (lf 123709890928845) (lf 3293515)) (node (lf 53328528793629) (lf 9445602264933327044768) (lf 129757943210180) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 14027432133) (lf 7248412720)) (node (lf 5435957257) (lf 401425) (lf 123709622509781) (lf 3326211)) (node (lf 32437673631771) (lf 35738356244535) (lf 69825498701855) (lf 3342687)) (node (lf 87046201075363972919820304) (lf 55531042021381) (lf 130857454854310) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 15302418532) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 1712335) (lf 7986798647)) (node (lf 1269907) (lf 1499191) (lf 6376087635) (lf 3277079)) (node (lf 51129505521677) (lf 96111964126363120197550110) (lf 53332622934096) (lf 10470088732)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 7315742763) (lf 105564391079976))) (node (node (node (lf 110512261111941) (lf 14362001487) (lf 110512261111941) (lf 110512261111941)) (lf 486421748326416420) (lf 1008921229322190992) (lf 8389361724)) (node (lf 30238650343447) (lf 855785096552431766) (lf 68725987057749) (lf 3211583)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 6778806307) (lf 14227767303)) (node (lf 6778298373) (lf 110514274869385) (lf 1024109) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 125356808634426) (lf 1204357) (lf 1204357)) (lf 96218610196643) (lf 1925315) (lf 140203773452463)) (node (node (lf 1302663) (lf 138552827412566) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 531476438915366934) (lf 141304291885280)) (node (lf 2147688470) (lf 104466155389082) (lf 139103322218653) (lf 3244369)) (node (lf 18143888220177) (lf 581699) (lf 1062977070777794724) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 22542538801160) (lf 14832738501) (lf 811091)) (node (lf 11879456909) (lf 4362477585) (lf 123709622509721) (lf 3227913)) (node (lf 10404224882845128286226) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3162479)) (node (lf 123708011454623) (lf 125907840344261) (lf 130857387475110) (lf 13087506460))) (node (node (node (lf 40133315338245) (lf 16913031292) (lf 40133315338245) (lf 40133315338245)) (lf 7181000739) (lf 1712209) (lf 2072795)) (node (lf 1745043) (lf 34638307581975) (lf 14967087323) (lf 3326235)) (node (lf 10805813403) (lf 106115691405487) (lf 53332488618016) (lf 12214919222)) (node (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 495455339820105770) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 15302516836) (lf 110512261243017) (lf 110512261243017)) (lf 486421748326367244) (lf 6107619411) (lf 17249050845)) (node (lf 47832447049751) (lf 12416639129) (lf 68725987057693) (lf 3178821)) (node (lf 12819112095) (lf 292768064666468384) (lf 106993846205060452603936802) (lf 15033171975)) (node (lf 11342749829) (lf 8560262142083443769540) (lf 139104127639781) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 6241787981) (lf 7449976881)) (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 119311441649815) (lf 3187075)) (node (lf 10805780631) (lf 8389107771) (lf 9298167940976811278492) (lf 3178845)) (node (lf 53328528777233) (lf 1630403) (lf 56631493189671) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 1695939) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 14832738445) (lf 1040503)) (node (lf 14027071633) (lf 105564995960976) (lf 119311307448473) (lf 3162383)) (node (lf 102815008792731) (lf 69823350956063) (lf 123710025162911) (lf 3309935)) (node (lf 123705863938193) (lf 125908377247941) (lf 128108474212521) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 117661166649416) (lf 22541666230281) (lf 22541666230281)) (lf 128654538793122) (lf 6510223433) (lf 2089147)) (node (lf 1286277) (lf 531454995955236886) (lf 1810525) (lf 3211559)) (node (lf 1302559) (lf 106115691372703) (lf 141302345441441) (lf 12886007872)) (node (lf 93469629776035) (lf 40136939708425) (lf 8389501035) (lf 123156577386536))) (node (node (node (lf 1946296333) (lf 16913129596) (lf 1946296333) (lf 1946296333)) (lf 7449468971) (lf 51132995625029) (lf 69826438225983)) (node (lf 118207768879251) (lf 12953526441) (lf 68725718491165) (lf 3211591)) (node (lf 14966579355) (lf 35738154827808) (lf 59930162274341) (lf 15435874311)) (node (lf 1026913085091496068) (lf 8560262142083443769480) (lf 138554371817676) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 13893107776) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 7315497029) (lf 7382859824)) (node (node (lf 2214731789) (lf 139653278580836) (lf 2214731789) (lf 2214731789)) (lf 3288670225) (lf 122060287959190) (lf 3252619)) (node (lf 14563942553) (lf 68723839311901) (lf 69825498701915) (lf 3244383)) (node (lf 53330676293657) (lf 55531042054213) (lf 531481387455791142) (lf 126454038577176))) (node (node (node (lf 581639) (lf 14362894422) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 663631) (lf 8523800679)) (node (lf 1812127763) (lf 3959840803) (lf 977398781112287384) (lf 3293455)) (node (lf 1286173) (lf 69823216705583) (lf 1843297) (lf 3219847)) (node (lf 123708011454617) (lf 8412670172895966150788) (lf 128108407095464) (lf 138548935098396))) (node (node (node (lf 79791760533807327459983364) (lf 138551887888456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267621) (lf 101553310987325458780586000) (lf 2072701)) (node (lf 1237015) (lf 855785096552431766) (lf 68725718605909) (lf 3244331)) (node (lf 2080595991) (lf 105015911309487) (lf 9445746397715736690848) (lf 13422362631)) (node (lf 6778298403) (lf 40136872591368) (lf 8389501029) (lf 139649252048936))) (node (node (node (lf 112160656171140) (lf 123159530176596) (lf 112160656171140) (lf 112160656171140)) (lf 11879702699) (lf 6174711876) (lf 69826371108926)) (node (lf 118209782145171) (lf 864792845495894168) (lf 139103322218715) (lf 3162443)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 59380406452260) (lf 17046683655)) (node (lf 56627600613411) (lf 876635) (lf 8523735147) (lf 12482797626))))) (node (node (node (node (node (lf 286739) (lf 116560715481146) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 1794255) (lf 69826438324271)) (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 47834326425623) (lf 141304359002305)) (node (lf 7896026205551422750854) (lf 270248416591036442) (lf 139103322218709) (lf 3342667)) (node (lf 35736342749209) (lf 1153027619828400288) (lf 129757943210148) (lf 102264782405656))) (node (node (node (lf 306264566675865605) (lf 126456722931776) (lf 306264566675865605) (lf 306264566675865605)) (lf 22542605918217) (lf 14832771277) (lf 974947)) (node (lf 3288604689) (lf 35737416572945) (lf 119311441764553) (lf 3350935)) (node (lf 32437539397651) (lf 35738356244527) (lf 69825364451415) (lf 3195235)) (node (lf 106113677910173) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 15435874371) (lf 1122313) (lf 1122313)) (lf 3959808043) (lf 1695943) (lf 7986667575)) (node (lf 10403111059) (lf 34638307680295) (lf 6376087579) (lf 3195163)) (node (lf 51131384602653) (lf 96114251527134608856825886) (lf 436900847076114464) (lf 11274616839)) (node (lf 2617548835) (lf 98531217821735768159698950) (lf 7449960547) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 14362992726) (lf 92919001391241) (lf 92919001391241)) (lf 486415150853947404) (lf 5839167571) (lf 68726725247036)) (node (lf 47830836387863) (lf 104465886920854) (lf 53332555767837) (lf 3277119)) (node (lf 3468267126628559306774) (lf 1581121) (lf 7181492323) (lf 14228185172)) (node (lf 11342749859) (lf 119311039013063) (lf 893005) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 126456320278586) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 1053962173398220994) (lf 1144045712696983758)) (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 3288719401) (lf 531472590289027094) (lf 141304291885248)) (node (lf 1677901832) (lf 4362575931) (lf 139103053717709) (lf 3293521)) (node (lf 35736342732825) (lf 680003) (lf 1892455) (lf 109961363914776))) (node (node (node (lf 1351813) (lf 13423370312) (lf 1351813) (lf 1351813)) (lf 26391030841352) (lf 15906480325) (lf 811059)) (node (lf 11879456905) (lf 106114751783081) (lf 119311441666201) (lf 3326217)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 105785658223678075989245982) (lf 3211631)) (node (lf 88521223381137) (lf 125908377215173) (lf 128108608659657) (lf 109961632350236))) (node (node (node (lf 22541666164741) (lf 17046683715) (lf 22541666164741) (lf 22541666164741)) (lf 7181131819) (lf 53331750395977) (lf 2072763)) (node (lf 1286297) (lf 279253416822489110) (lf 1810651) (lf 3178785)) (node (lf 10537361549) (lf 106115691405471) (lf 141302345490641) (lf 12482723847)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 16040960235) (lf 13892911144))) (node (node (node (lf 6198790635083801870468) (lf 15435874383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 5839151123) (lf 140754468831452)) (node (lf 84023517438318590189256710) (lf 106115288719529) (lf 68725718556749) (lf 3195205)) (node (lf 14966595743) (lf 35738289143856) (lf 1876069) (lf 15033491552)) (node (lf 15369314469) (lf 7969930299079227113608) (lf 139104127590605) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 7315529805) (lf 7449747505)) (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 122609976533143) (lf 3195139)) (node (lf 10268893321) (lf 68723570860061) (lf 9298154428528259072156) (lf 3277149)) (node (lf 53330676293661) (lf 1613893) (lf 61029808136231) (lf 117657945423896))) (node (node (node (lf 73735) (lf 14227767363) (lf 73735) (lf 73735)) (lf 101716705222823) (lf 15906480269) (lf 974951)) (node (lf 14027202705) (lf 3959873587) (lf 123709622395033) (lf 3211535)) (node (lf 102814874558611) (lf 34638576148527) (lf 140202833862815) (lf 3342703)) (node (lf 123708011454621) (lf 125908377182341) (lf 128108541542600) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 128655344124075) (lf 53331750363153) (lf 1925307)) (node (lf 1745053) (lf 531458844581478422) (lf 53332555817045) (lf 3227943)) (node (lf 2214846487) (lf 140200686117047) (lf 8302034753247350751392) (lf 1597447)) (node (lf 1351717) (lf 44535120453641) (lf 893035) (lf 125355600674856))) (node (node (node (lf 1946263557) (lf 17046683727) (lf 1946263557) (lf 1946263557)) (lf 4228243495) (lf 50583239802948) (lf 69826908110942)) (node (lf 100615985504407) (lf 12953526425) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 12819095703) (lf 141300197744801) (lf 59380406698052) (lf 15436144742)) (node (lf 1368103) (lf 8560262142083443753096) (lf 138554371768524) (lf 138550679928886)))) (node (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (lf 6715398561535624495238) (lf 7315628109) (lf 60480387940400)) (node (node (lf 5435957261) (lf 138553901154406) (lf 5435957261) (lf 5435957261)) (lf 401449) (lf 118761685827734) (lf 3260675)) (node (lf 14564139161) (lf 8389107741) (lf 53332690034719) (lf 3277151)) (node (lf 53330676293649) (lf 46734143692805) (lf 531485236082032678) (lf 138548666662936))) (node (node (node (lf 1122439) (lf 15033172035) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 647239) (lf 8523800663)) (node (lf 5570224147) (lf 3959840787) (lf 1008925627771322520) (lf 3326223)) (node (lf 18143888236557) (lf 69823216705567) (lf 53332690051105) (lf 10200743943)) (node (lf 123708011454609) (lf 1630279) (lf 1925227) (lf 139648446742556))) (node (node (node (lf 79791760605864921497911300) (lf 139651399532616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365937) (lf 123709085556937) (lf 68726792364093)) (node (lf 17044108140563) (lf 104465954168998) (lf 51133398294557) (lf 3309867)) (node (lf 6375596059) (lf 105015911309471) (lf 9445746396616225063072) (lf 13422878792)) (node (lf 2751766533) (lf 43985364631560) (lf 7315693645) (lf 102266795671606))) (node (node (node (lf 253969) (lf 125358553464916) (lf 253969) (lf 253969)) (lf 11879702695) (lf 14564368581) (lf 572022031244836926)) (node (lf 118209782210711) (lf 1531963) (lf 123709890977949) (lf 3195211)) (node (lf 1318945) (lf 1153027620231119024) (lf 130307766132933) (lf 17046757502)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 7449960495) (lf 13087752250))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660227125306) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 1925327) (lf 110621361574202983892762670)) (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 52232641372183) (lf 141304358772929)) (node (lf 1253401) (lf 279255615845777434) (lf 139103322218701) (lf 3178833)) (node (lf 53328528793625) (lf 1597507) (lf 127558718357668) (lf 105563317338136))) (node (node (node (lf 1122437) (lf 138551351017536) (lf 1122437) (lf 1122437)) (lf 26391030841380) (lf 15906513101) (lf 974931)) (node (lf 5436088337) (lf 4362477609) (lf 119311441764505) (lf 3178761)) (node (lf 50031738724379) (lf 35738356244511) (lf 69825364451359) (lf 3228003)) (node (lf 123705863954589) (lf 97926681079912863791333380) (lf 127558852591782) (lf 105563585773596))) (node (node (node (lf 13745036271621) (lf 15436636262) (lf 13745036271621) (lf 13745036271621)) (lf 7181033515) (lf 1827023) (lf 2089213)) (node (lf 1253523) (lf 34638307680279) (lf 6107586587) (lf 3244315)) (node (lf 414364153214640154) (lf 96114251527134608588390430) (lf 53332622934048) (lf 11275395112)) (node (lf 6644080675) (lf 127008023060679) (lf 7449960491) (lf 13087604776))) (node (node (node (lf 110511187435657) (lf 15033172047) (lf 110511187435657) (lf 110511187435657)) (lf 486421748326416396) (lf 6107603027) (lf 68726725247036)) (node (lf 47832447000599) (lf 12953526455) (lf 68725987057741) (lf 3309887)) (node (lf 10805829787) (lf 35738356260913) (lf 6913024035) (lf 14362001415)) (node (lf 125905424130211) (lf 128107668906183) (lf 8389501029) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 1679437) (lf 1144045712696787118)) (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 4362477615) (lf 531476438915268630) (lf 141304291655872)) (node (lf 17593863946248) (lf 35738222026781) (lf 139103053652125) (lf 3342673)) (node (lf 53328528777241) (lf 811075) (lf 61029808365639) (lf 10201194520))) (node (node (node (lf 1613957) (lf 1695811) (lf 1613957) (lf 1613957)) (lf 26391030824968) (lf 13758931085) (lf 679987)) (node (lf 14026940553) (lf 106114751733905) (lf 123709622493385) (lf 3178765)) (node (lf 10404369013426501156891) (lf 69823350956087) (lf 140202833862875) (lf 3244399)) (node (lf 106113677893785) (lf 117111478853765) (lf 128108608659625) (lf 13892812828))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 58827831861283) (lf 5436448841) (lf 2089195)) (node (lf 1253509) (lf 531458844581576742) (lf 1827035) (lf 3211553)) (node (lf 14832345243) (lf 140200686117051) (lf 141302345490593) (lf 12483354682)) (node (lf 11476967587) (lf 1646665) (lf 1941613) (lf 116559507521576))) (node (node (node (lf 7379382255801213173892) (lf 15436734566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 102157552558725185994768402) (lf 2089087)) (node (lf 84023517546408279781031942) (lf 106115288719513) (lf 51132995575837) (lf 3227973)) (node (lf 10671579287) (lf 35738289143840) (lf 59930162520133) (lf 15301640199)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 138554371817700) (lf 123157516910646)))) (node (node (node (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 5436448781) (lf 7315529777)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 4362477615) (lf 122060287959238) (lf 3219847)) (node (lf 12416393367) (lf 4362575901) (lf 1826911) (lf 3162463)) (node (lf 35736342700049) (lf 46734412161093) (lf 531485236082262086) (lf 123155503644696))) (node (node (node (lf 188423) (lf 14228676692) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 974935)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 1008925627905638600) (lf 3244303)) (node (lf 981871590655615122) (lf 34638576148511) (lf 9371954918371161129118) (lf 3252619)) (node (lf 106113677861009) (lf 7822338331541218279556) (lf 128108541542568) (lf 125354795368476))) (node (node (node (lf 40134926016521) (lf 125357748158536) (lf 40134926016521) (lf 40134926016521)) (lf 7315267627) (lf 5436416017) (lf 1794235)) (node (lf 1745029) (lf 101717107859607) (lf 68725987057755) (lf 3309863)) (node (lf 4228128799) (lf 140200686117039) (lf 9445746397716005191840) (lf 1105987)) (node (lf 2751766563) (lf 44535120437257) (lf 7315742821) (lf 126455112319016))) (node (node (node (lf 9887797112474236461060) (lf 17047347326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 6174711890) (lf 69826908110910)) (node (lf 118208171548823) (lf 12416524441) (lf 105181121531399715726917660) (lf 3260743)) (node (lf 14966579351) (lf 141300197695649) (lf 59380406698020) (lf 16912449543)) (node (lf 25841275035683) (lf 745549) (lf 1957999) (lf 139650191573046)))) (node (node (node (node (lf 2483101701) (lf 117660629778496) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 6241755149) (lf 60480387940400)) (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 4362477585) (lf 999917878962077846) (lf 3285391)) (node (lf 7969822190145161576584) (lf 11658900736126696767516) (lf 69825498701911) (lf 3293535)) (node (lf 87045020344130017658339344) (lf 55530236715013) (lf 128108608413863) (lf 139648178307096))) (node (node (node (lf 1237127) (lf 15033983072) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 778319) (lf 8523800631)) (node (lf 369322658980085779) (lf 1515685) (lf 1794139) (lf 3211543)) (node (lf 33537319477275) (lf 69823216672815) (lf 53332689952801) (lf 10201653272)) (node (lf 8264866511433774596240) (lf 56630687899719) (lf 7449976939) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 14227767375) (lf 92919001325701) (lf 92919001325701)) (lf 7315365925) (lf 123709085524113) (lf 8389492828)) (node (lf 30238247673875) (lf 104465954168982) (lf 68725718605853) (lf 3195197)) (node (lf 4228112407) (lf 140200551833759) (lf 6913040483) (lf 1105999)) (node (lf 6778331173) (lf 43985364615176) (lf 893029) (lf 105565330604086))) (node (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (lf 12819243183) (lf 14832804037) (lf 17249067231)) (node (lf 6715326495144419672198) (lf 34638710399003) (lf 139103053766869) (lf 3244363)) (node (lf 18144022470681) (lf 1153027620231119008) (lf 130307766132901) (lf 85772107743256)) (node (lf 56628003282983) (lf 1695949) (lf 8523735143) (lf 109963645616186))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c06781e50031 0xa841b648a38582 0x229e1d68480914b 0x22a626c85190a8d) (w 0x22ae22884e90a95 0x22b6245862f05a1 0x22be10186010b31 0x22c6280850f0819)) (q (w 0x1914459c0e70919 0x166431682ce916b 0x102c00c48b78402 0x7940f580188817) (w 0x1a6439b86fe9173 0x103245dc00707fa 0x103245ec4fb0a0e 0x1a6245fc4ff0a1a))) (q (q (w 0x1a6e00386998d36 0x20c34a873b0d69 0x49409188c1800e 0x230e0a4814700ea) (w 0x2316005801303e5 0x87c463c0c105c1 0xbcc1be48c98032 0x23360cd836e9197)) (q (w 0x252467c39508f1 0x151a468c1ab037a 0x1a9435e48d389d6 0x1af637c86a58106) (w 0x190c2cc862d05a5 0x1acc39c86a691ab 0x198a353c08300ba 0x8042cc48d789e2)))) (q (q (q (w 0x236e10985a691b3 0x6246ec5170ce9 0xdca46fc1e903e2 0x238e14c88e1831a) (w 0x168a472c5ff0c35 0x32c45c48e78b5e 0x6542a348e98582 0x402476c4e511d7)) (q (w 0x23be16e82e102ea 0x1ad4478c73b0df9 0x17e4479c08307fa 0xce433c48f58c02) (w 0xbdc0f6823c91ef 0xbdc3e148f98b66 0x6ec3e948fb85ea 0x6ec08f48fd8f86))) (q (q (w 0x6ec44748ff896a 0x12d408f49019046 0x240644789011207 0x23f63e988fd1205) (w 0x2082481c2f911fd 0x1d3c00c49058d06 0x218404a47fd8ffa 0x20dc00c49078eca)) (q (w 0x242e1d585889213 0x15ea486c0d11039 0x1cec362490f8bbe 0x2446272847a8d8b) (w 0x237a489c3c70b4d 0x11e248ac2c1018e 0x192445f491788ca 0x108c1dd49198cda))))) (q (q (q (q (w 0x21f248dc3f307e2 0xbdc06889011222 0x24760f682c09203 0xc44407491f85ee) (w 0x243c4804921863a 0x7941604901923e 0x228e17b88a29247 0x7c01080451201)) (q (w 0xab404a490181b6 0x20b43ae88a2924b 0x24a62f18622924f 0x24060258901124d) (w 0xfb2495c35105b5 0xe4c200883308c6 0x5ac04a44638722 0x24be108892a925b))) (q (q (w 0xfc2498c34d0129 0x64499c3910726 0x24de10682e0926b 0xb0249cc3ad0b0d) (w 0x243c3cc493b85e6 0x24f63c3893b03da 0x11c00f80211202 0x28404f83729203)) (q (w 0x19824a0c317127f 0xf1c24e49438bce 0xdae191836a928b 0x1bda480c9411201) (w 0x84c11e46f78e62 0x25261af82de928f 0x1f3a4a5c31706e5 0x23ec06888fd1222)))) (q (q (q (w 0x36c01080451282 0x24043c0804b0f92 0x8f247ec049008e 0x84404a490183ce) (w 0x25361a482de9283 0x253e1ab83590129 0x2546324864b0819 0x228a4a9c45d0ab9)) (q (w 0x22e24aac8370eca 0x9424abc2c10192 0x2566130826b0b86 0x1e024adc5e70ccd) (w 0x11c47e87a1019a 0x257628f867891fb 0x2282498c34b1261 0x11ea4afc64d0ca6))) (q (q (w 0xce4414496189c6 0x2054481846292c7 0x240e3d588a288c7 0xc5c3a14965862e) (w 0x224a4b2c93f12ca 0xc3440749678632 0x20de41b88a292d3 0x228a4b2c0cd12c9)) (q (w 0x2444481446388c6 0x244447f876c9207 0x23fe3a187530eca 0x228a231c4b508c5) (w 0x20da231c463107e 0x23fc06884631206 0x118e49382f701a2 0x20de40a87531145)))))) (q (q (q (q (q (w 0x1144b280cd08c5 0x36c02580970042 0x118e37e83fc8097 0xc3447fc64d0f09) (w 0x240e023804b127e 0x240c493c3190f39 0x240e023804b127e 0x186249fc3c70941)) (q (w 0x240c49e49658bfe 0x11c0258021003e 0xb42023c04911fa 0x19e2024c63f0672) (w 0x28c1ec404b8c52 0x119424548fd87b6 0x16fc2e285749207 0x28404f8370927b))) (q (q (w 0xf342d883c892d7 0x25be22c862292db 0x1cec34a49718556 0x25d62af857692e7) (w 0x25de2ff851f0cf5 0x25e631884730ae9 0x25ee34986fb07f9 0x25f605882810129)) (q (w 0x25fe45f83a90901 0xfc24c0c2130b45 0x1982030c061075e 0x3d404a43af8632) (w 0x7bc1da85869307 0x261e2d68586930b 0x7bc11e4989875a 0x1ae439886e49317)))) (q (q (q (w 0x68402c845a8dcb 0x1acc34986cd0e0e 0x89c11782750106 0xbd4160498d814e) (w 0x1bec39c86ae931f 0x114422c83fd00ee 0x264610082268df7 0x264e01b803905a5)) (q (w 0xb3a4cac5e30cc1 0x169a4cbc6430402 0x22f24ccc3c70b5a 0xb824cdc66d0c92) (w 0x114c1ee499d81f2 0x10b401483b6933f 0x7bc11e85850b0e 0xb943fb49a1930a))) (q (q (w 0xa641b683210646 0x26961d885869347 0xc8c3cf82eb0fed 0x269e1b9836d031a) (w 0x9924d4c0590219 0x26ae03881df0bbe 0x226a0b7c16f0271 0x10bc2c482991356)) (q (w 0x26ae085817d02a2 0x1ef44d6c18d0215 0x74c12189ab135f 0x34c4d749ab8f3e) (w 0x1f6c41489ab0032 0x1df417482e705ae 0xafc08b879f01b6 0x19ac427887712a2))))) (q (q (q (q (w 0x192c32d895f02de 0xa644d342d78182 0x1934408830f134f 0xea425284809357) (w 0x227c100859a935f 0x145c25083bd078e 0x26c623b85470c56 0x22544d7888309ca)) (q (w 0x21dc4a8866d0d12 0x220a4d9c639109e 0x141c28688951362 0x18e444689b309a6) (w 0x20a417387f701ce 0x217408580db1356 0x21dc4a8811100b2 0xcd416749b1909e))) (q (q (w 0x1ad404189b383fa 0x18e400386950d2e 0x26d615a80df01c6 0xc0a4dbc30d06dd) (w 0x5443178121061a 0x4861ca842f08f2 0x1a7e1fe869f0e01 0xc341b647018e2a)) (q (w 0x8ba4ddc2a11373 0x26d414e89bd83ba 0x18e40cc82d10212 0x1fdc3ed8895056a) (w 0x20a417382f30d12 0x1e7c00c81c31376 0x34c06680c90cda 0x1df4426877b10ea)))) (q (q (q (w 0x213c32488771162 0x270610682dc937f 0x21dc4a8864912fd 0x254a4bfc647109e) (w 0x22f645e81bb096a 0x254e04a807902a1 0xb7a4e1c5af0b09 0x16124e2c0f905e2)) (q (w 0x18d444f49c78b66 0x242e485889a9393 0x11ea4e5c0590221 0x63c4e549cd872a) (w 0x274619082dc939f 0xdca4e9c0f905bd 0x22c433649d58542 0x27661cd847a93af))) (q (q (w 0x11e24edc39b122d 0x15da4eec5790c56 0x27862af89df8bbe 0x5ba4f1c4e513b1) (w 0x66c08540c5818a 0x27960fa822682df 0x42a4f3c39b0af5 0x3e424e49e98a7a)) (q (w 0x27b62af857493d7 0xdba2ebc5d71175 0x1bfc1fe49ef831a 0x27c631c87f68dff) (w 0x119c23485d712f1 0x76c313862b0c5e 0x277423c847b03c6 0x103c426877b10ea))))))) (q (q (q (q (q (q (w 0x191c427887712a2 0xc3c4f745d78736 0x27be07d82e092f3 0x265a4f9c4530a95) (w 0x1e7a4fac2b50646 0x1df44278915139e 0xbd44d3882893ef 0xc444fb89cf0f3e)) (q (w 0x1ef42c481ed0fb6 0x266c458842b112a 0x193440886490cda 0x25442eb889b0bda) (w 0x266e323884f10ee 0xdca1b5c2a106d5 0x6344e549a78532 0x27e614c822e93ef))) (q (q (w 0x24540ea879f00b2 0x27ee3be884f0582 0x63419081210f79 0xb5c08882e502fa) (w 0x8b40ea81f50b12 0x17b43268811045e 0x19ac427887712a2 0x226c4cd89fb05f6)) (q (w 0x1641b282230bae 0x26e2090c6470f3e 0x48417587f70646 0x193440889fb0532) (w 0x48632385d71136 0x1fdc4fdc3231375 0x1f6c0f682c105d2 0x226c32688110242)))) (q (q (q (w 0x24ea090c6470bae 0x1643cf49fd83da 0xb041ca82f507be 0x27fe4fe87db0b12) (w 0x1643cf82f51229 0x27fc0ea829d045e 0x225422989fd0fb6 0x1df409088290d12)) (q (w 0x25442eb889b0bda 0x266c323884f10ee 0x175e17388c68243 0x231e0fa82010fee) (w 0x237c44f829d044e 0x160c2c485ad03aa 0x25443be85ed0756 0x48442e884f10ee))) (q (q (w 0xc841bf49158c8e 0x39c08582d102fa 0x18b400988ef0fee 0x19b42e7857703e6) (w 0x18dc232847709a6 0x226c111877d111a 0x1e7c01681d5122a 0xa1c1be499b8c8e)) (q (w 0xf1c2d5860f0502 0x27fe32486470b6e 0x231e44f88c701b1 0x217443b89ff1335) (w 0x7d448a82230242 0x21dc4ff4a018c8e 0x11da4ffc6470446 0x27fc4468a0388ca))))) (q (q (q (q (w 0x33444a87bd09ca 0x25443248a01117a 0x48442e884f10ee 0x75448a822703ea) (w 0x109433648bd8c8e 0xf1c46349ff884e 0xfd4501888d095a 0x19b4269842b07de)) (q (w 0x2174238864913ae 0x21dc4a889ff0242 0x1fda463c647109e 0x124c44f82e11322) (w 0xa043074493878e 0xf3408d85a3070a 0xfbc1fa84931336 0xb445e88c7085a))) (q (q (w 0x48442e877d0c92 0x89c0fa822f008a 0x21dc4a889ff03aa 0xff21fac647109e) (w 0x2fc09486310ac2 0x1a5437e800708d2 0xcdc04186b50d2e 0x14c02689b505a2)) (q (w 0xad431c81fd03f2 0xb9c17a87f70f3e 0x124e426877b10ea 0x2fc2ef82ff04d5) (w 0x1a5403b800708d2 0x1ad434986970d5e 0xcdc0c780830d66 0x7e44da82d10216)))) (q (q (q (w 0x21d415a863903fa 0x1a4e0ea884d0ef6 0xd441ba895301b1 0xb7406280c102ea) (w 0x14c34987f705c2 0x11c43be864b0f3e 0xe8c335802d03ea 0xfd4344889513ba)) (q (w 0x103c11782270926 0x2044427887712a2 0x245444d81d50c9a 0x18ac4ef40c58c8e) (w 0x1a5e272869388ee 0x225406280cd0f7a 0x89c24983f50d12 0x103c3268811045e))) (q (q (w 0x226c427887712a2 0xa740ea8647122a 0x8bc2498226818b 0x124e02989b487eb) (w 0xfd237ec1110216 0x314160829d03be 0x2544207864d1022 0x245444d884f10ee)) (q (w 0xa0c16f40c58c8e 0x4c06088c905c2 0x22f64f0889e87eb 0x226c0ea82e10426) (w 0xb0445c80c113fa 0x1f6c179884f0efa 0xd8a45cc647018a 0xe14465816b0506)))))) (q (q (q (q (q (w 0x1a5c44a48c785e6 0x8c446346978d12 0x1140be81108463 0x1a5c118823f070a) (w 0x1ef40ea88a30f3e 0x226c427877d12ae 0xbcc16088b913fa 0x191c32680c50fb6)) (q (w 0x168c4ba889e9147 0x228c156860f0bbe 0x1a5c11888770c92 0x1df44ab87bd03aa) (w 0x22e44fe889b109e 0x3143ed82f30582 0x22f2118c6470c9a 0x226c0ea82310b62))) (q (q (w 0x1f6c17989fd0582 0x191c090885d018a 0x17dc4c087f6818b 0xa841b6861b0646) (w 0x25d444f85b1061a 0x48442e864d1022 0x177c32380c51052 0x1a5e0ca83728463)) (q (w 0xd82451c21305b9 0xb8416e80f504fe 0x22e63268647041a 0xb3a45ec27b04a9) (w 0x18e445e81d303ea 0x22e43fb82b50646 0x20a432688110c92 0xc8c16748b98c8e)))) (q (q (q (w 0x227c3fb8643056a 0x8dc0fa820f041a 0x31c06780191172 0x1df4427806b05ee) (w 0x48442e864d1022 0x75432380c51052 0x18e416748b98462 0xb02463c2b50646)) (q (w 0x232e3fb88c985d2 0x193440881f5118e 0x8c40ea80c51052 0x18c06c49158c8e) (w 0xb844ab82370182 0x11c43be884f05d2 0x254e323812110ba 0xdc410182ab0d4d))) (q (q (w 0x7c11d85b1113e 0x42c08880e3008a 0x88c3bd8875031a 0x1fdc46383230f3e) (w 0x75445c891512a6 0x217406288290462 0x191c32688110242 0x90c18683008477)) (q (w 0x324069801903a6 0xad4191823b0f7a 0x1df448a89530fee 0x20a4427864d1022) (w 0x8c40ea8647018a 0x22f40e9423b9172 0x8d406480d30032 0x213c3be864912ae))))) (q (q (q (q (w 0x191c11d823103aa 0x6341b842358c9a 0x204419182350f7a 0x1e7c06288290c9a) (w 0x8ec14586471172 0x191c11881d51196 0x17b40f689c68463 0x8d4118889a846b)) (q (w 0x21dc4a8812110ba 0x20a2118c647109e 0x8c43ed80c51356 0x1ce435942358c8e) (w 0x1a5a11dc0830e0e 0xb743fb42438532 0xc8419181f51173 0x754153836d044e))) (q (q (w 0x20a43268811061e 0x191c11887db018a 0x22f632387bd046a 0x22e619083231171) (w 0x191c062836d1051 0x73418682991172 0x1df406480d30032 0x20a4427864d1022)) (q (w 0x191c11887db018a 0x20a245cc2bf117a 0x8c43ed80c5054e 0x26fc4db48bd8c8e) (w 0x314414864d1022 0x231e45c82c10c8e 0x7d411381df1215 0xb5c463832105ca)))) (q (q (q (w 0x8d43de80cd05f6 0x254433482c1117a 0x48442e884f10ee 0x8c43ed80c51172) (w 0x263431141218c8e 0xdcc0cd818506da 0x226c15381df061a 0x19b43cf85cf0bda)) (q (w 0x19243de88b1019a 0x1934408877b10ea 0x213c43b8951081e 0x8c43ed80c51052) (w 0xb0411a81210c8e 0x5cc09c40c59172 0x5e415883808243 0x156429c8087011e))) (q (q (w 0x63c41488950946 0x5ce0be8877031a 0x5cc118c0d50f79 0x24644ff842d0902) (w 0x220c45f89510c96 0x21dc324884f018a 0x108c24041738c8e 0x47424042358aba)) (q (w 0x108e216891885af 0x25440b9879f05ae 0x213c0628883117e 0x88c32388770c92) (w 0x1ef40c6882882e7 0xb5c3cf80d505e6 0x213c0628883117e 0x5cc3ed88770c92)))))))) (q (q (q (q (q (q (q (w 0x21dc4a884230c8e 0x191c0628883109e 0x5c4061813882e7 0x275c1bf843502a2) (w 0x63c0cd87bd1052 0xb5e0be8877109e 0xdfc2ac81790a71 0x128c0b9864b084e)) (q (w 0x192445f817d046a 0x21dc4a880c51106 0x225448c8647109e 0x220c45f817305ae) (w 0x213c43b8951018a 0x191c324864b0c9a 0x20a40c6823082e7 0x191c062888302e6))) (q (q (w 0x5cc068879e82e7 0x5ce32380c51106 0x31411ac0d11105 0x157c2cb42d78c8e) (w 0x25442f689188847 0x21dc42780c51106 0xa8434b44278c8e 0x22c617988e88d2f)) (q (w 0x1fdc0fa82e705c1 0x44402686fd044e 0x1dec43a810b01b6 0x1f6c0ef829d109a) (w 0xc4434b88291162 0x35c3de80190386 0x20443be80d50196 0x213c06288830c9a)))) (q (q (q (w 0x226c16b879f02e6 0x20a213c647084e 0x272c3ed46b58d6a 0x21744ea88291162) (w 0x24642168481095e 0x220c45f89510efa 0x21dc324884f018a 0x225416b879f02e6)) (q (w 0x8c20b9c647084e 0x193440881730622 0x5ce32380c51106 0xecc2c480cb11bd) (w 0x31444189510efa 0x19a43238877109e 0x1a2441442d782e6 0x36c44a89a3084f))) (q (q (w 0xb040e689a9139e 0x35c06580190622 0x193440880d50f7a 0x213c3be88e90fb6) (w 0x220c0b980d10f3e 0x42a45cc647018a 0x1fdc45ec18f01ce 0x12bc44688ef112a)) (q (w 0x22e442e89af12fe 0x21dc32488bf12a2 0x3443cf80d50f7a 0x32c00c82c1039a) (w 0x1df4062888301ae 0x25e245cc647109e 0xba441487f70646 0x26c43ed88b19162))))) (q (q (q (q (w 0x25fc2578895031e 0x1934408884f0efa 0x31444181730cd2 0x1df442788b0917f) (w 0x63421388949163 0x22c43ed89b1139e 0x204445c88bf10ba 0x1ef40b986690c9a)) (q (w 0x220c068879f01aa 0x63c2a54427818a 0x39c32282d09163 0x22fe10688ee9173) (w 0xf7a463c5170941 0x27b2465c05908a6 0x37c46048df8736 0x138c23b48e981c6))) (q (q (w 0x15942b388ba9217 0x246603583f0922b 0xb8416f82831259 0x254622a83dc925b) (w 0x198a382c70507f9 0x190c3fb495389d6 0xbb44974957913e 0x1aae39b86aa925f)) (q (w 0x16824bfc0df0219 0x39c08649818b5a 0x1bbe39b86ee9337 0x1a4639c8691000d) (w 0x268e23585190911 0x126a4d5c069047d 0x26d606d89b18a2e 0x262a3a7c74f0129)))) (q (q (q (w 0x114c311498b80c6 0x26fe232848c936f 0x47a4e3c065016d 0xabc49249d781f2) (w 0x27b61ca83ea93bf 0x28061a983510129 0xdfc1c281751249 0x28162fb88dc924b)) (q (w 0x125a4e4c6331391 0x17dc33b4a078996 0x2502505c3211413 0x250616f82dd01ea) (w 0x126a506c46508e9 0x1452507c5310952 0xe441dd4a118276 0x204428f88068777))) (q (q (w 0x18cc4f84a139012 0x1ae639886b893e3 0xd14372c6e50105 0x127e1e3849e942b) (w 0x188250bc62b08ed 0xd8a50cc44b0bee 0x1b3250dc089010e 0x67c50ec6b30e72)) (q (w 0x145c24c4a1f8106 0xf442444a218ed2 0x28740414a238a86 0x14a429288f2943b) (w 0x1d3e401874e944b 0xb7a513c0f90931 0x1a643634a2981fa 0xb7a34cc12d000e)))))) (q (q (q (q (q (w 0x138c32f46c781f6 0x17ec15488f29457 0x8aa516c6190c46 0xe6c1ed4a2f8402) (w 0x1a5634a80069463 0x14ac1fe88f10e31 0xd0e372834291e3 0x19d430d81630552)) (q (w 0x1b9633b861b052a 0x25ce00389730d7d 0x19d235cc6b90105 0xf1c48c4a338b7e) (w 0x28d6073848a9233 0xf1c2d04a3788ca 0x28ee2af85989473 0x28642ac4a3d8bfe))) (q (q (w 0x253c34385350d02 0x286632384268a6b 0xf2a081c03f0205 0xe4c1e443cb8726) (w 0xf361c983cc8793 0x183a29cc4470a71 0x1124306460f8892 0xee61c883b88c1b)) (q (w 0x88229bc4470a6d 0x10410e42218082 0x87e020821e843b 0x41207fc03f01fd) (w 0xfc0804105807e 0x110e22184608203 0x1b2037c03d00dd 0xe441db406d807a)))) (q (q (q (w 0x1186224897c876f 0x3ba076c03701d9 0x10ec22d40ef806e 0xf0601d83c088b7) (w 0xf121e1c03b0785 0xd402d43c58076 0x17601a805c80b7 0x14aa1d2c3890749)) (q (w 0x10fc296452b887e 0x181e22086068a5b 0x15aa1d3c389074d 0xe34237456b871e) (w 0x81e01c820688df 0x822102c0390409 0x1ac47c42098072 0x12615a804891f3))) (q (q (w 0x1824b6c39312d9 0x190c45740618966 0x1a9e01a86a6915f 0x265248dc9331235) (w 0xc5c34b49338632 0x24561c789148d2f 0x1bea4bec00d1341 0xdc47446fb8876)) (q (w 0xfd600a83f491d3 0x24924a0c2f11281 0xc444614925807e 0x263621d898c9187) (w 0x1a351c6a3000d 0x1a84003469d8d3a 0x1a8635b8082800f 0x20a359c6b30105))))) (q (q (q (q (w 0x1c0c1fe40838d76 0x11be388846e87fb 0x15aa35bc7250ad5 0x1ca42b546bb8e4e) (w 0x1c0e39c87168ad7 0x1aca388c7390e55 0x1cec36f46b38e72 0x1bb639d86ec8dbf)) (q (w 0x118a34ac73b0d29 0x1cec35b44638e76 0x1bd639b86f48d6f 0x1b52360c7370d81) (w 0x1cdc35d46d58e6e 0x1a76398869c8d77 0x1c3238bc7210e3d 0x1c84378470d8e42))) (q (q (w 0x1e39080068de3 0xff2041c7210105 0x1ba435643fd8e42 0x1b2e37486ca8d5b) (w 0x1a8a36cc6e90db1 0xe4400c46a38dd2 0x100620080188723 0x621c3c3870031)) (q (w 0x102400c43938726 0x1ba63aa80188813 0x6238fc8310031 0x20b400c47219066) (w 0x1c9e3e380188e4b 0x62394c84f0031 0x1eac00c472b9086 0x1cde42380188e63)))) (q (q (q (w 0x6239cc83b0031 0x1f8c00c473b902a 0x1e2e3c580188eab 0x623d5c84b0031) (w 0x542064019907e 0x36006840c802b 0x103200bc0170819 0xe2c1e0440d8eb2)) (q (w 0xf0e1c583c28783 0xf021e2c38b0789 0x10f41e143c1887a 0xf1621e83c48787) (w 0xf2a390c7610e41 0x11141e443cb888a 0xf3622283cc8793 0xe4a1c3c757070d))) (q (q (w 0xcc37443938086 0x1c7e3af871e8dd3 0x25b2206c7610819 0x1d743924759888a) (w 0x1c9e3a387268e4b 0x1caa394c77d0e51 0x1d0c398472b8ee2 0x1cde3ba87368e63)) (q (w 0x242239cc7690e71 0x1d4c39d47438eca 0x1d563a587548e77 0x1eaa3b0c73f0f15) (w 0x1db400c47658ef2 0x1db63228a368033 0x26321fac00f07e9 0x543a1478b82ae))))))) (q (q (q (q (q (q (w 0x1f1e2b186308f57 0x1c1434f846f0d46 0x1ca23f1c51b0a3e 0x205631989c90432) (w 0x20b61c3871f1181 0x20c614b85d311e5 0xac2419c63f059d 0x177c311483b810e)) (q (w 0x161421683b6907f 0xc343d248438b0e 0xa843114847862e 0x10f435e83c49097) (w 0x7e40eb822a909f 0x7f4146822c9213 0x188a4c6c8e912db 0xe7423d49a1853a))) (q (q (w 0x28fe0fc88e8946f 0x14aa520c2451181 0x7f451f4a438e3a 0x1440ee8024947f) (w 0x1eaa012c075073a 0x1644cf47ab802e 0x5c00a8730933f 0x5c00a87fc948b)) (q (w 0x5c00a8760948f 0x12451f82ce9493 0x292e19c863f056a 0xb024dcc2991371) (w 0x32409c4a4d83aa 0x11444794a4f82a2 0x294e2ef89e694a3 0xb3a52ac76d100d)))) (q (q (q (w 0x296631f8a5783fa 0x5c00a800d0e75 0x2976234847694b7 0x8ba52fc29d045d) (w 0x1cc1354a618552 0x37c05f4a638536 0x159c0e54a6588d2 0x14c4744a678492)) (q (w 0x8ba534c1110216 0x6640884a6b80b2 0x148c4794a6d80a6 0x112c3114a6f8a36) (w 0x291e0068a4694e3 0x190c100855f0b35 0x29d637a83c294e7 0x17fc33b4a778d42))) (q (q (w 0x18f44ae4a798c76 0x29ee1de83d892bb 0x29ba53ec5fb08c5 0x156253fc455089a) (w 0x186a540c5170896 0x7342c24a838bee 0xa14307821d0b9a 0x2a161e389990b42)) (q (w 0x16842d382850c1d 0x2a264ae87ec950f 0x11da545c283043d 0x14dc24b4a8d89ca) (w 0x73410f4a8f81fa 0x543aa4a918506 0x2a4e3f48017001a 0x2a560cd818d0f69))))) (q (q (q (q (w 0x5d4080c0c10201 0x43254bc2dd05c2 0x8b40fa82e101b6 0x2a6e0ef85769533) (w 0x1c1a54ec32912b9 0xccc3504a9f92f6 0x17dc2d04aa18662 0x2a3c24e4aa3877a)) (q (w 0xdc01a810c951f 0x29160068a44954b 0x21ba553c4651519 0x206c52d4aa98b56) (w 0x7d406d82e494b7 0x173c47281729557 0x137423b4aad8cda 0x1fc44f087f2955f))) (q (q (w 0x224455388889563 0x2ad619489789567 0x168a3d5c00d0f55 0x10da55bc22703ea) (w 0x2ae603883950896 0x2aee1d585ad0b05 0x186a55ec33d0cf1 0x19ea55fc5fb0ba2)) (q (w 0x11da560c6210a7e 0x15da561c46709aa 0x19ea562c5d10ac2 0x1b5a563c5490c2a) (w 0x19d2386c45b0e1a 0xdea564c5ff0c76 0xca453c4acb8642 0x5c00a8726959b)))) (q (q (q (w 0x17dc2d14acf801a 0x2b3e3e68ace95a3 0x11e4569c4e1074d 0x118a56ac46908ee) (w 0x2b142bd8ad78742 0x18c42b8847895b3 0x7640f0869508d2 0x2b1456b89dc95b7)) (q (w 0x1a5256dcadb15af 0xaf456ec4790746 0x2b6e56d862f0576 0xcec56fc6030ced) (w 0x186c2288a7c95c3 0x17942314a7d8c46 0x2b8e14e8a7d0baa 0x2af2572c1d7045d))) (q (q (w 0x2b540774ae78a46 0x1ae43768adb0d86 0x2b0c536804d0d6a 0x18c256ac10b0222) (w 0x19d2574c38d071e 0x118a575c441087e 0x28740d14aed8aca 0x55c0ac867895df)) (q (w 0x2bce20c83a695e3 0x1a54234847708f2 0x2bd635986b50dd6 0x3ba55ec1611579) (w 0x146c264497392e6 0x2b6a57bc46709aa 0x130423b4af99586 0x106448b4afb88ce)))))) (q (q (q (q (q (w 0x118c38e852b1406 0x6140b0810a95fb 0xa940cb837095ff 0x2bc455e810a9603) (w 0x1f7c34487ee9607 0xf145768630960b 0xf7423480e1072e 0x1644d4845307be)) (q (w 0x1a8457a86950dea 0x2b0c5748aa50d6a 0xa4c192836c95db 0x134077810c960f) (w 0x1bac36183a70002 0x2c2655286b30d72 0xe245168a3308c5 0x11e427085410a7a))) (q (q (w 0x28b65618aeb08ee 0x2b8a519c5ad1509 0x2b8435a8a2d071a 0x2b0c5528b0315d6) (w 0x2b4c48b4a2d8c66 0x2be45258ad51406 0x1acc37586b50c66 0x44402689cb154a)) (q (w 0xe341c48478950b 0x28b65168a8495a7 0x2b845698b0315d6 0x119c3184a858c66) (w 0x2b565698adb0ac6 0x924182813d04c1 0x29e209ec1d5053a 0x82416d82618642)))) (q (q (q (w 0x1a54026822b03ea 0x36405c80c1027a 0xb9c16081d5005a 0x4ec5708ad30586) (w 0x2c2e57d852a827b 0xce445c8b0d8cf2 0x2c14188813c961f 0x13452f413d961e)) (q (w 0x297e23c86950046 0x4f431782bb057a 0x1724231413d95a6 0x18c418284dd09de) (w 0x2b4c234812508ee 0x13bc2b484629623 0x15a656984770c62 0x17fc41283c71301))) (q (q (w 0x26a433a88170bee 0x119440f80ef0a56 0x26063198aeb0ad2 0x49c26e8afb0991) (w 0x51423b4b1388ce 0x2c462348b11162b 0x51423185c90609 0x280c31884ef0282)) (q (w 0x13408680ef08ca 0x2c3c58889810d2a 0x2c4c56d88231606 0x18cc5528ad315d6) (w 0x19d424385968283 0x8ac08685fb0412 0xe7402684631612 0x11e434a84ef0046))))) (q (q (q (q (w 0xad415d82bd08ee 0x2b6c0a0862d0c5e 0x2b4c0d1813d1626 0x1b5c35986cd0d6a) (w 0x1ae4361871d0106 0x2c0c5758aa515c2 0x734170413d8c66 0x2c4c2b4414181b6)) (q (w 0x3bc34a87b508ca 0x50400c80b90192 0x1a2417382c1005a 0x153424c414195a6) (w 0x12a441283c707da 0x18c440f83950abe 0x11a40708af508f2 0x205c06d8ad3000a))) (q (q (w 0x245c56a8af2860b 0xc1407786951406 0x1ad456981410d1e 0x1ae436186b30dd6) (w 0xaf434a4141960a 0x13452581410576 0x42c4e58111008a 0x2b8435a8a85027a)) (q (w 0x2c0c5528aeb0cde 0x1b4a09ec63315a6 0x18c410485730d6e 0x71423480df08f2) (w 0x1c6458782088283 0x77434a43058da6 0x2b4c0a0830509df 0x1a543694141838a)))) (q (q (q (w 0x11e41048023060b 0x50431782b5057a 0x8bc2df85ff038a 0x2a94311822d0c42) (w 0x29b403f8ad31606 0x44405380a5021a 0x4f40a0c63300a6 0x1ae429d8afc827b)) (q (w 0x2b842fd868f0d6a 0x15363198aeb0cde 0x245c23b841909ed 0x1c4c38e852b08ca) (w 0x15a657d86b30d72 0x13de34f871509ed 0x172623b841908f1 0x19dc5808afb0a99))) (q (q (w 0x4f41b283290cf2 0x18cc5528b0315a6 0x415e8aec827b 0xa7430d454d800a) (w 0x118c2e285c10d6f 0x2b0c56986310b92 0x114427085428e27 0x72c0fc83468e2b)) (q (w 0xd1e09681d7060e 0xd1c4e783a71221 0x2b0c5698695049e 0x8b2127c6c5154a) (w 0xc1c1658347853a 0x3bc0c7812d049a 0x93c026810d0222 0x1194296871508c6))))))))) (q (q (q (q (q (q (q (q (w 0x1b1456187130c56 0x93e5528ad315f2 0x93c31782bb14bd 0x1bac5698af90a9a) (w 0x1ad404186e70d66 0x2a9435c86c30e3a 0xc1e2e48462849f 0x153643a86851031)) (q (w 0x9dc35d8571044d 0xe9a362c2950c02 0x188430d84530ade 0x25ec37f86eb0d8a) (w 0x170430d46c5852a 0x18c42e0c6c50b8a 0xa540028001057a 0x7dc0e382268d8b))) (q (q (w 0x134011822e838f 0xa540e385c08dcf 0x114c2e883a6838f 0x1bac2fe86210c36) (w 0xaec34d86910dfe 0x1b1437381c70c62 0x2b0c56984790b92 0x89a0e3c295154a)) (q (w 0x2b4c35181f703ae 0x8b40fe80ee8b83 0x170438246c5821a 0x186a2e0cac315a6) (w 0x26062fe87138baa 0x1b1438a804d0b81 0x71c23284690a5a 0x1afc14a8aa51586)))) (q (q (q (w 0x77c11341c78e32 0x1b162ef861a8b83 0x114c11682770c41 0x11ea38ac29500b2) (w 0x114427086230836 0x10ec21f854894bf 0x2b560ef8ac4950b 0xdca56dc2a706e1)) (q (w 0x2bb60cd82a7061a 0x11ea579c7330c0d 0x188c57ec4130822 0xc9c0c28ada9603) (w 0x10ec2208620961f 0x241648288289623 0x2c5e34286891129 0x31258cc1970221))) (q (q (w 0x14742a3413d827a 0xdc01a810e8a3b 0x2c762b3859a9637 0x1f8258fc4d50a8d) (w 0x8aa590cae9056a 0xca44dc4b2380b2 0x1ad42fe86fe964b 0x1d82593c6950d36)) (q (w 0x8b2594c0c901a6 0x13da00fc227003e 0x13de57d84770b92 0xdba595cb250189) (w 0xb72596c30f032a 0xb045948b2f839a 0xc8419c878305ce 0x29f422c86b49663))))) (q (q (q (q (w 0x23f43c64a7d8c46 0x7a42c48abb072a 0x1bd41e285df0f32 0x5c20786ff14de) (w 0x1e443c7873d0f12 0x19243cd86890f2e 0x23f659485cf0c96 0x1b34270819f0a95)) (q (w 0xaa430a86b314de 0x25742fd88fd14fa 0x2cc433c867714f2 0x1e3c39e87890efe) (w 0x1e5c3198ae715c2 0x89a0cfc7870d12 0x23f60fa86cd83aa 0x1e0c17382dd0582))) (q (q (w 0x152a598c3210672 0x18445378b338326 0x2cc433c86770bf6 0x1cf43c48a7d0836) (w 0xa745738ae10f1e 0x2b0c0cf891109ca 0x1e1c34487970c66 0x192c524419f818a)) (q (w 0x67a524c7910c92 0x82209ec13d1656 0x164535822d038a 0x1a9436a870f08b6) (w 0xccc19782a71542 0x2cae0298b18833f 0x186c57e85ff033d 0x67e19882a70c46)))) (q (q (q (w 0x162459ac1d514d5 0x1b9c2ef880b074e 0x118c2338479072a 0x1fec2b486750bf6) (w 0x1d3440086b50c66 0x192c3248a47081e 0x252a59bc8030b9e 0x67c59b8b39831a)) (q (w 0xcc41998aa10dde 0xa9c59588010e9a 0x19dc3018568833f 0x2b6c0c2818d0cf2) (w 0x1d34347853b033e 0x18cc33783651002 0x67e3c280c51656 0x61c59bc15f0215))) (q (q (w 0x32406987fc9677 0x1d3457186b4967b 0x1a1440888010ff6 0x2cfe3fc86891012) (w 0x7545a0c2e70581 0xcfc11387dd1687 0x1a144088b3f04ea 0x29b459d829d0ff2)) (q (w 0x1fe434488091586 0x17ec2078a6e9677 0x192c33b8679148e 0x1fec3a688030c92) (w 0x7642bb4b3f9002 0x2d1e2918678968b 0x29b433b8603167d 0x1a144088b3b0c66)))))) (q (q (q (q (q (w 0x67c3fc86891012 0xcfc35a419f8f0a 0x4f40cf4b3b8682 0x67e0cd8372827b) (w 0x14bc2ac4b3f854e 0x2b4c5618ae28a5f 0x2c0c57581410d6a 0x2b8e3198ae1154a)) (q (w 0x272c2318b1315dd 0x186c57e845b0bf6 0x1c3c35a8ad30c46 0xc1a5a4caa50d4a) (w 0x2bec29585fb08ca 0x2b4c57586790cee 0x173c14e8b489697 0x2b8c5a583290cda))) (q (q (w 0x50435287230d6a 0x2bac5818aa515c2 0x2a0433c4ae38c66 0x2b8c0624a818c46) (w 0x2d3631b890295c7 0xa3433b8277044d 0x62c0884b4f8676 0x284c244418b80a6)) (q (w 0xf1c1f388070aba 0x18ac55b85ab077a 0x20342fb87ff03ea 0x186c53582270aee) (w 0x202c14e81df155a 0x19b44ff85cf0bda 0x192c0b98a470c66 0x2b8c40186470c92)))) (q (q (q (w 0x15643cb4a13827a 0x28c33c851714de 0x188c1178b3113fe 0x1cf43c4829d0be2) (w 0x192433685cf0f1e 0x345244aad969e 0x292632586490f22 0xa740ef8abf1559)) (q (w 0x292420785ed0f32 0x19b43198b250f0e 0x4f45098785018a 0x2074576887a827b) (w 0x1eaa509c6850d06 0x2d043f547ab90c2 0x7540f08a4b155b 0x1a8255bc85f106a))) (q (q (w 0x11641d28ae38dde 0x188c53586e708a2 0x1a2443d8ae7053a 0x77c40e8b4f0af6) (w 0x18cc42f8763164a 0x2bb62e78a131106 0x21ec5708ae714f9 0x12fc592881d0d12)) (q (w 0x19242f687ab053a 0x1d8c2e78aed10fa 0x220c319885f106a 0x29b455b44bf9426) (w 0x19e417389d0956f 0x14c5258a6f0fd6 0x89c11781f5009a 0x217c41a8763157e))))) (q (q (q (q (w 0xb9c3f54aed95c2 0x19e4190833906f6 0x2b1414582a914de 0x20d43b18ab715da) (w 0x2ade3198ae110be 0x2142576cb251105 0x232e1ca83ab1196 0x16b434d81fb10fd)) (q (w 0x14c42880b90d42 0x8bc5358743009a 0x7540f881e9044e 0x2b9c46585890b06) (w 0x21ec55b887d15c2 0xa74576881d0d12 0x217c41a8763100a 0x1eac20788830c66))) (q (q (w 0x284c25f86490c96 0x2c9440e44bf900a 0xe9419e8ae29197 0x15ec33c804d00a6) (w 0x145c570822f14d6 0x77c55b887b0ab2 0x103c4ff85ed10fa 0x192432587ab053a)) (q (w 0x19b42e7885f0ec6 0x5cc592881d0c66 0x20143c984bf0f26 0xc3c470413d827a) (w 0x3400a8764897f 0x1ad242fc873002e 0x284e30d8ad904ee 0x9dc11dc23b08b5)))) (q (q (q (w 0x1a6a55bc61b0c46 0x16440fd8631057a 0x1a8439986070c6a 0x2fa2c8c2770106) (w 0x1a6c08482bd0252 0x1acc19281f706e2 0x188422d870b0e0e 0x8bc02680530b22)) (q (w 0xfdc1538a6b044e 0x11a423c40bf87f6 0x17442b987050d46 0xd5416f41298bba) (w 0x36c192c2e703ef 0x150437e810b0fea 0x1144593846908ee 0x21243bb861b0c46))) (q (q (w 0x4a4311845910e2 0x21243bb81e103b2 0xd5416e412990e2 0x7f43fa857385ce) (w 0x284c2ee84630d6a 0x89c11781f500a6 0x21243bb8129158a 0x374085412990e2)) (q (w 0x38c19287f48b23 0xcdc168432581b6 0x61c192810a8ba3 0x2c0a509c6871126) (w 0x284c4508ae38c66 0x2c24427899e9427 0x18e431a85c908f2 0x29b412786270c6e))))))) (q (q (q (q (q (q (w 0x22741ca8986849f 0x261e313863508f2 0x181a0e3c463038d 0x77c30d8975158a) (w 0x1da576c29d0bbe 0x934131826703ba 0x99e14e83f90baa 0x8b2580c5e51601)) (q (w 0x1644d48aab9556 0x2fc23c81dd074e 0x2cfc580870508ce 0x1bac35289b90642) (w 0x2c94041873315da 0x2c3c35986af04ce 0x12fc1b98197160e 0xc8c3fa830d053a))) (q (q (w 0x21c442487771372 0x2ada133c79d017f 0x18941d086b515f2 0x15dc2bd827700a6) (w 0x186c5358227045e 0x12fe14e85df03be 0x22740ea89e51331 0x18dc31a89871116)) (q (w 0x17f62fe861a930f 0x261c0e3c981038d 0x93c561871510b6 0x209c33786871126) (w 0x212443884bf1132 0x1c5614e8b010eee 0x2bbc37389cb074d 0x1c142338b1308f2)))) (q (q (q (w 0x1a945a486eb0baa 0x2b840a0853b0d66 0x1c54450868b0c66 0x21c425f829d1602) (w 0x209c50987771092 0x1e74440880f04ce 0x8241164267827a 0x26060c2836e8e2b)) (q (w 0x261e2fb8a391115 0x2fe3ce80bf101d 0x1da509c30d13a9 0xf042cd44218842) (w 0x2be6298855895db 0x1a82555caab021d 0x2fc4404b03832e 0xb9c1bf40bf827a))) (q (q (w 0x18e4587c7f51613 0x2cc631c87f506aa 0x1ddc09481c7049d 0x228441388711092) (w 0x12fa094cac314be 0x71e43888490eee 0x175423c846708c5 0x116c0268623074e)) (q (w 0x93e58089cb0222 0x15741e785310975 0x188c225845b0ab2 0x2bbc58984630baa) (w 0x1acc3778707049e 0x93e58086a10d6a 0xcd61908335161d 0x1a0225fc3551611))))) (q (q (q (q (w 0x39c140888b0a62 0x253c08680950702 0x21cc04b80530a6a 0xcd452b42818ef2) (w 0x1fd415a8281049e 0x21243bb8881097e 0x224c413879d10e2 0x4a43ce8881038e)) (q (w 0x1e7441388a11662 0xb42094c29d1102 0x42c3fa8157056a 0x2cc40948325097e) (w 0x4a63ce88271142 0x21c40a088491459 0x2c3a0e3c63315c2 0x71c5a583210672))) (q (q (w 0x1ae438e86b5104e 0x1ddc3198ae10282 0x12a442d414190e2 0x14a402c85571116) (w 0x19e4449810f0a2e 0xcf455e8ae715e2 0x220409486330282 0x28fc16841298f3a)) (q (w 0x7e41134141859e 0x1344de41c783ae 0xa060e3869b049f 0x4f440780bf0251) (w 0x245c07740bf84ce 0x1a9c36080010042 0x17e42cb40018d42 0x4f64b58b188253)))) (q (q (q (w 0x1a3c33c853b0ad2 0x2b841948ae3156a 0x1f2c062866f0c66 0x1e041b287d90e8a) (w 0xb3c53c820684cf 0x400182b50672 0x1b54088810b0d4e 0x63198ae10d42)) (q (w 0x1c9c56b81e90fa9 0xb0406480d303aa 0xe3e287cb05ce 0x1f443eb8517127d) (w 0x39c53c867901b6 0xc3df83390092 0x1ad4000818f0f42 0x2b9c57087450f96))) (q (q (w 0x63e48ac30c66 0x18842ff893f0fad 0x147c05080db0fa2 0x1524088810b0a2e) (w 0x1f2400084590332 0x19dc19c87be8003 0x29bc3d085fb0006 0x27cc2a484e109ca)) (q (w 0x1f2c35a84530f8a 0x18cc5738ae10e8a 0x42442783dc864b 0xce402480e714f2) (w 0x63c3d080030f7e 0x1d143e586b5064a 0x114c3198ae715c2 0x66402a81108007)))))) (q (q (q (q (q (w 0x1f0c56180010006 0x1a1434487db0fa6 0x1e043ec82670f86 0xca44dd40018f9e) (w 0x1f3a133c1730007 0xb9c3df4325818a 0xcd6190833906fe 0x29bc57382a314f9)) (q (w 0x17ec2ac87d30a36 0xcd433c86770a2e 0x173c567840f13fe 0x1f2c33686490c96) (w 0x18cc57087c50e8a 0x1f6413387c3064a 0x66c50940018002 0x2fc00087c084cf))) (q (q (w 0x2a9456988f28003 0xcd62d68584864b 0x173c32e89cd0b11 0x1a3e2b18b448a6b) (w 0x44423d804d074d 0x264c3a447cb9396 0x1b9e37383a692d7 0x26ee3118a6b08b5)) (q (w 0x26f61c6838908e9 0x284e15480a70c45 0x197a516c05908b5 0x297e2768a578bc2) (w 0x1ed406480d30031 0x2c060ad830295c7 0x13d2584c3131329 0x17ec33b44f58e02)))) (q (q (q (w 0x2c3e02c83da8e03 0x2c660c380e3021d 0x2598c28b0c35 0x65c1b94b459612) (w 0x23ca152c2a51693 0x19da5a5c76b107a 0xce433b4b4f8c0a 0x2d4e104822896a3)) (q (w 0x2d561d181e113b9 0x2d5e33083190ff1 0x25acc2190b45 0x25abcb4516ae) (w 0xdb25adc7f90632 0x2149c2930662 0x26ea5abcb570bc6 0x8bc38489bb80a6))) (q (q (w 0x13b414e81df15b2 0x20043fd84e309b6 0x1b341604ad98cbe 0x1b3616182e70412) (w 0x2d7623482b90c61 0x1aec36687dd0502 0x2b9235dc7fb0e9a 0x1c2435d81d71376)) (q (w 0x1c1437f84630db2 0x186c2fd85ff0c06 0x1a1c4088633053a 0x138c26d84ed1012) (w 0x197c56c88010ff6 0x38c08546bb8bc6 0x2cec56f88f28d9b 0xb2c11649bb88c6))))) (q (q (q (q (w 0x435d8b5695b3 0x1aee5a28785100a 0x1a6a5abc3130cc1 0xb725afc6ff0ac6) (w 0x17f25b0c22703ea 0x18ac2cd45fd852a 0xad407185d096c7 0x26ce15a89b28ba3)) (q (w 0x4325b2c5610ae9 0xc5446b4b6782aa 0x9dc138822696d3 0xaf4234863096d7) (w 0x1f1e15d87c6857b 0x2db606980c90e85 0x2dbe0298a130221 0x151a5b8c4eb0f61))) (q (q (w 0x2d6a0aac15502c2 0x29543ee4b5b968a 0x295628b84bf0a62 0xb9c3ee8b6f1675) (w 0x19e4231832106fe 0x295440886330bf6 0x112c40485590a2e 0x188c30d84e309b6)) (q (w 0x297c2f1829d0cbe 0x201440087fb0e9a 0x1aec0008b5b0f0a 0x1aee0008995168a) (w 0x29563dc80c90e6d 0x198a5a2c8671695 0xfa42ab4b4b89c6 0xce44cb4b5b8ab2)))) (q (q (q (w 0xa2c5404b6f856a 0x2a061bf83850642 0x23d25b9c33912b9 0x188c30d845908a2) (w 0x2be63438af891eb 0x1c925bac0fb1289 0x1d525bbc7ad01a6 0x29525bcc7a301a6)) (q (w 0x1c1252ac7b901a6 0xc0c2e1812d0d96 0x2ee18180bb0602 0x15d4096c62b08e9) (w 0x1b2e142821c8b87 0x19d25bdc5e71535 0x2a8e31e84891546 0x2df631e851f0ce9))) (q (q (w 0xb525bfc531092d 0x1bb43544b8181ce 0xae434a4b83874a 0xa744c84b85856e) (w 0x11b445d4b8783be 0xbac1704b8988d6 0xb7c10d89829717 0x260e1778a0105ba)) (q (w 0xee25c6c04d0221 0x3fa1dcc481005e 0x1af41e04b8f82d2 0x1af62cc859703fe) (w 0x2e461e086f50dfd 0x18825c9c02d01b1 0x1bcc1e04b9587aa 0x11a42cd8b978d2a)))))))) (q (q (q (q (q (q (q (w 0xdba5ccc62708ca 0x291a5cdc32d0312 0x2e7640185eb0bda 0x42a2c5c42b0b15) (w 0x22bc4744b9f831e 0x2e8e32485f09743 0x6c45d2c2af0709 0x2ea60cd8370974f)) (q (w 0x165a5d5c4530c41 0x189c0a04bad877e 0x18bc2454baf8c5e 0x29425d8c0e71172) (w 0x18ac2cb4a5188b2 0x11414582369767 0x2ede06d8498976b 0x47a5dcc39907b1))) (q (q (w 0xdc25ddc22d008a 0x12225dec331052e 0x1abc03b4bbf88ca 0xc8433d40778d66) (w 0x30407f46af85ba 0x2f0624e849702ee 0xb925e1c4530a91 0xc641b64bc58432)) (q (w 0x18ec2ff8422978f 0x2f261df83dc8847 0x2f225e5c33114f1 0x25925e6c05708ae) (w 0xb411e4bcf88a6 0x17ec4794bd1804e 0x20c43304bd38c06 0x2f562e986609063)))) (q (q (q (w 0x149431e85ff0ce9 0x2f660b482de97af 0x23ca5edc0db05c1 0x23ca5eec5210a32) (w 0xdcc5cd832b033a 0x135c3314bdf86da 0x2b6656c810e97c3 0x190c07383bf137d)) (q (w 0x2f96317848c97c7 0x151a5f3cb850d69 0x8940864be989c6 0x7f40fc88c097d7) (w 0xb040f28b3c9183 0x135c2738830967b 0x15225f6c32d0cc6 0x188a5f7c0a3013e))) (q (q (w 0x28e25f8c0a10146 0x2525f9c9990d96 0x26644034bf5834a 0x2fd60d88bf497ef) (w 0x251a5fcc6d50d41 0x1bac1d2494785e2 0x14645114bfb8d22 0x136428d854297fb)) (q (w 0x173c269866c97ff 0x300e26f86629803 0x280404a80f505c5 0xb8e17c82af055a) (w 0x2d7a2ccc5ff0b31 0x114c2a14b5f8ac2 0x136428d8546980b 0x30263168576980f))))) (q (q (q (q (w 0x302e23c862b0ae9 0x12825f5cbeb05a5 0x102439c8393007e 0x303e1888302981b) (w 0x1282608c1e90581 0x217a609c445088e 0x2d2a60ac64d0cae 0x14d6271865f0a6a)) (q (w 0x16a62d883c70b51 0x305e25185050771 0x169a522c7af1489 0x79e0f781e70726) (w 0x7be11c80ad0479 0xf2a60cc4f11405 0x9c08f459f8b3e 0x306e10c82e0804f))) (q (q (w 0x1faa034c0690481 0x178c3f787f51456 0x28f631d8a3c983b 0x18fc59d8b470d69) (w 0x307e2ed8974968f 0xe42610c34906f9 0x28ea611c4810196 0x2072612c5ff0c7a)) (q (w 0x7d43574c278542 0x1abe28f8c250bfe 0x2de2612c3191285 0x1e8c06482c103ca) (w 0x1cac06487b69853 0x7940f587289857 0x28e45028496985b 0x84c1704a05878e)))) (q (q (q (w 0x18c1d883ee985f 0x2d8e5b1848c80c7 0xace11c81ef0565 0x30c601f804105c1) (w 0x30ce2fc824d0b95 0x30ae3db80d31855 0xeda61ac0db137d 0x5d416e43b7805e)) (q (w 0x11542a4417585c2 0x30e607d84a0986f 0x168a45fc013117d 0x17fc5be4c3b841e) (w 0xdfc1568bf4987b 0x143c33642ad86fa 0x8441ad82dc987f 0x7bc037823c9883))) (q (q (w 0x2804514809480df 0xf2602183c883df 0x197a477cc3111dd 0x16bc2d34c438bb6) (w 0xab45d38a00988b 0x177c148861a988f 0x262e2d9898a9893 0x2e4628f851b1721)) (q (w 0x244e10985b11225 0xf9e25083e70935 0x1a2625c34905b9 0x84c6224069855e) (w 0x2ece5d9848c989b 0x187e05380a50c3d 0xfb25d9c3bf1765 0x221a248c4950922)))))) (q (q (q (q (q (w 0x2bc0364495987a 0x2be265853880db 0x132e029804d17cd 0x1be438283c10251) (w 0x4a623384690d46 0xf321e5c0430795 0x10c3ac43cd8086 0x1d6632a8c148a73)) (q (w 0x291a2cfc0410b3d 0x2c5c4824a479006 0x2c5e0668b28920b 0x27c2594c0d516d9) (w 0xec4274815902a 0x18e2d98062909f 0x2992005c00b07e9 0xaec53343f58572))) (q (q (w 0x299e2d68bf294cb 0x254a1afc35f17b1 0x4445f4b6d862a 0x79e2d781e6917f) (w 0x24b24bec98b12f9 0xe345c4492d9862 0x2e261c48bfa9317 0x2e425f3c2ed188d)) (q (w 0x10fc5374b91887e 0x20b6374882c94df 0x2e02512c43f1449 0x190c45b4b818c8a) (w 0x2ec63228bb0916f 0x23025d7c38d175d 0x191445648c18072 0x2f7621f8bdc915b)))) (q (q (q (w 0x2f4a528c43b14a1 0x10fc53f4bd38882 0x132e01a84ca94ff 0x2c9a5f9c46b17f9) (w 0x18ac5cc4b278882 0x13de21f84f69733 0x15a247acb1111e9 0x2c4455b4569887e)) (q (w 0x2fb61b38bec956f 0x2bd24ddcaeb1375 0xaac4184af595a6 0x2fee60e87f49063) (w 0x1f8a372caeb0dc9 0x100c2fa47e3887e 0x10c2d244038bde 0x194452345ef8082))) (q (q (w 0x2e422fac6530c9e 0x77c4874aeb8716 0x2e461c68b98921f 0x2ada27bcad309ed) (w 0x18fc4dd4ab78072 0x1f8e57487e29377 0x682568c1f515a1 0xbbc16f4a1d943a)) (q (w 0x2e6602c810e95d3 0x2ff635c86c301dd 0x305627e85091525 0x30760cc8053021d) (w 0x311e33c82790ce9 0x1282627c39b1815 0xe6c4874c518796 0x1bee37d826498a7))))) (q (q (q (q (w 0x188c04e841700ed 0x18cc5708ae704d6 0x1a1451587f498ab 0x1f9c3a48c550fee) (w 0x1f9e14e85df0fba 0x146c57b82ff0cf1 0x2b84573862314a2 0x1a143fb89f1158a)) (q (w 0x1f843f383130fea 0xa742ef87dd0e92 0x1f9e158837a85ff 0x1fd462ac3131285) (w 0x2c163ee8365160a 0xbfc62bc3a313b9 0x138c33242ff8276 0xbfe17f8b0498b3))) (q (q (w 0x2c1618985df18b1 0x1f7458280c50fe9 0x14bc5274c5b8cde 0x14bc26986648a5f) (w 0x1fbc06287f50626 0x2ac50d866f18b6 0x9fc1588087016a 0x1f742ef838506fe)) (q (w 0x2de460887f105fe 0xb040ea8c290f7e 0x2a22055c13b0192 0xc8453c87f3127e) (w 0x147c31e84888a5f 0x16ac3f683bd08ca 0xdf42308ab1127e 0x314c29b87e50a5e)))) (q (q (q (w 0x2c143fb87f50c96 0x6d407f87ef18b6 0x1f7417f80ab034a 0x73406681d50e96) (w 0x1fc461487bf0582 0x4ec0648b791822 0x52c1a5830a8157 0x19345fd40ff97ea)) (q (w 0x10da17fc53b08e2 0x277421bc39514e2 0x19545498c15029a 0x1e449844618cae) (w 0x2a4c230830b02a2 0x195432b8403182a 0x3fc17f87ef0c9a 0x1fc414e85df0156))) (q (q (w 0x2de43df81cf1822 0x32416081d51852 0x1e609d874b0fd2 0x1e603c80d50fd5) (w 0x150a055c3770d75 0x3fe28d86750c22 0x254217fc3391065 0x176c2bd446180ae)) (q (w 0x20ce56083708a5f 0x254632a86530c1d 0x293e3168625059d 0xb72459c4651165) (w 0x45e10c8bc5022e 0xb3616a86290599 0xb560f083a30a5d 0xab2538c1090459))))))) (q (q (q (q (q (q (w 0x223a544cba71262 0x248a24ac897092a 0x1a143404a9385e6 0xae406f82d29563) (w 0x2c1606b87209583 0xb8401680c10e41 0x2de617489230582 0x118c147829f0d69)) (q (w 0x2f1614f88f2974f 0x111c22483550d01 0x305606d84a097f7 0x1a0460982d90b55) (w 0x21dc43787e910ca 0x18cc31a86390c6e 0x304e22284470892 0x166a5c9cb931681))) (q (q (w 0x132c0864c5b890a 0xbfe15a82fe98bb 0x317e22284490b55 0x11240fa82011551) (w 0x248c5824aa9888a 0xb32582c2f30196 0x6743524c618402 0x3196028822e98c7)) (q (w 0x13ac633c31d0cc5 0x7460e8821c98d3 0x16a10ec51f11d9 0x1a3c1044c6b8d56) (w 0x21bc0fa85aa98db 0x11142248997059e 0x31c60ca8ada98df 0xca4639c64d148d)))) (q (q (q (w 0xffc63ac64710ee 0x200a63bc405080e 0x2fe41044c799372 0x21cc3268c7898f7) (w 0x101420383ff18ea 0x63c2a34c7590e6 0x31f628f890298f3 0x280a63fc64d10e5)) (q (w 0x7345a04c8189a6 0x29e419082dd043e 0x206c11180930b1a 0x21cc323887718ea) (w 0x75414e82269907 0x21bc62f81f51682 0xb9c63a881b1906 0x21da641cc751036))) (q (q (w 0x112419083391562 0xad46378449888e 0x206c64187e90c72 0x21cc639887318ea) (w 0x2ac6202840707fe 0x2ac4637c4f10cbd 0x31d6061813698e7 0x21ba641c4050122)) (q (w 0x186c0fa85ff18be 0x75414e85e3044e 0x17ec54f4c859562 0x186c31184db08b6) (w 0x20bc21c865f1456 0x14c2f18ab114be 0x7d414e822d00b2 0x2184069872103a6))))) (q (q (q (q (w 0x320c09a8c8501aa 0xffc2fa830910ee 0x4d617e87911562 0x2ac2184c8c105a5) (w 0x4d421cc8031612 0xa741b64135819a 0x20be1538bc68beb 0x2a7e319865310ed)) (q (w 0x1014048813518e9 0x17842798666826b 0x21846398a4498eb 0x101c1ff80cb0192) (w 0x31ce55885e3080a 0x2ac418c89951561 0x34c0e687209907 0x29141738b4105ba))) (q (q (w 0x2fec343886916da 0xffc401865906aa 0x2ac432d8405080e 0xffe641881b18e6) (w 0x320c40d8c851681 0xffe1ff865310ee 0x1e4425080e710c9 0xb0416682f501b6)) (q (w 0x111c18583211552 0xffc3f48135088a 0x74462f41358872 0x21bc1118093026a) (w 0x178c14e861b0bfe 0x10e4329887707fe 0x194c43b8c851562 0x320c40d41358872)))) (q (q (q (w 0x17843334135826a 0xffe1df848883a3 0x197a09ac1350f99 0x27f409a44058bc6) (w 0x10e6499881b080f 0x1c822f0c4f118cd 0x1ebc06480d31246 0x2c1432f886109e2)) (q (w 0x206c09a82f30bb6 0x10e621c886b1266 0xb723d7c8a30269 0x21aa3e6c13505da) (w 0x1f340fa8a3b080e 0xbb43d7886f0bfe 0x21cc3238877026a 0x33c39044078872))) (q (q (w 0x1c8609a8a93018e 0x22e41688c1510c9 0xad422487210f22 0x10e44398445088e) (w 0x1be2203c4070fd2 0x10e463f44458d46 0x101e2038803088f 0xd8a224c1d513c1)) (q (w 0x19bc04982c318fe 0x1c8621c8091080e 0x29e4437821316f1 0xc8409a87210fd2) (w 0x11645994407880e 0x1e4632388768e43 0x101e21c8873080e 0x172a3e6c0a30c41)))))) (q (q (q (q (q (w 0xe541f748618bf6 0x10e463b887287df 0x21a60cd89d490cb 0x219640d886506d9) (w 0x21ba435c32306d9 0x19bc56683610f5e 0x200c40d80930122 0xa8418688648123)) (q (w 0x101c40d84471006 0xbf404887908127 0x4d4174843910e6 0x200c43b87e90d0a) (w 0x2a7c60986330c72 0x246049843910e6 0x24e2a384130a91 0x4d631285df1535))) (q (q (w 0xb7a203c4a5114d 0x2a1a21cc37706ea 0x25f403744478c92 0xa2c120479183ce) (w 0x1fa601784808f5f 0x2a3a3c8c5af0f21 0x24404a48038796 0x206e0488930812b)) (q (w 0x24b2432c09111a1 0x2444a0486f8122 0x21de048892490e7 0x2802468c091129d) (w 0x24400b49258122 0x560488014802f 0x260a006c0910019 0x2445fa492d8122)))) (q (q (q (w 0x25060488be69263 0xab20f7c09103dd 0x24417142ad8122 0x253e04889de85c7) (w 0x14b2048c0911511 0xb6a4bec54b0982 0x57c08749838642 0x21ec28587b093bf)) (q (w 0x29161e584969403 0x2a2601f80430939 0x1cda547c21911dd 0x2a7e00a8017001a) (w 0x103400a80170721 0xed61da83b31553 0x5400680170031 0x2222582c50d1563))) (q (q (w 0x1622599c6350c6e 0x14e42d14b798bd6 0x18fc3c145398b56 0x18fc3f94be78f3e) (w 0x255e4ab8bf58c76 0x24025fdc0670129 0x8642d34901841a 0x181c00387329827)) (q (w 0x5400b872a800f 0xa5c1b64c15801a 0x6a404a42978656 0x84c17141a9836e) (w 0x252607a894885c7 0x161a62fc03918f5 0x4c5474c73805e 0x2ee58080ba951f))))) (q (w 0xb924fcc1d513f1 0x2cb21adc21b06b6 0x8645c54b018652 0x31c06781190032) (w 0x31ee0c4854698ef 0x198a63fcb4b0f75 0x10f453b4c838636 0x30de0c98c3694ef)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,8523358267),(3,20937592543552548705730212672303054852),(5,1035929081647267987),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(15,26391030841349),(18,382846103252606981),(19,7969822190145161576581),(35,12645524643845),(36,69822948237334),(37,69825297104947),(45,9740205143287027277828),(46,9740205152083120300036),(48,8560248627436069265541),(49,8449545644995675234437),(52,70125113998062017867710609),(54,941344691298836612),(55,574464631308560197744541761668),(59,1582216129874555527191914881269764),(60,869295895367360566),(65,14942214005766452543494),(72,77378373740823015798841478),(73,53332622811168),(74,95668115996806),(85,5213124025835954586834444133531689),(87,1144036915731415198),(93,148378067374697886293966857694287319236631),(95,66498742336049359281422377),(98,16979574869),(118,10256777031044749778962),(119,10256777044239291965458),(127,4686004479408149856347),(128,117658348617879),(129,963870386017198226),(130,963870386419851410),(139,1040435979809480857),(144,1004422576154566802),(148,10779723197098112107016868187821261740812921782276),(150,54432000286788),(154,7986782249),(158,35738288857105),(160,19607695129203419520865495694713159684),(170,53332488216599),(183,53330676228118),(185,17181941886),(186,101167352037535),(197,22541934731281),(207,436884902009765913),(212,869290396399902854),(227,30239791325219),(232,68725651382332),(243,8523427179288354660498),(247,64986884076261718455615622),(251,1148524020201087126),(258,10846928735012546469922),(259,10847144907794660253730),(260,10847144912193109418018),(270,4685909891720541642781),(271,1035923583082487970),(272,1035927981531652258),(280,139652271947804),(282,139648245416020),(285,1947311891813782304172406491709446),(289,436884902009708573),(295,26391030734853),(304,12818833511),(307,53330676506649),(320,982944340497973623083117985798),(329,571992890830872617),(331,35738154885167),(338,292766963879583761),(342,77378373754333814680952966),(345,70124781916130796891324580),(350,531478637804216339),(358,34088551759894),(362,563005484463104005),(363,16980418686),(369,69822587350213336656715910),(383,69822948237350),(386,10883876259756947587076),(387,118780872892251644050915394),(388,160626238498417080042890779954383341879300),(402,2150158272886700134573121592303632),(410,1062976521022021796),(417,1582186424452580546205703156662278),(419,2751774728),(429,1040434330542137494),(431,1148519072331473055),(437,292766965087789088),(451,89070240825411),(456,887298196832829572),(457,109412279795844),(466,11953868503918762827780),(467,11953940561512800755716),(471,8389492801),(474,1053968221517553861),(475,116561924391109),(476,8412706208291128705224),(477,1026937276964839556),(480,179226167279687),(481,179227241021511),(482,179227241136199),(484,14362935495),(485,15436677319),(486,15436792007),(499,1049460773398061206),(503,8560226109437932273733),(506,382836206641291283),(510,14942340130748496445506),(511,4353895523839958990921),(512,923326993851793540),(513,16913375460),(514,1024092),(515,1031445275377049801),(516,986377388634980484),(517,1058434982672908420),(518,128657491853447),(528,9887945731261939687428),(529,69825901404230),(531,17047724158),(539,71334740847970450183594032),(540,1157531219388539030),(545,114912656949392),(546,12064467880474358890500),(547,1144053409144168646),(548,11073806437),(557,12396644407632368042000),(560,436889300727308305),(561,14499618272979467206722),(567,14757800630218742456338),(584,67405547480326508163293320),(585,106179065807096378569038423019682686615556),(586,8486529217781098864740),(591,8523395679932774949014),(607,1153061705292898464),(613,1582191373794627758048966672064521),(631,118779396932022974044848134),(634,2150173130585465956269840052797468),(635,37480611550194927575646236),(654,436899747496984607),(661,12913153249393756520478),(662,12913288357382577635358),(663,68726255288356),(666,1031414483010723925),(667,1144037465621479582),(668,1071983719269867686),(678,1157564200911495232),(692,2515256504055474295104290727002118),(693,14905446649199623692322),(697,140200686051494),(709,8707908163813372436644),(712,17594266624019),(716,572022030775107622),(719,128106528039079),(724,8781690628810659405990),(736,55528558764070),(737,486444291267928132),(740,5704925261),(744,531457195313979417),(747,106115154362515),(752,8389304349),(759,130857454854279),(762,35738289143849),(766,59380808933417),(771,13503584176538450182190),(774,139654017663206),(775,139654017663150),(783,60480387555345),(839,59380406231075),(840,14351864145614343290884),(841,55531511914532),(842,14499438098204019703812),(843,6510092317),(844,1825580282690812405835944039596036),(845,14647012050793696116740),(846,14794586003383372529668),(847,14794766178158820032578),(848,14610172612439680614406),(849,15089733908562725355524),(850,15089787958356128956422),(851,193140408490553001469529890820),(853,3252489),(854,3350793),(855,55617339782617704036048983),(857,14351918195407746891782),(858,14462598659850004201478),(859,7382859817),(860,14794640053176776130566),(861,66498742336053757865033769),(862,160631556160955848766570368327061680029702),(864,3252503),(866,7382802480),(867,968378385838825619),(869,1076460377775333538),(870,30238717501465),(874,3252519),(876,3350823),(879,3219773),(882,2576158206762478317970666287341574),(883,802215371406646180177395392537),(884,89070240825351),(886,3219781),(887,3252549),(888,3318085),(890,3252551),(891,3285319),(893,147019596748406151595960239036282521747460),(894,12961311744030319649540826970944749572),(895,14610298737421724516418),(896,69826908086334),(897,3187039),(898,15053020595190753755202),(902,10884011393588184809488),(904,3187055),(905,7382851632),(906,727939572700668332718904590344),(907,3318111),(911,89070240825423),(912,53332488200209),(914,900808995714924616),(915,756693807639068712),(916,1144003375592931454),(917,1026909785281298532),(920,729668911339962396),(923,1035916984536039526),(924,963859390498111574),(925,864780198695960640),(929,954852191243370580),(935,837765198806908986),(938,819744202422255670),(940,13691740284),(944,729666712316706840),(946,1134996176338190460),(950,423386199433338905),(965,15952379012782814584258855099150073862),(968,571997516532545009258778001554),(981,1053962173800874068),(983,8560118005452407636017),(995,531480286870331427),(997,802215371997000541179077722137),(998,60476360892425),(1009,1416257950998200960151459666791067188532920324),(1011,58337681387911867532574864),(1012,120960776315013),(1022,837758600931737658),(1025,628943061456724269328632447159),(1034,1144006124372000887),(1037,869299743993495686),(1046,3286111874179291240596150509764612),(1047,68723839320105),(1048,20771013044145257318815126102156230662),(1049,4685968444011913396272),(1051,105564458917952),(1053,97318457376927),(1055,6778650672),(1057,8560320691077555454084),(1059,102265050898493),(1061,7248412737),(1063,3763523139640452431888),(1071,1135035763589218428),(1072,572016533485404202),(1074,1013416030708703366),(1076,53330676514841),(1077,292766965087789104),(1079,828762947555868816),(1081,7010586999660439797894),(1083,77378373727303969975492752),(1105,1040435979876753577),(1106,4362584124),(1107,1031445275444158665),(1108,436899197472735261),(1109,53331481591837),(1110,423386197889835030),(1111,56631425949743),(1112,436899746758762521),(1113,4353823461296977666073),(1114,391858252256043033),(1115,495452588020785193),(1116,391847256133091353),(1117,2150158270771006118228631549427716),(1118,436896996301971481),(1119,7896035226495780937880),(1120,1582191373794258791636246970105860),(1121,15287704142901535907449955908577263622),(1122,125355601207443),(1123,118210788769887),(1124,12282306724),(1125,7822284248205931012137),(1126,436884902144081945),(1127,13221142610),(1128,1148524020670529670),(1129,563003286043754525),(1130,495452587550883862),(1131,68725181480989),(1132,4353927053985890885673),(1133,1044962120432017577),(1134,122604070289518),(1135,486445391383535689),(1136,292766964349378585),(1137,292766963879616537),(1138,69826236964912),(1139,1071983720276500646),(1140,1582191373794443236556237485244420),(1141,436900847075991581),(1142,436900846606229533),(1143,7896035226495579521170),(1144,2150173131189928875084353894891550),(1145,2150158270771006118235229424582662),(1146,267426181904570926632681062406),(1147,572022030170808375),(1148,1031434826929193113),(1149,101715093749800),(1150,91820294275113),(1151,139098421936152),(1152,70126146975197199200444552),(1153,531476438915391510),(1154,1157564200911634496),(1155,954858789118541908),(1156,30239321513992),(1157,68725986992210),(1158,105563384610880),(1159,6778552361),(1160,53332018757661),(1161,1040449724912951465),(1162,255045572327589054522597621764),(1163,5839167556),(1164,574474001664461016664517189785),(1165,574473094970082794893887996036),(1166,15369437353),(1167,15369314457),(1168,138550947848221),(1169,12349415587),(1170,869299743725060230),(1171,1134990673343651864),(1172,8389263408),(1173,7121271975400382447766),(1174,8523265057397478129798),(1175,869295345141883030),(1176,869290396399935622),(1177,1024065),(1178,574469467638996418572978274436),(1179,828762948092846230),(1180,1044961021927170212),(1181,12953395364),(1182,61030076817476),(1183,1040453574143320214),(1184,9445602261084029558918),(1185,8389435452),(1186,1040450275608436886),(1187,70126220757662197494259848),(1188,1148519072331456665),(1189,35737349390365),(1190,869297544769233046),(1191,869292046204256390),(1192,16040550574),(1193,68725986787357),(1194,116559575195732),(1195,139653413257335),(1196,737830399441419373901104037900),(1197,68726255484988),(1198,69825498636350),(1199,12550389884),(1200,68725986992196),(1201,9371810715761507786807),(1202,69826236964944),(1203,1135030257842659389),(1204,1135009369000779837),(1205,100063477383175),(1206,30239724216328),(1207,59380137852945),(1208,59380137992209),(1209,1744450650320982405170890815881220),(1210,59380540940324),(1211,572013784035156030),(1212,292768064599203865),(1213,14352044320389790793794),(1214,866596112242180292797012377630),(1215,30238247641096),(1216,292768064666329113),(1217,828762947891413055),(1218,1044961021926908037),(1219,76170886965413862402023510),(1220,1040457422299799716),(1221,262469585527588075253608267780),(1222,12961311734122567836594179192653938692),(1223,12953354393),(1224,463901001410486308),(1225,64874877435911),(1226,1024060),(1227,463904850171019305),(1228,1040457422434017446),(1229,47832447000584),(1230,968375087236694169),(1231,436889300727308313),(1232,7248412713),(1233,531478088451285062),(1234,1044961021121560709),(1235,35738154770464),(1236,40134926082070),(1237,70125113957525223174881425),(1238,35736074264598),(1239,990910129817362633),(1240,118761685434463),(1241,531457195314110505),(1242,118761684983831),(1243,59380138057776),(1244,35738289135657),(1245,2576128490155725788155753800007686),(1246,6174711875),(1247,531472590490353686),(1248,855785096552456355),(1249,1062976521021759652),(1250,968378385771602073),(1251,62870636635070971071570060),(1252,17047535735),(1253,40134926139417),(1254,13221199957),(1255,436889298781052953),(1256,101167352037439),(1257,968378385838825625),(1258,4362567712),(1259,65289927187904618030112904),(1260,55531511914569),(1261,55531176370249),(1262,55531042013220),(1263,283744370790965256),(1264,6913040420),(1265,454916894383218717),(1266,91812442480676),(1267,486444290798067748),(1268,436901396898586646),(1269,972895730301067417),(1270,8560262142083443769413),(1271,968375087236694163),(1272,17047142519),(1273,53332488560672),(1274,463906499706937385),(1275,328798509677649945),(1276,90714071703560),(1277,4362559543),(1278,15369511081),(1279,140754468610253),(1280,9335047913369357680668),(1281,6174728277),(1282,70126220906306276447740022),(1283,995415928669397190),(1284,131400163311678),(1285,131404458352758),(1286,50583374045252),(1287,1148541614467653782),(1288,9298154428528259072029),(1289,59376379633681),(1290,2555776748051376657561661292544006),(1291,6644531285),(1292,2072702),(1293,1144019321196298385),(1294,1947304454500553425822304321011718),(1295,1582186419313723367543556622385158),(1296,7969885235041178214486),(1297,292183169190877664491053064261),(1298,2576128491667288936085706539925510),(1299,8191327264457341984921),(1300,968378385838825631),(1301,68726725288021),(1302,831924723608161131886698168329),(1303,463901000940683272),(1304,454910296508121096),(1305,76775312972733532064891048),(1306,4353854987594686193689),(1307,50583239729157),(1308,1071984270166909129),(1309,531485236082286630),(1310,69825901404198),(1311,1582191373794258791633498526580740),(1312,12961311744026692613809543955792052228),(1313,14757827656764711682078),(1314,1035949974583173320),(1315,1053962173263855674),(1316,139101912367128),(1317,2576059158259343650326785458044932),(1318,1507365),(1319,54429986775078),(1320,262472608100405034160608231430),(1321,55531042054180),(1322,126454709665820),(1323,8389361741),(1324,4685752248139048673321),(1325,1053962173263904832),(1326,6174711827),(1327,8389304397),(1328,22542404427784),(1329,3984766958441309904913),(1330,463903199762612259),(1331,69823915659915026832359586),(1332,1582191373794443268086383283216388),(1333,328789163828871193),(1334,53329065615377),(1335,2576128492272046993798200480104454),(1336,1771072099553774870551),(1337,463926291654434857),(1338,218259903807559),(1339,30830265051100522454581254),(1340,8523669566),(1341,109406776270916),(1342,21103685173510305193048165337413173254),(1343,2576128492272047016320048250077190),(1344,5192853998050547400421558321070188),(1345,16039903280),(1346,6510207008),(1347,1144042963783704774),(1348,14497276039),(1349,1035932928931324066),(1350,53332018872349),(1351,8523359633541422145688),(1352,1035932928931324069),(1353,12953395363),(1354,1008892082800304153),(1355,963871487609323672),(1356,6789226004247954530312),(1357,59380406698025),(1358,572010484829003835),(1359,1053968771273293926),(1360,119688341966159519812812806),(1361,8560329651540451844178),(1362,204807),(1363,53332153114653),(1364,1053962173263945860),(1365,57430728156221187744276488),(1366,954869234881167414),(1367,50033483989021),(1368,1053965472738410592),(1369,8486511197877514706973),(1370,571992890763616281),(1371,267424065509542275246322860048),(1372,8707854107414308102157),(1373,1062976521022054601),(1374,572022027821768727),(1375,69826169839664),(1376,531454995149824019),(1377,6510305365),(1378,7181475876),(1379,4685909895567288705056),(1380,8523669598),(1381,869295894964731967),(1382,69825901109307),(1383,1053962173263708200),(1384,127558851878951),(1385,696387),(1386,7181475881),(1387,118780688424810906686865444),(1388,19042611016973841802141704),(1389,35738288988192),(1390,973051399391569989443606691846),(1391,69826907717679),(1392,69826907693103),(1393,123156174733340),(1394,26391030816776),(1395,572022030372134943),(1396,869299193969320086),(1397,38387305919409498479984711),(1398,98531808194118316653608998),(1399,1947304459941199242945950717706246),(1400,69826907480095),(1401,14905536726140376105006),(1402,16617074145268167293809603641629261828),(1403,572010485097603098),(1404,77077323026175908667465888),(1405,6376087637),(1406,5704917069),(1407,52231164649497),(1408,572010483352559645),(1409,980472087565787576298069237766),(1410,76473192175779618567659616),(1411,292766965087723561),(1412,1024059),(1413,12913153249393488076830),(1414,866596415248402951150070382622),(1415,328801260268757017),(1416,647216),(1417,50033483800605),(1418,382851052397142045),(1419,10872922136),(1420,436879402505281544),(1421,2147688455),(1422,531481385576480803),(1423,436900847009046560),(1424,100063477522491),(1425,328785315336847385),(1426,69823350923305),(1427,18444864046566870888793636277804122116),(1428,10872922196),(1429,35736879570961),(1430,436884902144073757),(1431,855785096552423587),(1432,11879170156),(1433,15436791927),(1434,743134073912107033),(1435,34636764012569),(1436,35737349365785),(1437,118479416146543790589607942),(1438,837770697103351866),(1439,436884902009708569),(1440,12953510052),(1441,12953509925),(1442,554629177676250378731163729936),(1443,970583377773530561307455127558),(1444,292766964349345809),(1445,68725986992188),(1446,51682885672982),(1447,572022031043248175),(1448,572022031244550199),(1449,5963280979563874981633266538528776),(1450,55531041792005),(1451,8389492795),(1452,1071984270166646947),(1453,77379849651506592546889888),(1454,531478637804183571),(1455,2048768509300306193827614299308036),(1456,7010591510949601288228),(1457,4353895519990527082518),(1458,59380809375812),(1459,18144022437896),(1460,68725181472797),(1461,61026049794084),(1462,68725986779165),(1463,572013781484757033),(1464,7822122117520706740308),(1465,572010484828954679),(1466,8523368657784315240595),(1467,900808995714433052),(1468,1139539913710534820),(1469,68726255534121),(1470,69826371133527),(1471,1148541614534877382),(1472,391847256132993049),(1473,9777152703221035737092),(1474,14499438109751106387972),(1475,56631627276329),(1476,207996898847158477818741964804),(1477,100616455266454),(1478,22542136057861),(1479,819743653069250706),(1480,255041340828938943801141018628),(1481,7822288782596716560530),(1482,495436095950290953),(1483,212947450041573385342862540804),(1484,328785314934104086),(1485,436884902009823263),(1486,9335119980317432561722),(1487,53328260309014),(1488,17115798315010545161176011238201753604),(1489,139104127582412),(1490,9445602261633785397393),(1491,2150158270771006118245676060229638),(1492,436884902143983641),(1493,60479649685552),(1494,4353927053985891147849),(1495,205521622862499596563317391364),(1496,423386197889835033),(1497,4353927053985152835606),(1498,6789163018732611969033),(1499,999917878962077719),(1500,454907547997511750),(1501,534845713462633788495095996454),(1502,69823350824992),(1503,531476438915391558),(1504,972895730301059224),(1505,53332622778400),(1506,17614096554156082120668578286475132934),(1507,68723839320112),(1508,463918595744276488),(1509,69825901109295),(1510,463918595274252305),(1511,572016533216960585),(1512,1044936279962468485),(1513,314470320990737138909272211462),(1514,8389484604),(1515,69825901322327),(1516,855785096552390815),(1517,101167352037399),(1518,2150175607069896720337866078683142),(1519,144295842289536806560234485352461299482630),(1520,68725987041340),(1521,3800421139085892444185),(1522,531472589483565078),(1523,1144014371111755800),(1524,563003286044188704),(1525,35665341045682192544636950),(1526,20771155021009460529056559064525438982),(1527,53332622319625),(1528,7247896585),(1529,35666890761363059643064389),(1530,126456052047991),(1531,69823915596856384637550650),(1532,10883930309550351187974),(1533,7416374830838089588870),(1534,1744480360882367976155257424183302),(1535,572010485097562141),(1536,140754467790941),(1537,68725584134173),(1538,53332622934089),(1539,572010485097168925),(1540,59380406312996),(1541,59380406591556),(1542,8191340746115675881558),(1543,279255615845670938),(1544,15369437347),(1545,1044962120432017571),(1546,1053967671761666148),(1547,76472970819351034809909448),(1548,68725315903517),(1549,1040432681274597526),(1550,436871705521209361),(1551,68726389776420),(1552,9445602263284059660464),(1553,8117540287060575830148),(1554,8389435457),(1555,116561118134321),(1556,828762398336139292),(1557,125355198021660),(1558,1144007225158811774),(1559,1040432681274646678),(1560,12349530247),(1561,486447590541115451),(1562,680108420758151238),(1563,436900845800628241),(1564,999917328065290387),(1565,1071984270166532259),(1566,69825901371479),(1567,1153060608667132061),(1568,842274297670394025),(1569,8389435484),(1570,1040457421292904614),(1571,69826907979823),(1572,7382802479),(1573,869297544769233062),(1574,1040457421293019305),(1575,59380406591561),(1576,1035949974515941526),(1577,55531042054185),(1578,8389435451),(1579,55531041751045),(1580,563009333559468092),(1581,35667112149311342629928983),(1582,1582191373794627758048966672064534),(1583,252563344060155608334577418256),(1584,463904850170945558),(1585,1012664271464551554390421651462),(1586,328789163828871173),(1587,8389361693),(1588,8389402653),(1589,14647039066893768007684),(1590,727941387860523880917416353831),(1591,68726725189661),(1592,436884902143926301),(1593,127558718095493),(1594,68724644610077),(1595,8523404687679637626976),(1596,436900847075696665),(1597,436900847075991583),(1598,4686004472810408943638),(1599,9297861628023502503964),(1600,14831771733),(1601,68725651283997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482207,get4 s2482207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274610989d112b9 0x26e44084c85903e 0x32265928808990f 0x33c3988b2d0ff9) (w 0x2cb6190864d018e 0xdbc0ca8c7f0f61 0x322e18d88d698ff 0xbac16f8c1b1659)) (q (w 0x31fa646c119165b 0x34439887650636 0xc8460d80c7019e 0x32341758c7f85be) (w 0x31f44404c8d819a 0x2d2c5b84c7d9116 0x2d325b8cc7d0cc6 0x1ec43d98c8f8a3e))) (q (q (w 0x2dc663e8b710636 0x254a63ec1191919 0x31f463b4c8d8636 0x31c067873a98ef) (w 0xbac07c8c1b18fb 0x324e190895c9923 0x46464ac2eb05be 0x20844148c91103e)) (q (w 0x31a44134c7798ee 0x325e14385389923 0x123a5fdc03d17f5 0x90a64cc0370076) (w 0x147c2444c9b862e 0xe361c5838d1072 0x327633c83690a8d 0x327e1708a8b05bd)))) (q (q (q (w 0xb7a650c3170f65 0xb0408c8b8b1522 0x7344c14a9185d6 0x23b43dc873112ee) (w 0xbac16080c7019e 0x25de06d851f019a 0xb024c1cc771521 0xb7c141821f039a)) (q (w 0x1eea548c0f91716 0xc5c3d84ca3819a 0x3443d84ca581a2 0x32941218ca7819a) (w 0x3443e74ca5819a 0x32ae06687b49953 0x224c4b3866309e2 0x2a2e5458b8a995b))) (q (q (w 0x32be0f881e90031 0x1ef2658ca03103d 0x32ce23280cd151a 0xc6c5a54cb5911a) (w 0x231c1908678996f 0x31dc25682df0796 0x12da65cc98305e2 0x32ee65c84b781a2)) (q (w 0x33c39888ed0e85 0x3341788923018e 0x33c39c4cbd8966 0x32fe1788923018e) (w 0x260c65c8cbd0a3e 0x7ac3a14cbb9976 0x46465d4cbd83ca 0x33454687a69977))))) (q (q (q (q (w 0x12dc259881d08ca 0x32e665d8cb9103e 0x32ee0f281eb0e75 0x6265cc1191971) (w 0x7ac00c4cc1819e 0x31c1608cc383ca 0x32e44c182f1198b 0x331e06787289973)) (q (w 0x1ef447685171872 0x24dc44183cb019a 0xbc407c84a7095a 0x32cc4414cc9912a) (w 0x223444a84b70966 0x31dc4c188291992 0x146c58f44b79972 0x2c7e05485489307))) (q (q (w 0x2d2a63bc317134d 0x32841214cb38632 0x25dc48142438f66 0x3342c682430a3e) (w 0x1f4410e87a092ef 0xbac54880cd12ee 0x32943e749778b1a 0x166a4bbc0d112ee)) (q (w 0x1e9c48684e5142e 0x2545fd811f035a 0xb7c0fa821506ba 0x1d4c2c682e1193e) (w 0x5e424d41ad81f2 0x2e2c16f828306c2 0x12741de83cb035a 0xbac2c684b701f2)))) (q (q (q (w 0x2a9c40e41ad92ee 0x207c06680d10f4e 0x22120d6c977035a 0x224a10ac58d1522) (w 0x85450184f10c9a 0x33406887b510f6 0x208464481ad05d6 0x20320d6c1ad0fa6)) (q (w 0xe4a10ac7b91602 0xa0e07c849d1836 0x2a7406d89031009 0xa0c1218b2d0a3e) (w 0x85632682eb042a 0x1ee443f8cb71139 0x2dc406d8c7e8487 0x34410a82430506))) (q (q (w 0xbac06380cd019e 0x1f4210ac1ad096e 0xa0c3d087cf043a 0x31c06680cf01a2) (w 0x12dc10a87d705d6 0x2fbc1164215835a 0x90e0af848a843b 0x31c141c0cf0725)) (q (w 0xbac07c849d1836 0x122c06d8c9486c3 0x207c48684650a3e 0x12dc10a882506c2) (w 0x193464441ad835a 0x34443d8cad042b 0x6b60d687d31042 0x3c408f80b310dd)))))) (q (q (q (q (q (w 0xfcc1f883b1126a 0x1ac17885b31202 0x16bc0f389468167 0x278c3d941e78426) (w 0x21e442983f3819a 0x2436178891c9207 0x13944bbc0cd0f71 0x21fc42c84530a86)) (q (w 0x1254481851f0d5e 0xbc41e589eb121a 0x330224ac4b7035a 0xefc4df80db126e) (w 0x224443d8855110a 0xbc406389eb092a 0x12561e584b7035a 0x1abe43f88ed12ed))) (q (q (w 0x3e44f589370505 0xe8c094428385e2 0x70c23b854b0822 0x654272873908f6) (w 0x157c06687b3019e 0x20e44448879110e 0xf3c06388630ece 0x147c61e86ae90c7)) (q (w 0xa2c36246af90c6 0x17fc51d81f5046e 0x1abc44788911986 0x30c414183cd0166) (w 0x12dc0d682f1018e 0x1041c840b3892a 0xbc447c89010762 0xec606383f11236)))) (q (q (q (w 0x21e442983f3110d 0x31c0f380d113a2 0x223a1f9c2f106c2 0x21ec42a888513b6) (w 0x79c1b080d107e6 0x7ac1c941e7818e 0x16c446d894703ca 0x31c06880b303ce)) (q (w 0x24da059c1ad096e 0x17c1788739022a 0x17c649887280bf 0x28c202fc065007a) (w 0x2154442888f077e 0x243402f889110f6 0x1ac1e589eb008a 0x31c25b81ad0166))) (q (q (w 0x79e27289f280bf 0x2521f9c9230e6d 0x84c4398175192e 0x194068805f06c2) (w 0xbc425b80b3007a 0x30f440f405f835a 0x17c41288210506 0x2ce25b81ad018e)) (q (w 0x12dc05983611909 0x17c41081ad05e2 0x32d407c849a80bf 0x3343de88ed0a2e) (w 0x17c41484b7112a 0x17e068805f1106 0x2ce19783290fb9 0x1c9a0bac1f10ea9))))) (q (q (q (q (w 0x1fd20d6c1f103d2 0x2572141c7eb1696 0x213c5dc4361865e 0x12de1d18578892b) (w 0x15e62fb81f50b49 0x2872357c0a5163d 0x7343654853814e 0x15ea365c5a70b42)) (q (w 0xe845068863883a 0x236e52f8bd290e7 0x1f62222c4450785 0x7a40ba49019966) (w 0x17c64d87a282eb 0x251e32687a49207 0x240c4bbc32f1372 0xdc01c82cc93a3))) (q (q (w 0xcbc63889d09463 0x20ba481c0cd1206 0x27463d187bb065e 0xcbc3fa831b0505) (w 0x17c48189d118e2 0x6246314283819a 0x274618b836e9207 0x654548c7bf065e)) (q (w 0x33402f82830f42 0x20740f388168507 0x188c2f28bd283cf 0x1d44409829d1756) (w 0x14fc40b8c050a36 0x79c0c98183180a 0x20743d384e5102e 0x79c2568cb083cf)))) (q (q (q (w 0x1f0c40e87a709ca 0xdb2141c0cd0506 0x1ed454ec299062e 0x17c3f7832f019a) (w 0xa0c580c8210fa6 0x1e8c1b087b28507 0xa0c25380cd1936 0xd843e84b1f80be)) (q (w 0x129c02f8b1f0f7e 0x193464843618506 0x257458fc3390ff2 0xd843ef87a7103e) (w 0xa0c25380cd00be 0xd8627f8b048507 0x1ed4410832f1539 0x33414187ef0fa6))) (q (q (w 0x3343d1428380be 0x17dc2d544ff80be 0x2c1616681f50cee 0x1cda596c277059d) (w 0x2c125b8c1e903e2 0x2c161e3849f01b6 0x12da631c01f00b5 0xc41f844b783c2)) (q (w 0xef42cd491b9236 0xdc2638c0db0932 0x1e8263fc19d053e 0x25de06684ff12ee) (w 0x1e844bb882f0f75 0x13fe27f832f019a 0x13fc0ca8a911936 0x3343d344ff80be))))))) (q (q (q (q (q (q (w 0x80451d497789fe 0x31845278c709477 0x2c140f34a918402 0x147c40f8a91104a) (w 0x17c3ef86790a2e 0x17c3ef8b1f0276 0x23541de8bb683cf 0x25da548c2010b3a)) (q (w 0xa0c27f87c303ce 0xa0e2ea8a5083cf 0x13fe232846901d9 0x79a4bbcbd30ced) (w 0x6544e841e781a2 0x2c7e21685f0960b 0x13224dac9b50cf1 0x147c60244c988d6))) (q (q (w 0x79e0f38b00976f 0x2c0606780c70ea9 0x17c0f382f71246 0x110421f867a80bf) (w 0x1b0c13b86b88cf7 0x19ec23b84ff0cee 0x11dc27287308cf7 0x33c3178923018e)) (q (w 0x2a42a54c7185ee 0x31ea0cec19d06e2 0x19ec1684c7b8a46 0x334638467b859e) (w 0x31ec0ce867a98e3 0xb0233dc32f1462 0x248c066873103d6 0x322617b8c85818e)))) (q (q (q (w 0x41c638867b09ca 0x79c41b805f03ce 0x17c4aa81e680bf 0x5b429b405f81a2) (w 0x31c60638cc082db 0x79c648c2f71989 0x15c460405f80be 0x324e0638cc683cf)) (q (w 0x22540668c9b0f79 0x17c3ed805f1052 0xbdc4918c92992b 0x17e02f8c95192f) (w 0x2f7a64acc11198d 0x2d825cdcb9b174e 0x32725b0c32106ce 0x10644314ba78a36))) (q (q (w 0x2f7e28d867890c7 0x2ed60888bb506e1 0x23cc5e985610b95 0x327e2918bd2993b) (w 0xdc44bb8523158d 0x1384228854a958f 0x32961d0847a9943 0x147c48b8093074d)) (q (w 0x1657a800501de 0x43a5a2c4db1689 0x2f545e24cad97de 0x19dc64f8678978b) (w 0x32c6356870e993f 0x9dc2fd8ba714a1 0x89c419836d0c46 0x28e2419cc7b054e))))) (q (q (q (q (w 0x20cc3c687810b62 0x17dc3cd841b072e 0x19dc53c8c9f0f2a 0x2b0c23b847b08ca) (w 0x67639e8789033a 0x327a419c32911fd 0x67427084d518fe 0x1e5c39e87891066)) (q (w 0x248c58b419d80be 0x19ae33580be9067 0xaae1b882ab158d 0x66c563c2a106e1) (w 0x5ba63dc19d174f 0xcbc55086c101de 0x147c5428a5d0666 0x44263fc19b0a8e))) (q (q (w 0x2c6c2a58c7f0146 0x31fe0ce8c7b0336 0x1200ec01d00ed 0x2a1456a89cb009a) (w 0x2cf203bc10b0222 0x327e3e08b3d85d2 0x1934059884700ee 0x2a8437786c1064a)) (q (w 0xcc41998329065e 0xdcc54284d509c2 0x327c42340778336 0x1dc536864d0166) (w 0x1de194819b06e6 0x19340598c9f0f49 0x139419480770532 0x6740cd8b1b18fe)))) (q (q (q (w 0x2e140a0407798f6 0xba44918ae2864b 0x31fe326880898f7 0x327e63d82150fa5) (w 0x32d63f7832f158d 0x1814167862f09ed 0x19dc33c856904ee 0x32d40cb818509ef)) (q (w 0x327c3f7832f0c0b 0x1dc0ce876b0cb6 0x327c55a8c7e993f 0x1e7203bc077033a) (w 0xc64466419d9966 0x1f6414c8ba8993f 0x17c03b819d193e 0x175402988f2993f))) (q (q (w 0x260c53e8ca1045e 0xcc4199884910e2 0x32cc14c819b1636 0x1dc64f819d1202) (w 0x2e9c0ce490180be 0x2e9e06987649307 0xba416f80db02dd 0xcbc0ce8cb30fea)) (q (w 0x1dc48089830642 0x3ec24d419d80be 0x260e01b8bfc9203 0x67633783650339) (w 0x17c5fec64d0f39 0x77c0024c9f86ca 0x29b455086ef0d82 0xcc419789cb02de)))))) (q (q (q (q (q (w 0x2a140cd8b8d0666 0x66c58d80058336 0x19bc0ce8cb3193e 0x1fd417487d882df) (w 0xcbc0b7864d150b 0x5be0ce8cb3149a 0x1d3417480050f81 0x29340b787850166)) (q (w 0x19bc1b2805f0652 0x2e9c3dd4005833a 0x1eec064892302df 0x327e00289b8974f) (w 0x32cc64f8bfd0f09 0x2ff61b2866f00be 0x19ee23b862f0cf5 0x138433c853d0555))) (q (q (w 0x2b0c17487830cf6 0x1dfc3c4873d1066 0x145fe8781160a 0xaae1b2866f00be) (w 0x66c1b782591751 0x160ce80050556 0x2d120cec6ef0dcd 0x198c1528bd509da)) (q (w 0x224c199833112ce 0x202402f87970c9a 0x19bc1b280050652 0xbfc56886768557) (w 0x26e463f88928cf7 0xaae1558005105e 0x31ea417c1970d69 0x293403b48339916)))) (q (q (q (w 0x1fbc17488331126 0x1f4c3378365065e 0x2f12419c0050556 0x2f1c1b7828f030a) (w 0xc6433184ed09b6 0x1e5c41e876b10ce 0x14337836500be 0x2a544e84ad19066)) (q (w 0x18143f749d18f6a 0x4ec3b582c105d2 0x75415587d313a2 0x20cc568889300ee) (w 0xd94337805f0f2e 0x11a40984005800a 0x157c54d4077898e 0x6b60f681ac8263))) (q (q (w 0xaae3d081eb0e61 0x23ca263c1df13c1 0x165c20a84570aca 0x17fc5eb86210c36) (w 0x136c3314605877e 0x274623283fe9067 0x2b461c5838f0b2d 0x6b2582c1e50ec9)) (q (w 0xec25a2c2c1018e 0xec625a806b0b66 0x1b125d4c44b07d9 0x113c5124bc58542) (w 0xd401c822c97af 0x14c02c823a97fb 0x31ee391852a8477 0x8ea64fc0590459))))) (q (q (q (q (w 0x15d2650c03515fa 0x81a65ac389071e 0x32de18081c98392 0x5ba65cc62d0281) (w 0x1c520b7c7bb0192 0x614581471595ca 0x28760ac8a1c9607 0x330602d8cb108b5)) (q (w 0x156a417c185105d 0x149428b888b0956 0x5f414988f31592 0x175418b81810322) (w 0x105406687bb18ee 0x17fc310861b0896 0x2124438879d054e 0x1449987d90eee))) (q (q (w 0xa4e33783650d1a 0x331615288e30ad1 0x8ec66283690221 0x29e45648bcb0666) (w 0xa9c30d8621082a 0x1ddc4388bcb8bfe 0x14ec14989330fb2 0x7545b04293800a)) (q (w 0x29da5b0c2eb0582 0x26fc04f8673172a 0x7d4445822d169a 0xb741b980db01f2) (w 0x1fd41758b6105be 0xc8419783310666 0x328a5b0c2a70eee 0x2d841b68b95862e)))) (q (q (q (w 0x1f6415382930f3a 0x32841164b619266 0x177c34786230412 0x16b44df89869947) (w 0x42442d8a770c42 0x226438a80591942 0xdcc55086d51946 0x1ddc002853b054a)) (q (w 0xcc4153889d10e2 0x89a4c3c32f0666 0x32860ef85df18da 0x14c55086d5065e) (w 0xa9c19083691556 0x28344454ca38662 0x17dc20984111472 0x1ddc311861b0476))) (q (q (w 0x331602c885b10e2 0x33142e78abb0eb1 0x216c65188990b5a 0x261c1b48aab00b2) (w 0xcc4199880f0fea 0x14ec1908329065e 0x22744388777000a 0x180c2b44369854e)) (q (w 0x261e33b86790eb3 0x1429d85690cf1 0xdc40cb8185031a 0x1f643bb8369054e) (w 0x1f645b0836915be 0xec20cbc2931266 0x226442d844b00c6 0xa845e286050c42)))))))) (q (q (q (q (q (q (q (w 0x222c43888490eee 0x22742ff89c5079a 0xccc3fa82f11146 0x11c4190832f0662) (w 0x1d92031c79d000a 0x2292149c0cf018e 0x24cc3ce8b9500c6 0x1c745854063832e)) (q (w 0x25404b8ac90d72 0x1ddc4458a291882 0x228c44e877910e2 0x8448a859686d3) (w 0x4442e480e1090e 0x11940c689170216 0xda433a8525174e 0x2a14451889d0bfe))) (q (q (w 0xcc4199880f0fea 0x14ec1908329065e 0x21c43bb8223000a 0x24cc0318a7906d3) (w 0x1ddc3ac43b1832e 0x1433c853b0cee 0xa841b88185027a 0x84c17080db135a)) (q (w 0xda417483b1113a 0xec60cb893300c6 0x14ec27b81850d99 0x2c321e6c13d000a) (w 0x39c07186b90e3a 0x14ec0c689ad177a 0xb4227bc13d000a 0x13dc1e64569970a)))) (q (q (q (w 0x65c1b483b10fea 0x24cc03188710eee 0xda62e7861a832f 0xec633c8aff130d) (w 0x23ca1e6c19106e5 0x172426e8bd30e26 0x65a27bc4651406 0x200427b46058c9a)) (q (w 0xccc198874d0ff6 0xbac4e98807054e 0x13de19483210f0a 0x1f0427b819118ed) (w 0x1cda27bc3290c0a 0x31c39581d513c2 0x2d1416080cf1246 0x1b3617888a30446))) (q (q (w 0x186c310841508b5 0xc8436688fe8e27 0x13de0cb84f70652 0xe43a282a70459) (w 0x19343ee46cd806a 0x13dc3acc32f0652 0x131c65044f7832e 0xcc41978aa10daa)) (q (w 0x3343d2436786ce 0x13dc19486050f0a 0x23fe18b88a509ef 0x29da1b0c50506c1) (w 0x19044e849158076 0x24662568918938b 0x1aea4e8c2eb0581 0x19045d946bb8446))))) (q (q (q (q (w 0x29de1c78b5e9453 0x214a00ec0990039 0xcfc52c40998876 0x2ae11180aa90a7) (w 0x4a211dc0350475 0x18cc4c341298c4e 0x24662d889188c4f 0x30ca4c3c6431475)) (q (w 0xd400e4a3b8baa 0x8ee21d823a803b 0x4a252cc6431521 0xc3c452412988ca) (w 0xc3e302878509ee 0xdbc1b680a51439 0x1cf45708679061a 0x181418787850f1e))) (q (q (w 0xc3e002853b09ee 0x1e3e15380cd0f41 0x1e3c1b680cd108d 0x181447f830f09ee) (w 0x1e3c1788c848f1f 0xb42187c30f11fe 0x56e0ae815b0096 0x1e3e15a8cb705fd)) (q (w 0x28763d189fb0f49 0xdb418680cd0f09 0xc3c27b8a1d0542 0x1ffa187c60511fe) (w 0x13de406880b17ee 0x313a187c633061d 0x18cc0cb46058bb6 0x23fe0ef8a6a832f)))) (q (q (q (w 0x2f2a50ecc731085 0x1429d81970cb6 0x2a16153830f1622 0x11e42e4819d1541) (w 0x19340cb419d9656 0x1d34542880c9523 0x260a542c3291522 0x62c651819d017a)) (q (w 0xb0c47189f7135a 0x88c36683310666 0x2f6153830f1622 0x2aac38a86d51605) (w 0x86c27b419d8586 0x69c1b9874f06ce 0x142c05f817d0366 0x19cc5df80bd0f4a))) (q (q (w 0x245435987070e26 0x20040ce805900a6 0x2a142c68a910e9a 0xc8419983310652) (w 0x65c32d810708e2 0x1429d830f054e 0x1640298914817b 0x211a0cec9bf021e)) (q (w 0xdb454886bb0a16 0x1405e8adb02fa 0xa9c0cb810708e2 0x189a05ec633061e) (w 0xdc409e818d030a 0x1429d86cd0eb2 0x88c15380bd0c66 0x2f60cb865b061e)))))) (q (q (q (q (q (w 0xc3a0c2c63f0ced 0xb7a0d3c2a11672 0xa8459c41b385d2 0xcce1748c2e8663) (w 0xec21b3c2e91145 0x1429d81970cb6 0x2a941878633027a 0xc5c4ea413d861e)) (q (w 0x40be8ac68763 0x1e843e0850b0652 0x65c32d810708e2 0x18cc1878005017a) (w 0x1e92002c1a71522 0x2ce19480b3167a 0x4f205ecb210ff5 0x2a440d380050166))) (q (q (w 0x76c2b18576800b 0x4f636c87348167 0x18a0d3c1eb1609 0x32c3b044f78c66) (w 0x1440f3462781ae 0x1b361da848083cf 0xb32018c0310721 0x15e607381850af2)) (q (w 0x1d6606b80cb0e6d 0x308a400c0d70e61 0x2f9445c48478fd2 0x32c06b87649307) (w 0x26d64da804893ef 0x2a1601d803507b9 0x19ea548c1f51479 0x39c4c1467b8c7e)))) (q (q (q (w 0x165e2b285969307 0x2a8606b80cb0031 0x2aae2f485d90e09 0x17ac3d54ac789ae) (w 0x192432586cc8bd7 0x148c0258c0e8d9b 0x13a437f4aff8246 0x2f1234cc6990d36)) (q (w 0xea45544b058bfe 0x2ec23f4c7e90902 0x16541664aa98a3e 0x16cc0f68586961b) (w 0xbac4e94b21875a 0x13de27b88809657 0x13da031c06310f9 0x18c27b83191286))) (q (q (w 0x193440240638c66 0xca4031800509ef 0x3c004876080c7 0x2cf63248c149673) (w 0x18e03183171149 0x1ec45a2c0cd0f25 0x1f3a031c00500c6 0x5f44e54b5f92aa)) (q (w 0x25a618c896896c3 0x92615d82490601 0x199a0e8c4ed03a1 0x280c39c42bb8bc6) (w 0x18dc5df4b9581a6 0x2ece07d81b29763 0x2f5447988311691 0x2ef62f1861a9693))))) (q (q (q (q (w 0x283e2988a0f18a1 0x203a59bc157166d 0x51a5dfc6470ca6 0x24cc5df414789ca) (w 0x1eec2848892977f 0x5f40c6819b0002 0x36c4d6816e9797 0x6ce0d982e91382)) (q (w 0x6cc3ec8bcb134d 0x1fd4328864f10be 0x24cc1908471020e 0x6ce5df832305fa) (w 0x26b60eb81fb14c9 0x312532c46708ed 0x6ce0d98bbf800a 0x25a25e5c3230fe9))) (q (q (w 0x6ce0d98be58ca6 0x2fde30d825f044d 0x6ce00280c50365 0x24cc611c0c51141) (w 0x20420d9c0050366 0x30b41604c2f861a 0x1141f74c2d8192 0x6ce0d988a487df)) (q (w 0x229661882e90e8d 0x22ea619c1a70581 0x19144c14c41856e 0x31466088a669307) (w 0x4d609a8cb91535 0xf2a270c4e11949 0x1bfa1f3c4a107ce 0x12f45224a7594ea)))) (q (q (q (w 0x31ce1e989be948b 0xfbe23d83ef0221 0x6ca23dc3190365 0x177c6044be597ca) (w 0x140628be4990b 0x34c064872897cb 0x1423d895e9943 0x2f940d98005185e)) (q (w 0x11ee2518b7e8367 0x222a5bfc8c71785 0x2fb44664be581ce 0xc640cd8373053e) (w 0x2fb64998880919b 0xa3e195828f178d 0x2aac23584c10915 0x30be35286630cc2))) (q (q (w 0x328e15a83231171 0x30bc21e843f091d 0x26061968980887b 0xf2a617c6530f49) (w 0x25da23dc47b1642 0x277a652c44f08ae 0xb9c16e49df82ae 0x18dc1df859a996f)) (q (w 0x6e40d4805e9973 0x7a40f88392998b 0xc4c3fc4cc79312 0x26e24b4c969104e) (w 0x1f0a4dcc80b0646 0x2352664c82303be 0x1702665c5ff0402 0x3ac48a45c1853a))))))) (q (q (q (q (q (q (w 0x1112075c48b0912 0x11945a6848901d2 0x3a41e1848c999b 0x149437f88bb0dea) (w 0x32ea666c465199a 0x128c2404ccf8196 0x334e188895a99a3 0x3740b24cd589d6)) (q (w 0x181c293833d02fe 0x1bac388897b0d66 0x10445c483a5024a 0x1d430d85c70af6) (w 0x298c131826b048a 0x3764ba8a6b0c46 0x1e1c3a888191026 0x91618885df0f86))) (q (q (w 0x37618885df01b9 0xa7441184710489 0x1cec0e181e90f86 0x3543d3802d0196) (w 0x9160ea80d1199e 0x1e9c388c31d0cc1 0x19344134b898bbe 0x35412287f91712)) (q (w 0x32c39d81e91046 0x9cc33b4245805a 0x81a139c33b0602 0x6544a5433b97f2) (w 0x11dc31585769297 0xdbc0c088309713 0x165a5fccc0306da 0x3543bf45978bf2)))) (q (q (q (w 0x188c3008098999f 0x57433c40998c36 0x189a0aec33d0606 0x147c2474cd79822) (w 0xdb4309866099b3 0x1ec266dc6330cee 0x1bbc3854cdd9652 0xaa414a88f299bf)) (q (w 0xad42e8830899c3 0x338e029810c8613 0x8040fe8163122a 0x12343b682d31172) (w 0x26d2672c0e708ca 0xaa411649b58672 0x18040ff859c99cf 0xe9437886d699d3))) (q (q (w 0xe442404ceb8412 0x103400b800d002a 0x44c0608b8e8723 0x23cc41883cc8227) (w 0xf365ea8c0318ea 0x31d41e6832d17f1 0x30408143cd852e 0xb3c0af80ec8207)) (q (w 0x494520440d85a6 0x48e18183010246 0xe141be81b71035 0x29061aa8b2a9063) (w 0xeea079c0f30939 0x482015c02b085e 0x934430412189a2 0x75c0ee88ba8777))))) (q (q (q (q (w 0x1ac2d8823c885f 0x13460e681f2893b 0x29aa397cc6b0e5d 0x209a430c25d04be) (w 0x28ac40e4b8f8bc6 0x2e3e5c7882701aa 0x122c24480e10889 0x225c18d894281c3)) (q (w 0x198c5638660888b 0x2fe622a8542958f 0x2aba4c6c9091319 0x195454f4c6b88ce) (w 0x2e8c3364ced8cae 0xea455a88250d12 0x1a2433643a99432 0x10b444f8ab5104a))) (q (q (w 0x33441d48c170c8e 0xea62b680d10f36 0xea61d486cd112d 0x1e6a366c0d510fd) (w 0x354066887f0366 0x305e06787369747 0x334606781e50e6d 0xb7a57fc33d15fd)) (q (w 0xbac00980f11516 0x250c5b888969517 0x35434b87b899df 0x3543dc4cf190fe) (w 0x1e6c0d98cf099e7 0xc5c4d387d699e3 0xb0267ac0cd0f72 0x31c1758cf799a2)))) (q (q (q (w 0x3343dc819519ea 0xfca678c82519e2 0x31da1f9c0d70196 0x2e8c3dc87d7031a) (w 0x33d641280d10f36 0x36c16d83211769 0x794106879b0216 0x1e6c0c68cf505d2)) (q (w 0x2e8c06887370f72 0x21fa5dac82501ae 0x227c4128bb5000a 0x2ed4063879a976b) (w 0x6cc065887e99eb 0x2ed64128bb519ea 0xc6c06888e30f35 0x20943eb80d50f72))) (q (q (w 0x243445f875891c7 0x227447182e908f6 0x191c5da8cf11122 0x191c5da447b976a) (w 0x1d64222889c8eb3 0x209406a87b908f6 0xb045b8844488f7 0x6cc3cd82eb018e)) (q (w 0x1ee4412847b10fe 0x6cc3cd80cd113a 0x191c412847b10fe 0x2dc42684445976a) (w 0x31c16080cf19a2 0x111417380f905c2 0x224466a889688f7 0x26bc1d4880289a3)))))) (q (q (q (q (q (w 0x192c3248a9f0a1a 0x20341888943113a 0x2cbc44b834906aa 0x1ee417382c11822) (w 0x32c39b844501aa 0x36c4d443a981ae 0x248c0e687d705c2 0x32c16080d70e6e)) (q (w 0xb9c1d484a510b2 0xea623d879b088a 0x19dc5788afb17a5 0x27741d0810b0cf2) (w 0x227c4e4809701b6 0xc841aa892505c2 0x75459781cd112e 0x1dd43b982c11822))) (q (q (w 0x21fc22282e7108a 0x1d6623d879b0752 0x92433b86031185 0x272443688450ee6) (w 0x22442728311113e 0x200e04b817d037a 0xf9405b80710291 0x145c52289011872)) (q (w 0x14ec272818f0cf2 0x272444f879b10fe 0x1a2446b889c80e3 0xe140388891016f) (w 0x253c11983111006 0xd544928351043e 0x1b1c4f7832106a6 0xb9c3ba802d0e6e)))) (q (q (q (w 0x11ec1d4887f088a 0x11145a0875914aa 0xb4597873680e3 0x20341a482c10d8e) (w 0x1c622282e700e2 0x32443f8c190f71 0x1c44448cef0196 0x2d0422241498626)) (q (w 0x315444b41498292 0x15bc540423383d2 0x224415e86890376 0x2b5426984e51176) (w 0x277450185c91626 0x225c3eb81c316aa 0x2dc4668873708ca 0x34406387b910fe))) (q (q (w 0x21b44228773019a 0x7540388b331112 0x191c44f82c1005a 0x52422282e7113a) (w 0x24c40e6892a8753 0xb43ba8b930e6e 0x2c22282e70582 0x2fc0be810b01b6)) (q (w 0xb9c3eb8a0309a6 0x111417e80711112 0x21fc1d4879b0292 0x1dd44328ab2817f) (w 0xdfc1a9894e87cb 0x2acc344847b870a 0x1cdc060892f07ca 0x21fc05f8a9314aa))))) (q (q (q (q (w 0xb04016877500e2 0x11141738149113a 0x1cdc0e688ee817f 0x1c41d480bf0196) (w 0x111417382c1005a 0xb4060873680e3 0xd2416082df165e 0x11141738071101a)) (q (w 0x21c0b387e680e3 0x15ea05fc137011e 0xdec1458403086e 0x2fc0a5814d029e) (w 0x7940e785e70616 0x7545b88737112e 0x195c67682c1005a 0x94a05fc64d113a))) (q (q (w 0x178443f413784f6 0x2fc00980cb14aa 0x294205fc64d113a 0xc0433b854b0b8e) (w 0x19e428d852304e6 0x1a1406289570672 0x22442728b69113a 0xad44228773016e)) (q (w 0x21fc188817d0fe6 0x1c400980cb14aa 0x19e40c58a6e816f 0x24c42fd879b0f72) (w 0x214c14486770352 0x2a7c448860d081e 0x192434489570672 0x1dcc3428a190c96)))) (q (q (q (w 0x1fcc15a88450eea 0x2e3453441498fae 0x1c43f9886d108a 0x52462a889c8297) (w 0x225c0f281cf039a 0xdf405b8b710e6e 0x2fc40682c1005a 0x2da443f40b780e2)) (q (w 0x295439b80cb0293 0x225a0a6c02d1246 0x21fc0658b7119a6 0x1ee444884eb16d2) (w 0x52a0a7c1a50356 0x6fc09d8a550386 0x254136810702fa 0x13c4332414b8eea))) (q (q (w 0x70c06e42538626 0x32c5b88737112e 0x6d43dc825310fe 0x1f5c0a785e30296) (w 0x21b44228773029a 0x2c4145802d03aa 0x13443dc414b8582 0x31c06681bb16e2)) (q (w 0x52e160814b0f36 0x139424d8a031111 0x21fc3dc889102da 0x34406681bb0236) (w 0x192c32380710226 0x6fc04782b0829b 0x12bc240414f8162 0x231453580d910b2))))))))) (q (q (q (q (q (q (q (q (w 0x141c33685ed085a 0xb40ea87d7029e 0x2a7c1bc82c10516 0x5343cd86490c96) (w 0x2fc406814b113a 0x29f20a7c13b016e 0x19e433b851b0c06 0x54c0d585df1122)) (q (w 0x53c4fe894f112e 0x21b442287750ee6 0x5cc19c8bf50516 0x227403887f306f2) (w 0x2dc05f880d0296 0x27741d18a68829f 0x21fc3eb826d112e 0xab449881c303d2))) (q (q (w 0x53c3dc8a5501aa 0x52c44e814d0f36 0x1dd40be80b706f2 0xb040ea886d108a) (w 0x1c43f980bf101a 0x52e32d866a816f 0x1f5c0a582331139 0x295406a80cd03ca)) (q (w 0x53640682c10f72 0x13945b88693112d 0x1a240a58891018e 0x75443f8149113a) (w 0x5260a6880d0582 0x21b4422877301b9 0x1cdc3cd88970386 0x11c406580d116e2)))) (q (q (q (w 0xb0401681d50292 0x23da0a4c14d101a 0x145c33f889f12ae 0x1cdc06180c102f6) (w 0x5243eb8923129e 0x2dc1bf837b0516 0xb0401680bf101a 0x2de03887f30eea)) (q (w 0x225a05fc4e51161 0xb040648b71107e 0x29720a4c0bf0f72 0x2d1c56e8ad709aa) (w 0x186c31585630c06 0x2dc444b85df0aee 0x1ee416080c903aa 0x1fcc43688450ee6))) (q (q (w 0x764113414d80e2 0x1bb434a86a70f96 0x19dc59d833f0596 0x42c01080e317a6) (w 0x244452e8ac30222 0x11440a684e5031e 0x1dcc0a4845308b2 0x1c43f9886d108a)) (q (w 0x5360c185468293 0x31220a7cc11182d 0x3245b841538c06 0x5b644b87b90582) (w 0x72c3478257038d 0x29a451f8563056e 0x27741d1818b0216 0x179c388417b83be))))) (q (q (q (q (w 0x14b419f8b4e8397 0x1bac38186b312f6 0x38c0108411074e 0x151c05f83d70146) (w 0x44408589111586 0x53a119c4e50c72 0x22ea0a7c897018e 0x1ee41d084e514ba)) (q (w 0x33456189dd16aa 0x2b5406787370386 0x21b4422877303be 0x1f5c0a780d110fe) (w 0x310a129c0c719ee 0x1a2444e825789e2 0x36c64282d084f7 0xa2c1178045023e))) (q (q (w 0x216413d84b5070a 0x3343dc89dd0736 0x22440dd80d110fe 0x1c43f9863904a6) (w 0x1f5c0ef80b70642 0x1e6c0a780c719ee 0x14ac025889e829f 0x2b744068719069e)) (q (w 0x37c07382b7056a 0x1dcc16682cf01c6 0x94e31c8321108a 0x9dc35a81590215) (w 0x227c04b86770096 0x2b74406834f1036 0xadc15c82c9056a 0x21b442287750ee6)))) (q (q (q (w 0x138c26d82530642 0xe8c23c404b8c72 0x158c2b080df1176 0x1dcc025863105a2) (w 0x18e4190886d108a 0x302a025c4db09da 0x12c23982538bce 0x1c43f980b71886)) (q (w 0xc74679404b829e 0x12e025887f1286 0x2a7c0b8843502a1 0x192c324864706c6) (w 0x142c1c2866d04fe 0x2dc03881b50c9a 0x2a7a0b8c89d0d12 0x1564325864913fe))) (q (q (w 0x192454f427b8d12 0xab628384fb0513 0x1c41b1817904f6 0x77c5c443799122) (w 0x9fc3238378874f 0x227434480b7070a 0x23c21bcc04b1122 0xc0c33c8ac5024e)) (q (w 0x75420785d11172 0x192c32482c1153e 0xde44328357113e 0x1dd440682b50622) (w 0x2dc190886d108a 0x1c43f9814f0c72 0x22440b887b9113a 0x12c44e864d0096)))))) (q (q (q (q (q (w 0x148c22c897682e3 0x151c455854b180e 0xa8c19d4379831e 0x19e428d8a7d053a) (w 0xb3c0a9856301c6 0x177c604857705a2 0x21143b98685113e 0x18e405b832110da)) (q (w 0x5c444e80710fe6 0x12c16081d5029e 0x52414e87d68677 0x35452a887f03ca) (w 0x1ee4160833b02e6 0x1c43f98639029e 0x5260b8804b113a 0x37c53780470d31))) (q (q (w 0x4445628c0706f2 0x303c12482730cf2 0x754207810b0ba2 0xad418882c1153e) (w 0x2034325864902e6 0x21b442287730c9a 0x1fcc31c80b70642 0x63c025889d00e2)) (q (w 0x11e0a781710292 0x302453b80df05a1 0x1f5c0ef8b8d1536 0xde4272887f07e6) (w 0x227c2ef88ab180e 0x5240c780470d0a 0x21b4422877302e2 0x53c31c80b70642)))) (q (q (q (w 0x12c44e80710fe6 0x12e3258288808f 0x2de14e824f0269 0x4d602389fd112d) (w 0x7f4460817f14d1 0xa740e3824f044e 0x21140ea8b710172 0x1c43f9818b10da)) (q (w 0x53c09a87d70582 0x11e023816d112e 0x31d4601818b11e5 0xc542e889b317aa) (w 0x1e6c43688450ee6 0x18e417987d705ea 0x4d602380710fe6 0x526071817f0215))) (q (q (w 0x5142fe823b0221 0x2f4c5ea85d30c32 0x137c0c581491376 0x1e6c422877309e6) (w 0xbcc3eb853b05ea 0x227c02380710fe6 0x319c09a880d0ca6 0x2cdc0ac88ac826b)) (q (w 0x31020a2c0e30216 0x16445c685270bf6 0x2bc433c867705a2 0x21fc52f889f0682) (w 0x38c40680d50ca6 0x21b442287730ba2 0xbcc3eb82f50f36 0x11c03887f30c72))))) (q (q (q (q (w 0x31720a7c1350f72 0x211416882cd03fa 0x294577415990da 0xcfc265822d021e) (w 0xad44068653113e 0x21b44228773058a 0x2bba0b6c53b06ca 0x29c494417199c6)) (q (w 0x42c577817f8552 0x5640b682d304ea 0x1e6c1b2886d0ee6 0xbcc3eb853b05ea) (w 0x11c03887f30c72 0x5c20acc14f026a 0x2e14367416d84ea 0x1fc14a81a3003e))) (q (q (w 0x5b60b682d302e2 0x11c179817f0fad 0x5c44b68aee82e3 0xd9443687730212) (w 0xbd43cd82f30fae 0x5c603887f3008e 0x203456f8653113d 0x50419282b50d6a)) (q (w 0x5fe43688450ee6 0x2e340bf80530221 0x18e429d814f02e2 0x1e6c0ac82f30fae) (w 0x1c43f9804705ea 0x28c474417f826a 0xa740e3862315b2 0x283c44f833f0bc6)))) (q (q (q (w 0x22240b88b8d02fe 0x53c0ac80db01ce 0xbd43cd886d108a 0x1fcc17987d70a76) (w 0x4d609a804700e2 0x1a8434d812507e9 0x193444e414f9366 0x12a0b8c13502b3)) (q (w 0x1a24156866d0bda 0x2da0bfc135113a 0xc440ef833914c6 0x20340b982898bbe) (w 0x1e6c436884502e2 0x225c03887f305ea 0x4d444e868902fe 0x5c602382f30fae))) (q (q (w 0x10d40a880c90241 0x142c13d866d0096 0x5c43dc81b50c9a 0x4d609a889d0d12) (w 0xa743118459016d 0x21142e785ed112e 0x26cc0bd40b790da 0x1ee443f818f0466)) (q (w 0x2dc3368c3f0a1a 0x12c40683391552 0x21143b9864d02e6 0x1f5c17a879b10da) (w 0x1fcc023863905e6 0x12e09a889100e2 0x12c44e8c690f71 0x28aa05bc1351122))))))) (q (q (q (q (q (q (w 0x4d444881718bc6 0x2de06a80b682f7 0x227405b817b10fd 0xcfc56f404b8096) (w 0x5ee14e824e816f 0x26820bfc1991496 0x135c32f427b8bc6 0x1ee451586cc855b)) (q (w 0x4d44488c690bc6 0x292c326880c862b 0xa74127862308b2 0x1a1444f886d108a) (w 0x4d44488315113a 0x1f5c02582f50f36 0x1c43f9804705e6 0x10745c688ba8677))) (q (q (w 0x16fc308817f0a96 0x19dc06f81f90a36 0xce402482ff11ee 0x21b44228773101a) (w 0x1e6c44e8685113e 0x227419d864d0c72 0x1fcc17987d7062a 0xbd409a889100e2)) (q (w 0x2032023c0470096 0x209403887f313f6 0x2e8c3dc404b808e 0x5fe18d83cc826b) (w 0x5fc02381351049 0x1fcc43688450ee6 0x11e023882500e2 0x562038c6ad0e69)))) (q (q (q (w 0x275a023c04b008e 0x2f4c33a404b895a 0x536272814c826b 0x152461b81830269) (w 0x2ffc5db851f09d2 0x27c1ee415988a6 0x4f609e8606862b 0x3c19dc0050e85)) (q (w 0x1cc21bcc0110012 0x1045c543a981aa 0x35448343cd807e 0x1cec59c81b307cb) (w 0x22c008800f0012 0xd241e68085011a 0xfce01f804105ca 0x1cc40c68adb1149))) (q (q (w 0xc841e68b3907e6 0x2417283490e76 0xfc0208011001e 0x23404580850e9e) (w 0xf343a543f38e96 0x3544bc8730879b 0x6cc48382e50642 0xfc00783cd1672)) (q (w 0x21402080110012 0xfcc3a5808d0116 0x1d2c1738c3085cb 0x5fa172c2e50ea6) (w 0x5fe3ab875f0066 0x145c50184990ed1 0x33439888ed09ca 0x64021803f0e76))))) (q (q (q (q (w 0x3c00480d10e86 0x28842a343cd8022 0x1394021803f1406 0x47c0be81af0e62) (w 0xf401f83cd05ea 0x2406887430032 0x42a0d7c011001e 0x27a21e6c0e3030e)) (q (w 0x1cc21f9c76d01ce 0x22f41f984039652 0xb940088009001e 0x10de342872887e7) (w 0x6454483f30ed1 0x6bc59c8009001e 0x280c20143f38022 0x44004800f117a))) (q (q (w 0x10c5e0444585ca 0x11143b482e50586 0x2ce4004800f0032 0x6be1f98011035e) (w 0xfce4ba80230ae9 0x100a222c1991959 0x120c25c8471117a 0x6bc004800f0032)) (q (w 0x100e17280111672 0x4ac32f8af71555 0x63c0cd8757142a 0x9d435c86c90d4a) (w 0x61c3af81990066 0x2d2a095c4e314ba 0x4ae09582758626 0x23404282f30561)))) (q (q (q (w 0x1ca4342838106fe 0x3c00482e50092 0x19343a744738022 0x1d0c095877908e6) (w 0x2340458085094a 0x5f42018769035e 0x2ce4190819b0ea6 0x44004800f0032)) (q (w 0x442388b288257 0x4400c818f0e62 0x4ac25e8009001e 0x18e40d782d105a6) (w 0x4ae0088b3905ca 0x23d2239c2ad11e9 0x16cc02387710bbe 0x13463ab80330b62))) (q (q (w 0x188c20883a314ed 0x1dc42ef89dd0aee 0x134411e81d503da 0x2b0c3af80330516) (w 0x134601e804105e6 0x16c43b88449008d 0x134411b823f03da 0x8fe020803d05e6)) (q (w 0x1dd45aa89990ee1 0x1d7c1158201147e 0x134617280410eae 0x166c3158565060d) (w 0x1a9435a86f90782 0x265c100822d04de 0xb943ab875f0066 0x23a4137822c860f)))))) (q (q (q (q (q (w 0x2d540ec88c10282 0xc1c3ba89990ee2 0x2b0c11f874709a2 0x1d7c1e784a50e86) (w 0x18e40d780410eae 0x61c0cc84030ed2 0x3c00c819b0ea6 0x42417280df0012)) (q (w 0x4ae0088b390256 0x1cc40d780d50979 0x240078019031e 0x4ae09580111672) (w 0x2dfa0ecc059145d 0x12943ae8043007e 0x642018769035e 0x4ac0088009001e))) (q (q (w 0x24fc2ff8046847f 0x2d4447b8517007e 0x1da432687fd018a 0x1d0c0d784bd0806) (w 0x3c1728639047e 0x2fa2183c0110012 0xfc1838779118e 0x4ac20187690086)) (q (w 0x3c00c823f0e86 0x231a095c0110012 0x100c3b48043007e 0x11e42528906847f) (w 0x43402780210eba 0x20b4046808b010a 0x19e41a082c7088a 0x3c00c823f188e)))) (q (q (q (w 0x4459c81af0012 0x18bc20187690c72 0xb9409582b9056e 0xc1e0628778847f) (w 0x3c11f86530e51 0xad43a780110012 0x21404682e50256 0x8fe068812b8116)) (q (w 0x100e11380a10455 0x4439880cd0255 0x2444268c009001e 0x2411f87430032) (w 0x1da226ac011001e 0x10c01f84650942 0x23b428b847709e7 0x6426884e50e76))) (q (q (w 0x3c004823f0e86 0x7e420644fb8022 0xcc34f88bb0d86 0x103617287570ebe) (w 0x1344634864d0ef1 0x44004800f0032 0xce421b837e8a1b 0x93418883010642)) (q (w 0xe743b881ad081a 0x12b43ae89e3072e 0x280c23b876908d2 0x1de4160811b1586) (w 0x14343fe82b516da 0x13442728107035e 0xbd426a823f0e86 0xb9431c84fb0256))))) (q (q (q (q (w 0x44004800f0032 0x4ae02487fc8237 0x1de40d7c0c50c9a 0x2400780e71832) (w 0xdfa11fc2e50022 0x1a24337864d06c6 0x22c60c8779018a 0xbd417282c3011a)) (q (w 0x8fc39f811b0376 0x1cc42418b94847f 0x44004800f047e 0x17ec2ff8a748603) (w 0x18c2206c7570ebe 0xb1646a82c50b26 0x16c43a3816d0339 0x61419f82c50eea))) (q (q (w 0x1df42768529081a 0x2d6c34486870ef2 0x14ec3ab875f0066 0x1194073848d06ca) (w 0x4439881b50eba 0x130428b8009001e 0x118a0b6c2e50eda 0x1694379860f0b7a)) (q (w 0x61416287750786 0x1d5c3af866f081a 0x39c04680430082 0xc8458642c585ca) (w 0x17dc2f78681008e 0x156422585e30c32 0x13b416287290d0e 0x11940088009001e)))) (q (q (q (w 0x1db4260851701ce 0x3c0d7440d85ca 0x6be17280110012 0x1234180816d0589) (w 0x1db429284650c72 0x32040d7877914be 0xb940668b3901ce 0x3c008823f0e62)) (q (w 0x1d1a0b6c11b0012 0x18143b889fd1352 0x39c0d7877902da 0x1cc417280cd1672) (w 0x240078011047e 0xf3c206830082db 0x155c2ac84bb07d2 0x1de40b687290d0e))) (q (q (w 0x123428b8c81035e 0x33459c80e70eda 0x3c11f8731036a 0xb9431c80110012) (w 0x119424184710236 0x5fe0bf82e482db 0x1cc20d7c4290885 0x1cec0d9817f162e)) (q (w 0x44007800902da 0x1cec0d9830f060e 0x44004800f02da 0x6ec17a811e82db) (w 0xf601e803f0956 0x3c0bfc13b01b1 0x1da401e800908e2 0x1dd201ec11b02da)))))))) (q (q (q (q (q (q (w 0x10c02085ff0b56 0xb9431c86750bee 0x10c01f84a10a2e 0x2be2020c16d0ed2) (w 0x4e42698151035e 0x13cc60684a908ee 0x1ca429886530932 0x214021803f0082)) (q (w 0x6d40b687690116 0x4401e87310236 0xf63a98009001e 0x126429883790ef9) (w 0xf40d9873f0956 0xfc238816d0ed2 0x2a2201ec11b0086 0xf4483811b0946))) (q (q (w 0xfe042808d0116 0x1cc4020c31d1329 0x2ca4004800f0022 0x5ca021c011007a) (w 0x1de4344864d0256 0x34459c80e70086 0x44004800f0ea6 0xf4483811b05ca)) (q (w 0x1da4042808d0116 0x22c1f24043807e 0x10f208dc085011a 0xdbc4c0826f0142) (w 0x63418d8373021e 0x44007811b0e62 0x19343bc87570066 0x39c651874f0012)))) (q (q (q (w 0xb9431c803f0ed2 0x234045803d0086 0x34439f4009810a 0x22c01e89070012) (w 0x2992004c085011a 0x16342dc400f89b6 0xce2c683ca8023 0x16da01ec58d0b69)) (q (w 0x1684023403f8b1a 0x2162d380468087 0x11a045c5a3008d 0x16ac023408d8b4a) (w 0x46e2c682208143 0x11a095c58d043d 0x16c402341398b5a 0x6be2d7804682db))) (q (q (w 0x11a109c213008d 0x182c023421f8c12 0x8fe1e380468443 0x11a10cc219008d) (w 0x86c023420f841e 0x85e10b80468437 0x11a162c945008d 0x262402342e59332)) (q (w 0x2e2c6800a8603 0x11a183ca33008d 0xcd4023437996b2 0xf1e55d8046866b) (w 0x11a1e5cb75008d 0x2a8c02343e5925a 0x1036533804687d3 0x11a214ca87008d))))) (q (q (q (q (w 0x311402344379472 0x12662d48046887b 0x11a25dca05008d 0x244c02344d1927e) (w 0x13ce3c8804689ab 0x11a223c447008d 0x45c023449f893e 0x13ee29c8046822f)) (q (w 0x11a286c919008d 0x16344e445279826 0x15be47380468a73 0x11a2d0c58d1665) (w 0xb8c02345a3951e 0x169660d804685c7 0x11a1adc35b008d 0x313402345a78d96))) (q (q (w 0x16ae45180468b53 0x11a1b3c367008d 0x30ec02343338666 0x15e62bc80468b5b) (w 0x11a2d7c67b008d 0x16341f345b198a2 0x16d6663804687cf 0x11a24ec49d008d)) (q (w 0x163454540479386 0x16de2718c428b1b 0x12842fb85170cf9 0x7d406d80a10e72) (w 0xbfc02489971172 0x16e619c82b50726 0x134c1b08c830ec9 0x102c06a88470e62)))) (q (q (q (w 0x174e00484a30a76 0x14ec25883610721 0x1ca455a83a88723 0x1d0c32687fd0c8e) (w 0x3945a445ef8366 0x300c085836f04de 0x2ca4398818d11c2 0xe1c3318661083a)) (q (w 0x6360d9871f0dd2 0x1d0c0c6831b0751 0x32341d4418d8366 0x6cc3a185d30032) (w 0x1d920c6c18d0e72 0xcea0c6c18d0bde 0x1004204840b0722 0x1d84319866f00be))) (q (q (w 0x17e0048365031a 0xbd439385b90ec1 0x2d04160875505e6 0xcee02f873b0c66) (w 0x151a1c8c4a5092d 0x25ca1d4c52315e2 0x83c04645d3806e 0x1644c6810c8bdf)) (q (w 0xf0458e45fd8316 0x182e0ef89e68c13 0x199a091c3110245 0x2404a460d89d6) (w 0x1996004881a812b 0x2492333c00911a1 0x24200466b8012 0x102e004840a8803)))))) (q (q (q (q (q (w 0x102233dc0091269 0x241f244098012 0x19f6004893087cb 0x7ba33fc0091281) (w 0x244a741ef8012 0x24600480908d27 0xb8a0d4c0090351 0x2442342e38012)) (q (w 0x1b1e00488308d33 0x3312018c0090061 0x2423d46cb8012 0x8ac12c822c8013) (w 0x1b3615789c688f7 0x9f40b480b10129 0x282c16e416986fe 0x1c0e07380488d9f))) (q (q (w 0x1c7e12f82590c35 0x12410380df0609 0x183c050430585fe 0x1cde1b087e88e6b) (w 0x18ac2b18aaf1175 0x330c56285770172 0x1dac41e886703aa 0xb0460583a30742)) (q (w 0x2a4c550887b15c6 0x223a39fc5df05e6 0xb1239fc73f13fa 0x2a541d84747894a) (w 0x35443d43b18f6a 0x20843cb81b30e97 0x20843cb83b10e7e 0x225239fcc910e7e)))) (q (q (q (w 0xb8210ac893042a 0x3044638474f93ca 0x85432388928ea7 0x3ca10ac73f0fa6) (w 0x2c541b640f3847e 0xa7406e475786e2 0x1ed40e18c11111e 0x219c06a8aa1057e)) (q (w 0x2024238876b107a 0x1f4c06887970c9a 0x37644981d50e7e 0x17b4144c289111d) (w 0x225441e88670cda 0x1e5c32688090c8e 0x1ed45a087ef01a2 0x1cfc3e980dd01aa))) (q (q (w 0x19243258ab106c2 0xd8644982151042 0x1ed441e88670511 0x22545a087ef01aa) (w 0x1e5c32688090c8e 0x1cfc3e980dd01a2 0xa2644982151042 0x19a414483b50b11)) (q (w 0x192c32480dd06c2 0xbd405540dd9126 0x1fbc10083c68157 0x29ac21c8855044e) (w 0xa743cb86bb0182 0xb46088c710032 0x19b405582c103aa 0x1cfc3e980dd0c9a))))) (q (q (q (w 0xa2644982151042 0xe8c3f7818b1495 0x1aec06089dd0872 0x2b8c63880190f2e) (w 0x202443d883d10ce 0x2ac16081d5005a 0x208439f87d301ba 0x1bf43f74019842a)) (q (w 0xdd44ee8cb70746 0x219c3cb86bb02fa 0x202443d876b107a 0x9ac55c857a86c3) (w 0xc442ef829d0c46 0x7341b080cd0f6a 0xa2444780190386 0x202405582c103aa))) (q (q (w 0x191c326866d112a 0x37444982151042 0x16a00cc73f0fa6 0x1c2c355869b0b22) (w 0xe8c55b845b15e2 0x8bc2bd868f17e2 0x20f431989e7044e 0xa7431181df0ed6)) (w 0x513 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,8523358267),(2,8523522113),(3,20937592543552548705730212672303054852),(4,9445602261634724995232),(5,828762948025606247),(6,128657491853445),(7,8389353557),(8,128106527785063),(10,128657491853459),(11,128657491853475),(12,8707872130067476742240),(14,23576857594766550171230217),(15,26391030841349),(18,382846103252606981),(19,7969822190145161576581),(21,125358554259597),(24,108312969625746),(25,13423403111),(30,128108407095399),(31,128108406833255),(32,1024029),(33,130857454583910),(35,1062975417483559014),(36,69822948237334),(37,64987179224166896868991112),(45,9740205143287027277828),(46,9740205152083120300036),(47,9334782164709875376193),(48,8560248627436069265541),(49,1026937271796375576),(52,70125113998062017867710609),(54,941344691298836612),(55,574464631308560197744541761668),(56,3006729),(59,10404346509174138716187),(60,869295895367360566),(65,14942214005766452543494),(66,127556637737062),(69,130857454321766),(70,1071984267951915110),(72,9445602263284059545757),(73,53332622811168),(74,11678236816),(76,2190755281858463900940390925271046),(80,130855172620390),(85,77681601432501593035972649),(87,1144036915731415198),(89,7248584739),(91,69826907660335),(93,148378067374697886293966857694287319236631),(94,102266796163139),(95,436895898468065305),(98,16979574869),(110,123159597514848),(112,160630226750391141527820944769468277506052),(117,2393576901411878191349221695012880),(118,10256777031044749778962),(119,10256777044239291965458),(121,7969961824273598406758),(127,4686004479408149856347),(128,117658348617879),(129,117659959230615),(130,963870386419851410),(137,12215132311),(139,855784545454334054),(141,819750800901554279),(144,122608030015634),(145,12961311751459169143114114926414708740),(148,140212619938585350100124480939458646032388),(149,783718705347706983),(150,54432000286788),(152,59380540940329),(154,2576158201926111010773088008798214),(155,128654740119714),(156,128108474212454),(158,10884146518071693852718),(160,19607695129203419520865495694713159684),(162,47832447049753),(163,3579051189255476060186),(164,30238650376217),(165,77682818917606607830581289),(166,436900846605951005),(167,88305848018251058219680313166623706040786443036573700),(169,8523653167),(170,53332488216599),(172,314472436869225424988869468166),(173,4686004453566807531547),(174,4686004452467564494879),(180,77378373754333815217905815),(182,128106594902118),(183,138549337751580),(184,8389402709),(185,17181941886),(186,1031424381300129846),(189,2751668229),(191,954846693685231645),(194,69826370846775),(197,22541934731281),(198,729663412841750553),(203,138546988621889),(206,19608181959034339802322495421376831510),(207,436884902009765913),(211,1135000025904070780),(212,106114550341785),(214,125905155538984),(215,128108473950310),(217,5704785945),(227,30239791325219),(228,10847144907794861588519),(229,8389435421),(232,68725181620284),(236,3800358072196287201305),(243,1582208708279871308746537518120969),(247,7932969247590541803664),(251,1148524020201087126),(258,10846928735012546469922),(259,10847144907794660253730),(260,10847144912193109418018),(263,92919941062758),(265,100616656707686),(266,123153624596545),(267,96218475946086),(268,100616522457190),(269,100617059360870),(270,3579091715055656681489),(271,140203773485158),(272,140203772993638),(280,139652271947804),(281,136129065402321976787519673158081850843142),(282,139648245416020),(285,237708971094752496350132379657),(287,118210990497894),(289,4353854987594686259231),(290,117110874611776),(292,34088887476259),(295,26391030734853),(297,68726255427652),(299,68726255427613),(304,12818833511),(307,53330676506649),(313,4686004452467564494895),(314,68725986992187),(317,8389263401),(320,982944340497973623083117985798),(321,269900248336117315810002976774),(324,554635524979574763896995151913),(327,68723839262767),(329,138549337989244),(331,35738154885167),(338,292766963879583761),(341,6088155213235491242012),(342,68726725288027),(345,70124781916130796891324580),(349,8389361724),(350,531478637804216339),(354,972895730502123622),(358,34088551759894),(362,563005484463104005),(363,16980418686),(369,7121267468501817434214),(370,1031442525658071142),(383,69822948237350),(384,1031441426146426982),(386,172880391391568124506847047286924408569860),(387,76775239122699144586920038),(388,160626238498426985074362314996870866403332),(391,69824693149720),(394,360328107061944337),(402,534943488494844467983945707837240998150148),(408,4362313753),(409,100616656568422),(410,1062975419631042662),(413,76470609352344884875354171),(417,1582186424452580546205703156662278),(419,2751774728),(429,842273747377504358),(431,1148519072331473055),(435,104465886945382),(436,15905701936),(437,292766965087789088),(444,1071984266945257574),(451,89070240825411),(454,963840147165290563),(456,999917329072070854),(457,109412279795844),(466,11953868503918762827780),(467,486444291267928105),(468,572022030372405279),(471,8389492801),(472,1008892084880941081),(474,1053968221517553861),(475,116561924391109),(476,8412706208291128705224),(477,572016533485404219),(480,179226167279687),(481,179227241021511),(482,179227241136199),(483,1062975419899781222),(484,14362935495),(485,7969961824275611672678),(486,53330005188633),(498,869295343665283174),(499,1049460773397643367),(500,8559861263435309965394),(503,574467049787519289210976862233),(505,486445391383642117),(506,382836206641291283),(510,14942340130748496445506),(511,4353895523839958990921),(512,112710814679172),(513,22542538801169),(514,1024092),(515,1031445275377049801),(516,120407396073604),(517,129203489095812),(518,69218936178212807294337126),(528,9887945731261939687428),(529,69825901404230),(531,17047724158),(532,1144042963783434342),(535,2150158270771006118232481115291654),(539,1071984269093052518),(542,1031433177661751398),(545,114912656949392),(546,436900842579345425),(547,1144053409143898214),(548,11073806437),(557,12396644407632368042000),(560,436889300727308305),(561,14499618272979467206722),(567,14757800630218742456338),(569,309517654618940828347625881606),(573,33537856421896),(584,67405547480326508163293320),(585,106179065807096378569038423019682686615556),(586,2069055869455262977641776607903760),(588,8781618563517892575334),(590,60755311598653848641806438),(591,8191327264457543041126),(603,454917444138770437),(605,70125667499472763986296934),(607,1153061705292898464),(611,6913040425),(612,423388948615323674),(613,1582191373794627758048966672064521),(616,999917328266346598),(618,968384433085554790),(624,55531847458893),(631,118779396932022974044848134),(633,567036991072847916094341660774),(634,2150173130585465956269840052797468),(635,139102448681018),(637,1071974370401108070),(639,10256772556582583205911),(646,7933005282983690838118),(654,436899747496984607),(659,1044943977483362406),(661,12913153249393756520478),(662,12913288357382577635358),(663,68726255288356),(666,1031414483010723925),(667,1144037465621479582),(668,17046626407),(678,1157564200911495232),(692,973056536625236998775969464324),(693,14905446649199623692322),(695,1071982616738316390),(697,140200686051494),(700,574464024742419781414476505113),(709,8707908163813372436644),(710,824251101054394471),(712,17594266624019),(715,64878367531078),(716,572022030775107622),(719,128106528039079),(720,14362271847),(721,7896035226495378194534),(722,828762947690086502),(723,8560181062994285076582),(724,1031433178601300070),(725,855785096552456294),(726,1071984266005733478),(727,8559861263433162252343),(728,69218936178213907745538150),(730,8449568162993879007334),(731,68726255525973),(732,3286111874182279991454405558083609),(736,6778331174),(737,486444291267928132),(740,5704925261),(744,531457195313979417),(745,212945636025510547506212257796),(747,106115154362515),(752,8389304349),(757,76473302878760409291653204),(759,8781695123062290407526),(762,35738289143849),(766,193140711459945228117802688516),(770,68726255427657),(771,13503584176538450182190),(772,98531808194111718644039715),(773,486444290798067753),(774,563009333559263261),(775,139654017663150),(783,60480387555345),(787,117108861239320),(818,106115691405456),(819,140200686117008),(821,106115691372688),(829,70125667436400930001584260),(830,106114550341789),(831,1153027619761234077),(839,59380406231075),(840,14351864145614343290884),(841,106114751733918),(842,14499438098204019703812),(843,6510092317),(844,120960776315042),(845,14647012050793696116740),(846,14794586003383372529668),(847,14794766178158820032578),(848,14610172612439680614406),(849,15089733908562725355524),(850,15089787958356128956422),(851,193140408490553001469529890820),(854,3350793),(855,53332622581777),(857,14351918195407746891782),(858,14462598659850004201478),(859,7382859817),(860,14794640053176776130566),(861,8117522257818525302825),(862,160631556160955848766570368327061680029702),(864,3252503),(866,7382802480),(867,9445602263284059603097),(869,9371729704300569567350),(870,62871263824369477196325004),(871,8818372430181056897142),(874,3252519),(876,3350823),(879,3219773),(882,2576158206762478317970666287341574),(883,802215371406646180177395392537),(884,89070240825351),(886,3219781),(887,3252549),(888,3318085),(890,3252551),(891,3285319),(893,147019596748406151595960239036282521747460),(895,14610298737421724516418),(896,69826908086334),(897,572004985391734809),(898,15053020595190753755202),(902,10884011393588184809488),(904,8389492765),(905,12396707466273219805200),(906,88859811120687052333850632),(907,3318111),(911,7382474789),(912,53332488200209),(914,900808995714924616),(915,756693807639068712),(916,1144003375592931454),(917,1026909785281298532),(919,13540234422471194910724),(920,729668911339962396),(922,9371999940620586369126),(923,76473192148755271688724576),(924,963859390498111574),(925,864780198695960640),(927,15033770080),(929,954852191243370580),(931,968391031363125350),(933,123155839189076),(935,6789226060323517440036),(937,1031447472319438944),(938,819744202422255670),(939,3136315823438357200925),(944,729666712316706840),(946,1134996176338190460),(950,423386199433338905),(965,15952379012782814584258855099150073862),(967,5963342891073465657916917121663016),(981,1053962173800874068),(983,8560118005452407636017),(995,531480286870331427),(998,60476360892425),(1009,1416257950998200960151459666791067188532920324),(1022,837758600931737658),(1024,959355791541944348),(1034,1144006124372000887),(1047,118477608307068424572575750),(1049,68725584339004),(1051,105564458917952),(1053,97318457376927),(1055,6778650672),(1057,8560320691077555454084),(1061,7248412737),(1063,3763523139640452431888),(1065,571987392601645097),(1071,1135035763589218428),(1072,490932495651774489),(1073,55531578957860),(1076,53330676514841),(1077,292766965087789104),(1079,828762947555868816),(1081,454911396825112612),(1083,77378373727303969975492752),(1107,1031445275444158665),(1108,436899197472735261),(1109,53331481591837),(1111,56631425949743),(1113,4353823461296977666073),(1114,391858252256043033),(1115,495452588020785193),(1116,391847256133091353),(1117,2150158270771006118228631549427716),(1118,436896996301971481),(1120,1582191373794258791636246970105860),(1122,125355601207443),(1124,12282306724),(1125,7822284248205931012137),(1126,309514329150460072294183280646),(1127,13221142610),(1129,563003286043754525),(1130,495452587550883862),(1131,68725181480989),(1132,4353927053985890885673),(1133,2576175538224595779991507235373062),(1134,122604070289518),(1135,486445391383535689),(1138,69826236964912),(1140,1582191373794443236556237485244420),(1141,436900847075991581),(1143,7896035226495579521170),(1145,2150158270771006118235229424582662),(1146,267426181904570926632681062406),(1147,572022030170808375),(1148,1031434826929193113),(1149,101715093749800),(1150,91820294275113),(1151,454903697760395289),(1153,123616244075262640916799494),(1154,1157564200911634496),(1156,30239321513992),(1157,68725986992210),(1159,6778552361),(1160,53332018757661),(1162,3763460089245669244944),(1163,5839167556),(1165,574473094970082794893888233608),(1166,15369437353),(1167,15369314457),(1168,138550947848221),(1169,12349415587),(1171,1134990673343651864),(1177,1024065),(1179,828762948092846230),(1180,1044961021927170212),(1181,12953395364),(1182,61030076817476),(1185,8389435452),(1187,139098690371612),(1188,1148519072331456665),(1189,53330676416541),(1190,869297544769233046),(1192,16040550574),(1193,68725986787357),(1194,116559575195732),(1196,737830399441419373901104037900),(1197,68726255484988),(1198,69825498636350),(1199,12550389884),(1200,68725986992196),(1201,9371810715761507786807),(1202,69826236964944),(1203,1135030257842659389),(1204,138551351525437),(1205,100063477383175),(1206,30239724216328),(1207,59380137852945),(1208,59380137992209),(1210,59380540940324),(1211,2576158200716668637286199669686278),(1213,14352044320389790793794),(1214,866596112242180292797012377630),(1215,30238247641096),(1217,391851654649405465),(1218,1044961021926908037),(1219,495452590638030889),(1221,262469585527588075253608267780),(1223,12953354393),(1224,463901001410486308),(1225,64874877435911),(1226,1024060),(1227,463904850171019305),(1229,47832447000584),(1230,968375087236694169),(1231,436889300727308313),(1233,531478088451285062),(1234,1044961021121560709),(1235,35738154770464),(1236,40134926082070),(1237,70125113957525223174881425),(1238,56628808589347),(1240,118761685434463),(1241,531457195314110505),(1242,7969961783589318647863),(1243,59380138057776),(1244,8412553022122190364713),(1245,2576128490155725788155753800007686),(1246,6174711875),(1247,531472590490353686),(1248,855785096552456355),(1250,463922444504834121),(1253,40134926139417),(1254,13221199957),(1255,436889298781052953),(1256,12282265753),(1257,968378385838825625),(1258,4362567712),(1260,55531511914569),(1261,55531176370249),(1263,34636696854536),(1264,6913040420),(1266,91812442480676),(1267,486444290798067748),(1269,972895730301067417),(1270,8560262142083443769413),(1271,968375087236694163),(1272,17047142519),(1273,53332488560672),(1274,463906499706937385),(1275,138552760615036),(1276,90714071703560),(1277,4362559543),(1278,15369511081),(1279,140754468610253),(1280,9335047913369357680668),(1281,6174728277),(1283,995415928669397190),(1284,131400163311678),(1286,50583374045252),(1288,9298154428528259072029),(1289,59376379633681),(1290,2555776748051376657561661292544006),(1291,6644531285),(1292,2072702),(1293,1144019321196298385),(1294,1044961021860053156),(1295,1582186419313723367543556622385158),(1297,292183169190877664491053064261),(1298,2576128491667288936085706539925510),(1299,8191327264457341984921),(1300,495452589698654230),(1301,68726725288021),(1302,831924723608161131886698168329),(1304,4161200135),(1306,4353854987594686193689),(1307,50583239729157),(1309,58830785101883),(1310,69825901404198),(1311,1582191373794258791633498526580740),(1312,1148536115432972441),(1313,14757827656764711682078),(1315,1053962173263855674),(1316,139101912367128),(1318,1507365),(1319,54429986775078),(1320,262472608100405034160608231430),(1321,55531042054180),(1323,8389361741),(1324,67103352950386161659338793),(1325,1053962173263904832),(1326,6174711827),(1327,8389304397),(1328,22542404427784),(1330,6174761045),(1332,1582191373794443268086383283216388),(1333,328789163828871193),(1334,53329065615377),(1335,2576128492272046993798200480104454),(1336,1771072099553774870551),(1337,463926291654434857),(1339,250093812170447533423001124868),(1340,8523669566),(1341,109406776270916),(1342,21103685173510305193048165337413173254),(1343,2576128492272047016320048250077190),(1345,16039903280),(1346,5369307143),(1350,53332018872349),(1352,91817744588901),(1353,12953395363),(1355,963871487609323672),(1356,6789226004247954530312),(1357,59380406698025),(1358,35738288988189),(1360,123159597826144),(1362,204807),(1363,53332153114653),(1366,954869234881167414),(1368,1053965472738410592),(1371,267424065509542275246322860048),(1374,572022027821768727),(1375,69826169839664),(1376,531454995149824019),(1377,6510305365),(1378,7181475876),(1379,15053106167431964409916),(1380,8523669598),(1381,869295894964731967),(1382,69825901109307),(1383,1053962173263708200),(1384,64878568857667),(1385,696387),(1386,7181475881),(1387,118780688424810906686865444),(1388,19042611016973841802141704),(1392,69826907693103),(1393,123156174733340),(1394,26391030816776),(1395,572022030372134943),(1396,869299193969320086),(1397,38387305919409498479984711),(1398,98531808194118316653608998),(1399,1947304459941199242945950717706246),(1400,69826907480095),(1401,14905536726140376105006),(1402,16617074145268167293809603641629261828),(1406,5704917069),(1407,572010482949677085),(1408,100066431017014),(1409,119686534126683053747281926),(1410,69825901404225),(1411,292766965087723561),(1412,1024059),(1413,12913153249393488076830),(1415,328801260268757017),(1416,647216),(1417,50033483800605),(1419,10872922136),(1420,436879402505281544),(1421,2147688455),(1423,130307833233605),(1424,125908377215145),(1425,328785315336847385),(1426,69823350923305),(1427,18444864046566870888793636277804122116),(1428,10872922196),(1429,118210252169369),(1430,4353931535042644164655),(1431,855785096552423587),(1432,11879170156),(1434,743134073912107033),(1435,4228112409),(1437,118479416146543790589607942),(1438,1139536064681705572),(1439,436884902009708569),(1440,12953510052),(1441,12953509925),(1442,116558769324056),(1443,970583377773530561307455127558),(1445,68725986992188),(1446,51682885672982),(1448,572022031244550199),(1449,5963280979563874981633266538528776),(1450,55531041792005),(1451,8389492795),(1454,531478637804183571),(1455,116558500888616),(1456,88515585318937),(1457,4353895519990527082518),(1458,59380809375812),(1459,18144022437896),(1460,68725181472797),(1461,61026049794084),(1462,68725986779165),(1463,572013781484757033),(1465,572010484828954679),(1467,900808995714433052),(1468,1139539913710534820),(1469,68726255534121),(1470,69826371133527),(1472,391847256132993049),(1473,9777152703221035737092),(1474,14499438109751106387972),(1475,56631627276329),(1477,100616455266454),(1478,22542136057861),(1479,1135012669750517824),(1480,255041340828938943801141018628),(1481,7822288782596716560530),(1483,212947450041573385342862540804),(1484,328785314934104086),(1485,17614238560734473457059873700251623430),(1486,9335119980317432561722),(1487,53328260309014),(1488,17115798315010545161176011238201753604),(1490,9445602261633785397393),(1491,1135008272509534236),(1492,7969898772232433369169),(1493,60479649685552),(1494,4353927053985891147849),(1495,205521622862499596563317391364),(1496,51682885673030),(1497,968378385771602067),(1499,572010485164728393),(1500,454907547997511750),(1501,534845713462633788495095996454),(1502,8389509168),(1503,16979238977),(1504,972895730301059224),(1505,53332622778400),(1506,7382802497),(1507,68723839320112),(1508,463918595744276488),(1509,9297978736455878959163),(1510,463918595274252305),(1511,572016533216960585),(1512,1044936279962468485),(1513,314470320990737138909272211462),(1514,8389484604),(1515,21103644603738431148913084906686513158),(1516,855785096552390815),(1517,101167352037399),(1518,2150175607069896720337866078683142),(1519,572022030372397118),(1520,68725987041340),(1521,3800421139085892444185),(1522,9298122851643283415063),(1523,1144014371111755800),(1525,35665341045682192544636950),(1526,138552692867137),(1527,53332622319625),(1528,7247896585),(1529,35666890761363059643064389),(1531,495429497336963110),(1532,436900847076057105),(1533,905319193217540233),(1534,3221561351),(1536,140754467790941),(1538,53332622934089),(1539,572010485097168925),(1540,59380406312996),(1541,59380406591556),(1543,279255615845670938),(1544,15369437347),(1546,1053967671761666148),(1550,436871705521209361),(1551,68726389776420),(1552,9445602263284059660464),(1553,139646433460309),(1554,8389435457),(1555,116561118134321),(1556,828762398336139292),(1557,125355198021660),(1558,1144015471764545662),(1559,140198201999388),(1561,1135008272509714556),(1562,680108420758151238),(1563,436900845800628241),(1566,69825901371479),(1569,8389435484),(1572,7382802479),(1573,869297544769233062),(1575,59380406591561),(1577,55531042054185),(1578,8389435451),(1579,55531041751045),(1580,563009333559468092),(1581,35667112149311342629928983),(1583,252563344060155608334577418256),(1584,463904850170945558),(1585,653654103178505948025053118473),(1586,328789163828871173),(1587,8389361693),(1588,8389402653),(1589,6107602973),(1590,727941387860523880917416353831),(1591,68726725189661),(1593,35666521794946491247411209),(1595,35736879628317),(1596,436900847075696665),(1597,15052975561944064507934),(1598,105563989155904),(1599,139103254085690),(1603,9371783728248738267177),(1604,11342651420),(1605,68725181521949),(1607,572010484829167638),(1609,139648849617022),(1610,9371977414924458672254),(1611,139649319379070),(1612,64877494984711),(1613,53330676359197),(1614,1416244338872533471694243988161708111012429830),(1615,328789163828887577),(1616,139648849649790),(1618,2576158200716853136254335327649798),(1619,10268344348),(1620,92369245077544),(1621,123155570753564),(1623,1031447471044313184),(1624,2760969),(1625,68725986992193),(1626,7248584771),(1627,106115624263846),(1628,463924643527991334),(1629,864784048261840960),(1630,954856040809250900),(1631,963870936913879126),(1632,237708971094869580593655521284),(1633,1008899236337696864),(1636,1026926279431553061),(1637,572013781216206870),(1638,95043462222458291947203576251559880482925205348466692),(1639,117108189134872),(1643,1031441425005477912),(1644,4686004472810408820758),(1645,572025876515373116),(1646,116559104868380),(1647,2761029),(1648,2150158270771006118236879430336518),(1650,292180146544197145004463169561),(1651,22542538645512),(1652,531481385576554537),(1653,16949360856853033301863918540675104772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37443d80c51125 0x17b4144888e86c3 0x224c20780190b9e 0x37443d873f0fa6) (w 0xe84144401986c2 0xa260ef85df0af6 0x37443d873f0fa6 0xbd43a9437586c2)) (q (w 0x19243258ab08873 0x223a00cc0191126 0x854410843906ea 0x93c0a78c7e86eb) (w 0x18e40c58149038e 0x53e3b5883d10ce 0xb9c5a088fd13dd 0x280c442814f0fde))) (q (q (w 0x224c10a88210f6a 0x37443d801909a6 0x1f4c14e83750f2e 0x98a0a7c0c90e7e) (w 0xc7c12889590842 0x7f40298a3f0612 0x71c31c8227045e 0x27345bc4421849e)) (q (w 0x10840ea81df111e 0x1a6c35886db0dc2 0x219c0e3824f14ba 0x134c10a876b107a) (w 0xdd43cb80dd10f6 0x4ec39f87d3053a 0x143c2808ab10b7a 0x223a210c0191126)))) (q (q (q (w 0x2b8c44a8c110512 0x10843f782e70c8e 0x224c10a88210276 0x1cfc3e980dd10f6) (w 0x1a5459d83608843 0x93c52e8477175e 0x2e4c3f7818b038e 0xa740a784210f6a)) (q (w 0x6426983750f2e 0x1f4c3b5883d10ce 0x21ec10a88210e7e 0x32c2da401981ba) (w 0x53e19c8a7881bb 0x2ea10ac31d1955 0x124330883303a2 0xad4189833916d2))) (q (q (w 0xd860b684ba8177 0x18c210ac2150031 0x16cc4d24375856a 0x13c410a82ba8843) (w 0x34443d80cd0f6a 0x10400c42158032 0x12ee4ca80188873 0x259c280c93b1041)) (q (w 0x12ee25d80190cb6 0x2e1406f8beb0f15 0x1c2c3848281064a 0xc9612780a708b6) (w 0x1fc04080df164d 0x3c1928a690216 0x1dac5a087ef15fa 0x186c13d824f0386))))) (q (q (q (q (w 0x35443d829d0bc6 0x219c00c89331042 0x8543cb87b5107a 0x6cc2b98820864b) (w 0x1fbc06a821910f6 0x18cc31a8639112a 0x1ed425d87d3064a 0xf3c10a87970872)) (q (w 0x2254144874a864b 0xc7440487b50ca6 0x223c3e989430626 0x641928caf1986) (w 0x23a44d442898026 0x6cc4108b410fde 0x219c41e80d510f6 0x9dc53581dd03aa))) (q (q (w 0x178c30d8059045a 0x1e5c13d8457053a 0x1ed2192c019042a 0x642f183250e22) (w 0xec428043258386 0x330c10a87970276 0x4e00983250fa6 0x20844fe8c4f111d)) (q (w 0x1ed406a887b0366 0x215419287d30026 0x178c10a87970512 0x17dc05040138032) (w 0xa260098ae2842b 0x319c2788aa110f5 0x4e00c82890026 0x10441d28cdf08b5)))) (q (q (q (w 0xa2610c85728033 0xa0411680530d41 0xec611f8bc0864b 0xf7221cc3390b5d) (w 0x8fc04244bb80b2 0x192432587368a03 0x191c33a88748a1f 0x162a21fc43f0882)) (q (w 0x12bc009458b8862 0x16be3448012895f 0x4a0dac1b50025 0x1a0c00945b58d0e) (w 0x141628280128b7b 0x4a258c4b10025 0x1174009450b8a16 0x141e283801288bb))) (q (q (w 0x4a284c5090025 0x14c400945038a06 0x153e2a780128a63 0x4a299c5330025) (w 0x12d4009445f88be 0x12a62548012896b 0x4a255c4ab0025 0x128c00945538aa6)) (q (w 0x6ee0dd80128947 0x4a2a8c5510025 0x13f400944f989f2 0x6ae0d5801289fb) (w 0x4a0dec1bd0025 0x157400941b98372 0x155e2ab80128abb 0x4a2acc5590025)))))) (q (q (q (q (q (w 0x156c00945558aaa 0x14de29d85368027 0x144a288c53b0a21 0x14ec0e045138a76) (w 0x6fe29d81be8383 0x12f225cc53b0971 0x14ec34544bd8a76 0x156e2828a008a77)) (q (w 0x143a334c0890d95 0xbb4004450f895e 0x1a0e31f88f68013 0x1b32343c63f16a1) (w 0x12b407941b7836e 0x5ae0b58bd881e7 0x3362344c319167d 0x19041ff463d8c7a))) (q (q (w 0x1a2e257873687ff 0x21a20adc63f02b5 0x18fc05b46ab8632 0x3ae32280ea816f) (w 0x16e2358c3390f1d 0x63c11945b98c7e 0x10fe319843e8467 0x5ca2a6c3650a9a)) (q (w 0x2c4221fc54d087e 0x177c30c454d8542 0x1b36283866c8d97 0x10fe21f854d1031) (w 0x19d21c8c23f0721 0x344036454d8c66 0xfc41f581ed03e2 0x12bc06e83ad0602)))) (q (q (q (w 0x10ec2f1861880db 0x37621f88710882 0x1622036c13900d9 0x84465b43eb83d2) (w 0xb4a0f7c1ef0cd6 0x39c318848d0b26 0xfb221dc63908ca 0xb242cd43ed88be)) (q (w 0x2c0d642c98c5a 0x27f439d443f857e 0x5400b800d00be 0xb5c0f685890bda) (w 0x1106324864b076a 0x5400b800d00bd 0x239409c459394b6 0x345678725053a))) (q (q (w 0x173c2f68015002e 0x110416b864b0c92 0x188428d82828db7 0x2b245708ae70c36) (w 0x1ba41c385ff053a 0x193400a8a47159e 0x18ec220864b0c92 0x32c200428385ae)) (q (w 0x1a2c09c8283070f 0xb40f4864b0c92 0x192432583b50b12 0x192c1da83ea8dc3) (w 0x1c921f5c6db0c92 0xb437083eb0196 0x192c1da86db0b12 0xa0c34543eb8c92))))) (q (q (q (q (w 0x541c98725088e 0x161c2f6802d03d2 0xed432383eb0b06 0x29aa141c6490c96) (w 0x34452483eb853a 0x7541418441159e 0xe1a141c6490c96 0xa0e016828303d2)) (q (w 0x189c5a085b90ea9 0x2b3c02f8a5b01a2 0x2e7400a8017001a 0x110414185890bda) (w 0x192c324864d076a 0xcec523405f85ae 0x193400a8017001a 0xa0e16b864b0c92))) (q (q (w 0x19b405588cb1009 0xb5c02f82c10c9a 0xa0c2f685890856 0x4744da87de8677) (w 0x2d840a5411d85d6 0x1fe440f811d0f0e 0xcec48b8005102e 0x1934160866d0156)) (q (w 0xeac21583950c66 0x17c14185ed0b12 0x2b3440e40ab85ae 0x20143e789fd008e) (w 0x2ac02f82d70c9a 0x1f7a08ec2830bda 0x1fe402382e9029e 0x2ac32680050f86)))) (q (q (q (w 0xb0414185ed023a 0xddc00040ab85ae 0x19b405589fd05ea 0x17c326865b0582) (w 0xa0c2f685890856 0x23e047883a8157 0xf641ef8057109d 0x4765708ae708a6)) (q (w 0x32da0a5c6b70359 0x17fc0a5428383ea 0x5c0068393088e 0x173c2f6857f002a) (w 0xb5c323864b0c92 0x24443d6414b8156 0x1e844e5877e8677 0x214219dc33b1222))) (q (q (w 0xcec3e7879307d6 0x16bc000817d0192 0x31c21583ab0cda 0x160c1ca8031002a) (w 0x192c324864d0cb6 0x7b40a581d500be 0xfaa018c0ab03d2 0x31c3c9833b83aa)) (q (w 0x1f3c0f881e90e86 0xdde05581ed00be 0x1fac1c3c2e70015 0xddc428813916de) (w 0x193440287cf0e86 0x7c40f6805f05ae 0xdde01880ab03d2 0xeae65b829d13c9))))))) (q (q (q (q (q (q (w 0x1d3a1daca790642 0x4e439280c1053a 0x8ba1dac2e7076a 0xb4417f81f90926) (w 0xa7412782b50672 0x18cc3ad87ff0fca 0x29bc11d444181ba 0x7fc02985e50baa)) (q (w 0x8bc5fe861b0c42 0x7fe2ff829d044e 0x4e453c8ac902c6 0x18cc1da80bd0882) (w 0x2dbc1c38782876b 0x1e143b0878d0272 0x7c40f681d5076a 0x4545d4438783d2))) (q (q (w 0xc8416f86210232 0x2dbc0ba85ff14f2 0xe4c392829d0272 0xe1c06382f50ffa) (w 0x19342c081e903e2 0x1efa1c3c0ab05ae 0x1f2409c843f029e 0xb5c32683870f82)) (q (w 0x53e01880ab03da 0x32dc1c983510e69 0x8a40fa83878bae 0x75432386490022) (w 0x2ac0f481f103da 0xed60a783cf0062 0x2b4c23285c91449 0x1ce40638794887f)))) (q (q (q (w 0x17ec28b84a1087e 0xc8416c86770cf2 0x1ce40ac85ae85b3 0x1cc40d489d306fe) (w 0xb6416f80c10ec2 0x2b4c1c3821b0b3e 0x15c58b801115c2 0xb9c1da803500b2)) (q (w 0x7c40f686470c92 0xf3c01880ab03d2 0xddc0a782d70c66 0x2842fb86868063) (w 0x5d45b7822703ea 0x7a40f881d50726 0x8bc0b081e6806b 0xce4113867905a2))) (q (q (w 0xfac3c18789056a 0x2e406380dd0c66 0x75414e8031006a 0xc60a782d70156) (w 0x1ff406383eb0f09 0x7c40ea864d0062 0xc60a780ab03d2 0x1e8201ac5af0d99)) (q (w 0xd422980bf0192 0x2b3c0d680c70f02 0x7b41bb814f0062 0x52c055864b0c92) (w 0x2fe109856e8063 0x16a410989ef0791 0xd440e6812a829f 0x4ae17782e115d2))))) (q (q (q (q (w 0x23a20bac0dd0d4d 0x37453441a981ba 0xb8606e86a085b3 0x28fa1a8c0dd0dfd) (w 0x374359437781ba 0x20e06e8082870f 0x1ae21dac0dd0d69 0x374352444181ba)) (q (w 0x124e06e8704888f 0x1a7a231c0dd08c5 0x3744bd456f81ba 0xff606e83fc8aff) (w 0x13d22c0c0dd15ad 0x37447944f581ba 0x16e606e8b3a8b3f 0x5022ebc0dd15e9))) (q (q (w 0x374577414181ba 0x1a2e06e8a7c8bdb 0x2e8234fc0dd0d79 0x37450a46a181ba) (w 0x1a9e06e898a8d4b 0x2d1a359c0dd1181 0x37426546b581ba 0x4a606e81288997)) (q (w 0xd0a35cc0dd143d 0x374481434381ba 0x1b3606e8a768d7b 0x2e6a00ec0dd0039) (w 0x37464e46db81ba 0x1bf606e8b028dc3 0x79a37fc0dd105d 0x37445d41e781ba)))) (q (q (q (w 0x1cd606e88cc8e0b 0x48a217c0dd085d 0x374184412381ba 0x1cde06e8ce08613) (w 0x317a39fc0dd1999 0x374119474b81ba 0x17f606e85fc8467 0x2ea3a7c0dd158d)) (q (w 0x37419240bb81ba 0x14592880481bb 0xc9616b805f0c9a 0xc940f680050f9d) (w 0x17e16b80ab00be 0x29e4564833d03fd 0x2dbc3ef858d0f0e 0x2ac0ea82231026))) (q (q (w 0xc432687f905ae 0x192432585930802 0x7fe018805f05ae 0x2ac0ff81ed0f85) (w 0x2aa0ffc03100be 0xcec055432583da 0xb5c2c983c7102e 0xcee0a586490c96)) (q (w 0xcf60248abd03cd 0xcf43ef80f11715 0xa74113822f03ea 0x2ac0ea833b0f0e) (w 0x204c32687f90172 0x100419287c30c66 0x164c0ff83c7102e 0x52c324864b05ae)))))) (q (q (q (q (q (w 0x2aa02fc05f0062 0x7a402f40f183e2 0x17b202fc0ab01e2 0x17dc02140ab813e) (w 0x52e34d82e081e3 0x720ffc6550f55 0x8bc1358623082e 0xc34583836d064e)) (q (w 0x2e0c02e401d8532 0xc96377835085af 0x13e4453433b874a 0xf1e10d8cb6867b) (w 0x3e401380c71029 0x9e4f882eb133a 0x19e033866b13a5 0x3e417781bb023e))) (q (q (w 0x22342558026882f 0x3e443740278c6e 0x9c44681b905d6 0x30443a140278c6e) (w 0x163606380cf09f3 0xa6c0d4459385ea 0x327c48481dd051a 0x1d4e100805903b2)) (q (w 0x1d6608580e710f1 0x13da3aec64d1101 0x2523afc881164a 0x281a3b4c1ab037a) (w 0x8fc2dd476b847e 0x1dce4fe881c8ee3 0x14523bac531092d 0xf24021442b8856)))) (q (q (q (w 0x1b84126859e8a2b 0x2b84603868b0546 0x5cc45585df15ce 0x1d8c41a8b091102) (w 0x2c40df424d90fa 0x12fc1aa835f06fa 0x18e444187eb05ce 0x63c40e824d0c66)) (q (w 0x6fe3c9813b0d2e 0x12fc1aa83c70cf9 0x18d431c88830fd6 0x31b42e0424d8c66) (w 0x1fac33f87cf0262 0x1f1c103435f8bbe 0x1104041846f0dae 0x37c345829d0546))) (q (q (w 0x12453c82cf0a36 0xad419c868316e6 0x11be5708ae70bbe 0x1b5c3e78a6d0105) (w 0x11bc3f5835f0cfe 0x1d8c41a8ae715c2 0x5cc133881d049a 0x6fc3d88b091102)) (q (w 0x22020dfc87d0f26 0x1a2a126cb0902e6 0x214c0ae8303024e 0x18cc2ef82b50672) (w 0x21e20aec29d0622 0x864190899d12ba 0xb433481f306fe 0x5743f58b4107ca))))) (q (q (q (q (w 0x20d44aa87cf098e 0x19bc17a887d0ec6 0x3343d8415d8c66 0x5760df824d02ba) (w 0x25543e781df0039 0x31dc5af401d8bbe 0x57440e801d032a 0x93200ec87d037e)) (q (w 0x620aec81d0006 0x188c5f8802107ae 0x77c14e822f0af6 0x6ac34941bf8bbe) (w 0x936179837d06fe 0xd7e12681bf0f9d 0x49609281270e09 0x49e43e801d037d))) (q (q (w 0x1b5c26287170a55 0xf5e15a86b10606 0x11be16080c91979 0x12fe33581bd0011) (w 0x9cc53c83d70cf1 0x1ec418888b90ba2 0x18cc4aa879308de 0xad417983211106)) (q (w 0xd7c3e784bf0fd6 0x1a4c0de838484e7 0xbcc13983590cce 0x5741af81270f9e) (w 0x32f200ec87d003a 0xb04093c3330182 0x194c441861b0bfe 0x201443e85df05d2)))) (q (q (q (w 0x1d7a0aecc27003a 0x1f3c3298883184a 0x201443e881d02ba 0x9f416e415d803a) (w 0x5ac05886930562 0xd241738c2106fe 0x74402815d02d7 0xe9437686b482bb)) (q (w 0x114c22884590042 0x2dc311822f0af6 0xa740ef85df037e 0xe94378873284e7) (w 0x114c22880210c0e 0x8bc5b58ad50af6 0x177c0df86230c36 0xd7e5c3829d03be))) (q (q (w 0x13163b183d784e6 0x122a333c34f0499 0x248c09b467d8d4e 0x1a4c0b386550616) (w 0x59e179837d06fe 0x2443d887110eb9 0x2f1c3ae409185e6 0x24440e8c27065e)) (q (w 0x13143e786531106 0x74402815d0fd6 0x28200ec87d0bbe 0x14c2048c1f5077a) (w 0x4a0aec51711d6 0x282212c557084a 0x83c3a144c583ea 0xbdc210849d018e)))))))) (q (q (q (q (q (q (q (w 0x3044594442183da 0x12f42d884b88cff 0x88c16180cd05f6 0xa744a587b106ca) (w 0x1ac658488048b63 0x10dc402821b12a1 0x12e4133813905ca 0x1fac0668793097a)) (q (w 0xa744a587b10b62 0x7542e783348b63 0x7d42fb82270c36 0x12f409c82e5086e) (w 0x20742c984b88dc3 0x2202378c01d0b62 0x2144229827b0062 0x207437886e1095a))) (q (q (w 0xc600e829d0b62 0x173421486510f55 0x6bc2c3842d0086 0xc43e781ed008e) (w 0x31c3a14031803a 0xf842c381e903e2 0xf861e484b90272 0x10a62d885931039)) (q (w 0x6bc2c3839507b1 0x114c21487cf03da 0xf8411f8851097a 0xc600e8031077a) (w 0x207417987af0c45 0x114c42180291096 0x173c0d78587079e 0x1d62014c1ed008e)))) (q (q (q (w 0x2ca43d883b1031e 0x1e4c109820f0fd6 0x8f41f1843c87c3 0x10840d7858707c2) (w 0x195c2f5423d83da 0x1cd41338881100a 0xba417987eb103a 0x21442108793047a)) (q (w 0x10b43b188350052 0x7b402381af0b0e 0x13e2014c01d0062 0x1a9c45a40318192) (w 0xc417387eb038e 0x1bcc21b83c310f2 0x214423180d30272 0x1ec422984510bee))) (q (q (w 0x31a415686230c36 0x1e4c355881d049e 0x178c14e8763106a 0x8f602f88808063) (w 0x26da133c05f0039 0x19fa1f0c5e3053a 0x194c44143e385ce 0x164c018861b0bf6)) (q (w 0x178c14e8b57100a 0xa43e782671102 0x67c5a24031803a 0xa74018881d0632) (w 0xa43e782671102 0xa463487b08053 0x2202014c2671102 0xc63d882670082))))) (q (q (q (q (w 0x1dca133c0410f61 0x22042f186610632 0x145c2358a348843 0x156427a87eb0f26) (w 0x104c1f18593036a 0x188c40e85fb0896 0x21e4499865f0c36 0x178c09d8835086e)) (q (w 0x1f3c14e81390c66 0xc402f88810842 0xa74541801d0052 0x22042f184210f9e) (w 0x2202210c01d00be 0xa7400e805f177a 0x10f60d4810c8853 0x115c12784b980b2))) (q (q (w 0x164c0e386230f26 0x178c41a83e30fd6 0xebc40e44bd853a 0x10a430184bd09f3) (w 0xc402f88810bc6 0x7fc3584429803a 0x7fe440850909fa 0x17c44085e309f1)) (q (w 0x10a442844bd803a 0x1aec32988830842 0x6d406689fd0f9e 0xc402f81ff097a) (w 0x1a92014c01d0052 0x1e4c0d482cd166e 0x164c5f885ff0c02 0x8b400f81c70c36)))) (q (q (q (w 0xf8c3f58b570402 0xa400e8763106a 0x99c14e85e306ca 0xa44fe87ce8053) (w 0x7600e823d003a 0x17743454029897a 0xc6291851b14de 0x12c07c866910dd)) (q (w 0x70c23487048097 0x1dec6498a6508ee 0xbcc61641ff909a 0x8f412b87bc847b) (w 0x325c3cf81b31052 0x99e5268974847b 0x8f6062823d1141 0xbcc11e891d1135))) (q (q (w 0x325c3cf81b31052 0x325c198879e847b 0x8f444182311052 0x248c06b87288463) (w 0x220c11882f30196 0x14c6734231847a 0x7f414a8226847b 0xe8c09684b68843)) (q (w 0x10a66088ca0825b 0xb840d486f50c11 0x187225bc0e701c6 0xa7464f44bd8c0e) (w 0xbb41098c4a89f3 0x1e603c87a289fb 0x14ac2fd856f0e39 0xce434186871172)))))) (q (q (q (q (q (w 0x290a284c2b50ba2 0xb442fd81610ade 0x126a0b0c6790cee 0x4dc1bd854f0aa6) (w 0x584190830b0caa 0x16d43de87a90f66 0x154e19f86768a9f 0x43404f85ed17a6)) (q (w 0x1ea407381450216 0xe743d641458e82 0x145c2fd84d10e0a 0x1ea453c86790cee) (w 0x4322d8ca5f0e82 0xb1c055c10b0156 0x11e42d88341067e 0x1ecc3a0862f056e))) (q (q (w 0x16d43de8a5f028a 0x6cc31c800f0f4e 0x14243d281450a9e 0x1ea42da87bd14be) (w 0x3c31c81b30f4e 0xc2c32a81368a9f 0x16c423c45dd86fa 0xc840b0862f056e)) (q (w 0x5143d287b30bba 0x1e9c3d48a5f0a12 0x153c00786390366 0x194c18987a4828b) (w 0x153c0a287bc8a9f 0x6ac349837c828b 0xbb42d78009097e 0x6ae1098cb68013)))) (q (q (q (w 0xa0c51e44bf8f42 0x12fe32387bd097e 0x294424c8bb90f59 0x2b842fd8977109e) (w 0x1d043d48a790426 0x146c33b85f715ce 0x18cc4ae87b30cf2 0x32c06b84008a9f)) (q (w 0x177628f86ae8b63 0x2f0a10ec51f043a 0xb2c10e85eb8d72 0xd043a0851f01ce) (w 0xf7a10ec32f067e 0x114c6028bd30832 0x1ea40f387410c13 0x8c2fd87048c3b))) (q (q (w 0x2fe41ef822f0832 0x79c30e84550bba 0x11ac1698b7d03f2 0x874245862f08da) (w 0x1ea428f86390682 0x150a0f3c95d0e82 0x2742a441f9814e 0x30cc3ec409b8136)) (q (w 0x1e1c5498780813b 0x87606880d70ec2 0x2df220cc9550f25 0x316c31844558b1e) (w 0x18ac22a84888c3b 0x1874169467f8a3e 0x18bc163848a8c3b 0x107c18f8268858f))))) (q (q (q (q (w 0x2edc0ac8bd3083a 0xcbc10381c9038a 0x120c1c6865b0672 0x16e436f891508d6) (w 0x326422280830dae 0x122c5be833f0682 0x257416382d3187a 0x147c0738639091e)) (q (w 0x72402c86088393 0x1114235891516fa 0xe3464c848b091e 0x147c241863901ce) (w 0x30f44ae833f0682 0xe340ac85ea8393 0x56628f8c990906 0x24c2a184e90d71))) (q (q (w 0x24e2fd8bd314a2 0x56448a89a316fa 0x147c64c8483071a 0x7e60fc854682b3) (w 0x1e02049c9a30125 0x9a647d878705e6 0x202a18fc1d50582 0x19342ef841f80be)) (q (w 0x5642ee84590c46 0xcfc1a08339065e 0x18e40e48c3d12ba 0x11d451180ea82b3) (w 0x24520e4c1f908ca 0x147c24481f9180a 0x1134264859e888b 0x197c2a1813f0b7e)))) (q (q (q (w 0x13ac4698953186e 0x354014413f8a3e 0x93c33e444d89c6 0x16457280e7083a) (w 0xa2c3ec879d0c46 0xe040b3837f05ea 0xcbc190844d104e 0x3264229815912ba)) (q (w 0x147c5e1817d0c72 0x79c0b387a0883b 0xcbc190841d0f4e 0x6644dd41e792ba) (w 0xbd426b84e70f0a 0x79c3fc880f06fe 0xd0419c832f0642 0x120c1c6815912ba))) (q (q (w 0x2f0c0be86391932 0x14ec5db85fb0a3e 0x79e5be866f02b2 0x10763d080d50f9d) (w 0x32c1118c690139 0x4fe09f8674813b 0x120c31c838d1932 0x257419f83410a3e)) (q (w 0x273c3ce444d83ce 0x27422687d901a2 0x7204ec1e702b2 0x19bc04e881d0a76) (w 0x2760ac895d065e 0x3264241838d027d 0x63c5cc413f8a3e 0xbcc3ce87d901ce))))))) (q (q (q (q (q (q (w 0x18e409f882705ea 0x257419f8341065e 0x2eda09fc1e702b2 0x4fc0f3809d09ca) (w 0x72422a8630813b 0xcfc23284e51762 0x18e428f895d058e 0x19fc2ca861c827f)) (q (w 0xb1c19f8341122a 0xcbc04981c98a3e 0x63c241838d013a 0x326419f81f90a8e) (w 0x25741a0851f0c72 0x79e06888808127 0x18e428f80930ce9 0x34445e879c8127))) (q (q (w 0x4fc04984eb1102 0x354440409382b2 0x13bc103413f8f76 0x171c2df8265038a) (w 0x1bcc37c84630db2 0xb4c23685950786 0xd420e2cc990916 0x17141e182658dea)) (q (w 0x714242863108aa 0x26c2ee84e709ae 0x27419f81c903f2 0x25741638483071a) (w 0x26e31c851f0cea 0x1e9a04ecccf0f25 0x26c31e41c5971e 0x4fc653809d01ce)))) (q (q (q (w 0x1e720e4c09302b2 0x26c1c6c7bb019a 0x1db404981591762 0x2832049c51f0392) (w 0x26e1cd89e71802 0x276c0acc3a30e7d 0x1cc40e18c110f6e 0x18e406780c7122e)) (q (w 0x17ec0e4c7410f52 0x297c31c867714f2 0x113617a80d10f62 0x2afc30d85ff0391) (w 0x1cc432e8c110f6e 0xa2c06780c71406 0x297c226832106f6 0xbd40dd80d10f62))) (q (q (w 0x1e9a226c093132a 0x1eec4ca844d0632 0x11560678730889b 0x11ae06387a11526) (w 0x7544c88ad50391 0x119416087b70b92 0x34439887b11822 0xe14145846b019e)) (q (w 0xbd40dd85af018e 0x1ec20e4c44d0126 0x1e9c08380d1061e 0x1244a341c98392) (w 0xc3e0e4877f01ce 0x32c06181450f61 0xb0415581030172 0xb0c3d082f31246))))) (q (q (q (q (w 0x182c67240c38efe 0x18ac245852509ea 0x2dec56a8c0910c6 0x250c32f80c303be) (w 0x24c24186390bce 0x1e9c18787bb0f52 0x30e0e4877f01ce 0x674081c29b0bd9)) (q (w 0x10ec672833f14d6 0x1d0404986391172 0x1dfc3b6852901ce 0x17b408741458392) (w 0x29ac02c828d0536 0xcfc5b58184833b 0x43c081822e830b 0x24c0a281850996))) (q (q (w 0x14a407387410f52 0x40e0e4877f0eda 0x132c112833f0599 0x40c0a2c10d17d6) (w 0x1ea431c876d0a52 0x30c3db89fd0f42 0x1e9c0e4877f01ce 0x1e84665806c8207)) (q (w 0x5160a2819c830b 0x1eb402c810f15e2 0x1e8408187b1030a 0x1e9c06187b713fa) (w 0x1d043d480930c72 0x30e0e4877f01ce 0x30c197831919b5 0x1402061c30f0f76)))) (q (q (q (w 0x117c0094103841e 0x128c3ba41858372 0x102c30784fa833b 0x7940f5899d06aa) (w 0xf940448367018e 0xf920e4c21305e2 0xb8c0e4823700ca 0x2d8a0e4c2f10426)) (q (w 0xaae1df82258c6a 0xb8e03584b5023d 0x2d02091c2490245 0x7ac5a0430f83ca) (w 0xaae0fa82aa865f 0x88c0d684490e55 0x31c0e48b41065e 0x24dc63e81c9861e))) (q (q (w 0xc3e65f82f101f2 0x47a197cb2b197d 0x289a032c0650372 0x25417181790066) (w 0x844109806510de 0x3e417884ab133a 0xe4a032c32f197e 0xbc407c8937018e)) (q (w 0x32fc4f580cf197e 0x12840ae823082f3 0xc3c65f800501f2 0x1cc2032c06509ca) (w 0x33c3a18065019a 0x5e425382f1126e 0x1960638cbf01f2 0x19401982131715)))))) (q (q (q (q (q (w 0x32fc07c8179095a 0x576316830280cb 0x321a0bcc6d90925 0x25243ed832106ba) (w 0xbac07a82df05d6 0x18c002858c81eb 0x3d4175810701a2 0x8460ea8a5281eb)) (q (w 0x21341e185810de5 0xef448d803f05e3 0x18dc5a689bf0a32 0x3e44fc888d008a) (w 0x7542b6847101b6 0xc0e3ed821110ba 0x47c06686690381 0x70402289f88383))) (q (q (w 0x3d417583650a72 0x169464940f58fb6 0x3d6175830301ea 0x70664981cd1715) (w 0x7fa01fc56d007d 0xfdc1fd84dd025a 0x246c3de803f05e2 0x27e41de8045019a)) (q (w 0x36c07c888d137e 0x11c407a80270382 0x84442e81d50ada 0x4640e040278fb6) (w 0xef461a4027804e 0x2fec0dc83ed023e 0x2f6c4df403f812a 0x9c4e84045877a)))) (q (q (q (w 0x27440f48c92804f 0x9e11a80271136 0x26aa07ac3c90141 0xbb41a9866b0d26) (w 0x4b62d982408233 0x1d403982b50245 0x125c0bb853680e7 0x40a03ac23f058a)) (q (w 0xf4430c410382da 0x157c2ff84230aea 0x16ac54882dc8247 0x128c2dd85148373) (w 0x10541ef41c1895e 0x129403a41ff8836 0x84c0b6811880eb 0xde43b880a08233))) (q (q (w 0x5a60b4837c8423 0x2d40c280af0ab9 0xe141aa83530cd6 0x6ec25a841706fe) (w 0x224467803e815f 0x14aa01fc465096a 0x61633a86770682 0xffa120c63911b1)) (q (w 0x2c7c24042c58a2e 0x181a178c66d0c92 0xc0e2ba8b650abe 0x173c2be80f10c31) (w 0x181c1fe873281e3 0x1542ca884e861f 0x24f453f83df07b2 0x1b54170405584ee))))) (q (q (q (q (w 0xd4e0c3851c865f 0x4b2031c1b300c5 0x442096c2f700d6 0x5921e8c3a50042) (w 0x596071815b0a46 0x293a1fbcc630459 0x80e45782030656 0xdc2075cbdd01d5)) (q (w 0x2cb20c4c189065a 0x12bc19e43718656 0x2e0416382d2867b 0x1a0c2608508858f) (w 0x105e0c789f287f7 0x5960c3834102c9 0x188a21dc6b305a5 0x193420f444988ae))) (q (q (w 0x113628b8558883f 0x2074237c2f308dd 0x122e14e883e890b 0x742d7848f88a6) (w 0x121402f87cf10fa 0x1faa242c0d5103a 0x19d2253c8790126 0x13262ea85e515d6)) (q (w 0x2a4223834114f1 0x1be426489650c36 0x33aa264c5ff0782 0x15ec30184510042) (w 0x1a3c30d8623045e 0xa740ef82730b82 0x177c3b1846f0f9e 0x11be34288830b5e)))) (q (q (q (w 0x4c40ea893b0f9d 0x21f42ef846f12ea 0x121400e881d00be 0x1f6a00ec0d5103a) (w 0xa8c4b7446f86be 0x303c1248124890b 0x128c4da44dd8622 0x11a4233870489df)) (q (w 0x13042a4446788ea 0x13ee28d867488eb 0x1e5223ac4750a95 0x8c2284c7930946) (w 0x25c2a745158c8e 0x1ef425f83210cd6 0x12fe11186470012 0xe6c1cf83990fc5))) (q (q (w 0x17ec24c87ad00aa 0x1a1c06f81f50bee 0x59402482cf0d06 0x18e43d4874114f2) (w 0x30c3d98339056a 0x154235877e80ab 0x15625f87a30446 0x286c2218877093d)) (q (w 0x155c1bf80130a0e 0x16bc17c81bb0956 0x28dc3e3869a8887 0xfec17084c30ab6) (w 0x113c22b8ca50ab2 0xa2c2ef86230896 0x2b842d78339070a 0x18e42e886830a2e))))))))) (q (q (q (q (q (q (q (q (w 0x26d21fdc04901be 0xbcc33683fb0aa2 0x13bc3d88c4f0b9e 0xb3c0fa84990f5a) (w 0x145c2fb84430efe 0xbf43418a790d0e 0xad431c87a90e82 0x30c3d983390cde)) (q (w 0x1542d784bf0f46 0xfee065880080ab 0x154221c6470f79 0x31543dd40558f6e) (w 0x4a202ac7b700aa 0x11ae2af839b0742 0x99224fc92307f5 0x11141e184e909b2))) (q (q (w 0x17ec30185ff0912 0xdfa132c6730ce2 0x111617a81bb0b5e 0x186a25fc6f505c1) (w 0x176c4db44c38606 0x23542b381a88a33 0x146e100864311b2 0x53e0a7821309e5)) (q (w 0x1662072c0e50269 0x2bb2279c56703f6 0x1b0c2b381fb0dee 0x295a077c0ef0ba6) (w 0x3fc15641fb89ce 0x2cdc05540ff89ae 0x2f8436d44d789e2 0xc6462c85e90bb2)))) (q (q (q (w 0xc5605383148a3b 0xe0a121c5210485 0x1b3a295c1bb0b6a 0x28ea05fc0bf0426) (w 0x294430c45398aca 0x100420485108a87 0x2144271885a8803 0x154618c874e8a9f)) (q (w 0xe4a2adc1b30f31 0x3600b800d002a 0x111a00ac4a50761 0x118a00bc52308c2) (w 0x213c379805703fe 0x2bac6744057878a 0x148c34f856514de 0x114c22c84510a3e))) (q (q (w 0x18620ffcac90bfe 0xb02138c62304e2 0x24cc3ce4245848a 0x193400187848a47) (w 0x15f625788a68abb 0x2692291c55d0a45 0x1e722aec1f10272 0x194c3c286471612)) (q (w 0x11222c6c6330f3e 0x4642d544498546 0x15dc2b1873e8233 0x148c3c3459592ea) (w 0x16f42d7879f0b33 0x9a60ef82688b57 0x28341d185df0b29 0x2b1439e878909a6))))) (q (q (q (q (w 0x1e64319809b10e6 0x15ea2cac5ab00be 0x173c3e3897502b2 0x1654326866d0f0a) (w 0x1e2456288730136 0x16ac02f87990e7a 0x1e1204dc4650c66 0x245c2b8864d06ea)) (q (w 0x17c3cc84650136 0x9a4160409b8c66 0x148c0ea805f0f32 0x9a62838a4882b3) (w 0x1e341bac23f0141 0x279c4ba81f50bee 0x1e142e782ff0d0e 0x564134864d0cda))) (q (q (w 0x17c3cc809b0f2a 0x6fc10e409b8b56 0x1e6404d87930196 0x26e3c1852300be) (w 0xc8433b85f70421 0x131c2d18219196e 0xb9c3cc863303e6 0x2401681598f02)) (q (w 0x1e1c02f809b1682 0x26e2d581730a46 0x148c108c6470f3d 0x88c065821c84d3) (w 0x2ee4249421d84d2 0x335a283c84f088e 0x15c6134878705ce 0x8743c0848f0135)))) (q (q (q (w 0x16563c685710f32 0x1e5433c824304c9 0x19bc30180750062 0x8441e7873d0f12) (w 0x122c30d862b08b2 0x163456281311536 0x9a400e877f0b2a 0xa7404d81df08e2)) (q (w 0x177c325821d0f02 0xc42b887988063 0x191c0ac879e8063 0x9a43c38b41005a) (w 0x56614e86c480eb 0x1e1a03ac05f00e9 0x29ba10ec2691686 0x150c31085e50546))) (q (q (w 0x2b2427d853914a2 0x1e245708ae70bfe 0x19343c2858d0e7a 0xed2108c2110136) (w 0x19ac5ef80970b02 0x2fc3cc81ab0642 0x191c3cf8ae115ce 0x19343c2821d0422)) (q (w 0xc43c9807505da 0x1e242c682690f0e 0x852018c09b0e7a 0x8fc17f867703ea) (w 0x1a2a03ac33916de 0x2b9c5ef89770546 0x1cf43c485df15c2 0x29242078be70136)))))) (q (q (q (q (q (w 0x1e14323879f0672 0x1e6401887830c9a 0x15c31140bf80be 0x141c22984610552) (w 0x22bc264405788a6 0x6ae2af863f0846 0x89a108c90b0f25 0x198c32f825f04ba)) (q (w 0x8542758cce842b 0x904100862b0422 0x7a108c0bf0f3a 0xf0407487050e6e) (w 0x136c27684630de6 0x1cf43c483cf142e 0x85631c862d05a6 0x8b4137829b0b3d))) (q (q (w 0x136c276847907a6 0x265c10082d302be 0x1e3210ec4770c72 0x1cf43c4821d042a) (w 0x57c2b285670c56 0x18b44cb820105a6 0x111c38742158c72 0x2a4137821d88b6)) (q (w 0x197c30c861b0826 0x2a639e83cf0bc6 0x67452c88dd0f3d 0x1e341df87950a12) (w 0x84410a87930152 0xb4c2ce815f077a 0x1e74120862d132e 0x2a61008639017e)))) (q (q (q (w 0x67664f801f172d 0x2b0416980e7053a 0x1dbc42082010c72 0x18e42ce85670c5a) (w 0x8465c382410402 0x2b4411e801f0a35 0x80e15382010406 0x85637c8a6d088d)) (q (w 0x12fa108c2110151 0x6741e080e3052a 0x167446a85670076 0x18e45608ad10482) (w 0x84212fc201047a 0x1d4c46a421180be 0x2124054820104be 0x137c32f42118422))) (q (q (w 0xf7c22786170b3e 0xa542f6851b0046 0x16464f81d90222 0x97c01b80e30aca) (w 0x23545688241047a 0x84410086390406 0x39c46a40238152 0x1d4c1e042038402)) (q (w 0x159c0ce826f042a 0x167445b803701c6 0x2b0446a8ad10482 0x80c01182010c72) (w 0x2dbc20f40238152 0x2a64c386471136 0x8c068890b10f9 0x2a444c82410c56))))) (q (q (q (q (w 0x3442c940a9930e 0x2d2c4a981c5033b 0x7fc64942038cb6 0x3044568829d0c42) (w 0x1d92108c64705ea 0x31c6088211019e 0xdc011863905ea 0x846054820111aa)) (q (w 0x80c108805f104d 0xfda101c0a90046 0xf0422c86f90d5a 0x2fda108cbab0c42) (w 0x80e1008203053a 0x84210ac97d0a91 0x167401181070532 0x84610182010c72))) (q (q (w 0x8b434d8bef05c1 0x3a424382a7003e 0x159c101832b0422 0x167445b803702be) (w 0x18e446a8ad10482 0xaa43e640378402 0xfdc658871281d3 0x1674074862107aa)) (q (w 0x41c1008639053a 0x8041a380370046 0x3a6060811e806f 0x258a08fc3210889) (w 0x39c3d9415f8646 0x34401442038efe 0x191c41342118b6a 0x209a108c2110483)))) (q (q (q (w 0x265a12fc9050b6a 0x2eea08fc2b5023e 0x216c29584b50516 0x47c44589c505ea) (w 0x36c10885170376 0x1a04298863905a6 0x80417f8b0904be 0xc8401b85f713ea)) (q (w 0x18c208fc2b5132e 0x207c2328bb10b1e 0x145c1088531023e 0xdc2fb825f0d02) (w 0x265c19082ff13ea 0x2c2431c8201056a 0x57c22288a0823f 0xc8410082ff023e))) (q (q (w 0x47e58482b5132e 0x5ca0afc24102bd 0x1e72108c8a10b5e 0x1a04298864717ca) (w 0x47c0af821104be 0x27d401b85f71612 0x18e410082d305fe 0x47e15a89970642)) (q (w 0x12dc2cf845308e9 0x8042fc823d1156 0x57e0c78b8d031e 0x26cc01b879f109a) (w 0x25ac10082d305fe 0xad44cb83370586 0x8463238639023e 0x8443ce884902bd))))))) (q (q (q (q (q (q (w 0x80416989b3006e 0x265c19b82c312d6 0x18e408f8b6d056a 0x7e00f84b682bf) (w 0x8f42a48bc30c2a 0x4241a342118402 0x166a12fc2010483 0x842132c38b071e)) (q (w 0xb4c4d9803704be 0x99415a82c312d6 0x97e08f86390402 0x18443098a710429) (w 0x7ec231871d055a 0x17e411e83b50882 0x9a640f86851116 0x144443e81d50b15))) (q (q (w 0x14f435d84770456 0x12da084c17d0212 0x4240888053009a 0x29cc1e784a50c56) (w 0xf9c1de80330b36 0x1944323849b0942 0xdc12f851704d2 0xbfc4d989f505fa)) (q (w 0x265c19b82c312d6 0xb4c073826501b6 0x47c31c8201056a 0x80413282108213) (w 0x42434085170482 0xb4c4d980370bee 0x265c19082c312d6 0x18e4100811f056a)))) (q (q (q (w 0x27c052822c8213 0x18442a5409f8d72 0x333c3c984e31456 0x29405f879c814b) (w 0x27d401b8109013e 0xcdc161896b1366 0x80408f82b5132e 0x7a04fc15f0c72)) (q (w 0x8f4132861508a6 0x90410a401f8402 0x8f4220871d003e 0xb0c4b589b3006e) (w 0xb4c0738997066e 0x27c3cf8639056a 0x7e08f820105fe 0x14b40fc409f819a))) (q (q (w 0x1b0c36084410e36 0x280c561847709fe 0xb4c4d980a589ca 0xcdc31c82c312d6) (w 0x265c00f8107023e 0xbfc04f87bd056a 0xbfc11a409f8402 0x27e00f809f0402)) (q (w 0x27a084cb6d03cd 0x47c00f81090c8e 0xb4c17f89b3014a 0x265c19b82c312d6) (w 0x18e4100811f056a 0x329c052c01f020e 0x9d43dd4109803e 0x2943238109019a))))) (q (q (q (q (w 0x7e08f801f013e 0x19ea04fc5ff006d 0x1ac0b6810300c2 0xf2030c0f3047e) (w 0xf611b823900d6 0x1b1c0b382af0cc9 0xef42bc40a585ee 0x8fc24b41099306)) (q (w 0x1a5208fc5310952 0xf0c379899b009a 0x33944df82b70572 0xb2c0a2415f81ce) (w 0x19820a2c6390682 0x2c8c116847b04b6 0x277c17041f980b2 0x318414d828d0d36))) (q (q (w 0x1d4c64f890903ba 0x846100805903b2 0x1db433981630689 0x18b415a859b0782) (w 0x9e437186f30366 0x6a414d80dc846b 0x9e411a82d301c6 0x80456081dd0d2a)) (q (w 0x39c1e040dd83ae 0x37452782cd0b36 0x7740eb86950de6 0x8d206ec2011582) (w 0x12dc63082d3170a 0x8ac2018b6b009a 0x2b0401b821101ba 0x298206ec6390402)))) (q (q (q (w 0xf1418a41d780a6 0x1644cd89cb0423 0x8d62dd83788457 0xfb208fc11f060d) (w 0x155411f876b0856 0x2fec22f8517019a 0xd2c332834d0cf2 0x89a11cc1bb0642)) (q (w 0x8e41bd828b098a 0x8e611f81bb05ea 0x90621684310901 0x207a12dc52507d1) (w 0x156c411425f847e 0x9a6068862684cb 0x11aa0c6c18d0ec1 0x6cc3c142758746))) (q (q (w 0x3ba146c7df0fd6 0x3543d640ef82aa 0x55642d854f09d6 0xa563c681b310a1) (w 0xa6e3ce81b31101 0x161a157c6bd0aa1 0xc644d342b788fa 0x45e1a481168597)) (q (w 0x24ea17ec4c70f6d 0xbf43d089e103aa 0x27c3d142fd8f6e 0xbf602f82fc862b) (w 0x2d5c3d2834f06fd 0xbf43dd81bb0bc6 0x1d0406e43238b6a 0xc8e191877f0f52)))))) (q (q (q (q (q (w 0x1e843338b090f49 0x16d417e87bb0646 0x15cc0b481f68647 0x16d419187a306aa) (w 0x1e8c06e877e83ef 0xbcc17382f50f42 0x7de3d4874103ee 0x7dc17e8a2b0f75)) (q (w 0xbf43dd85e30f7a 0x3044063845483ef 0xbf42f187ba8647 0x17fc38f8c1e866f) (w 0x1eec0fb83459286 0x2c06c434785fa 0x1edc4fe8b4103e2 0x1eda005c471068e))) (q (q (w 0x3743d089fd068e 0x2c3d187a90e82 0x2cc41bd400b8efe 0x6ec2ff8a790642) (w 0xbf43dd81f71456 0x1e82005c00b066e 0x2c17982e7062a 0x24cc3d3400b83ee)) (q (w 0x2520fbc00b01b3 0x2efc3dd403f807e 0x2e00587a703ee 0x1e8402a81af0871) (w 0x4741cb849283ef 0x2843d683bd002e 0x2c3d48741060e 0x88c3d987bd0c66)))) (q (q (q (w 0x15c26887ac823b 0x145c2fb811d0f6e 0x1a1c38081f501b6 0xb443418abd17be) (w 0x1ecc0fb8853059e 0xb0c19c82b50186 0x18cc00587a90e82 0x19ac14140578f7a)) (q (w 0x1d041da80970806 0x2d0c56185810f46 0x2b9c57087a30f52 0x17c3db411d8c66) (w 0x191c02b87bd023a 0x15408c814e823b 0x4743d082ed0392 0x191c00580570f46))) (q (q (w 0x2bc4628b9280af 0x4762d782e71682 0x1e8c06180750f65 0x77c52987ad023a) (w 0x191c3de863308e2 0x17c02a87a10f6e 0x2efc3d387a500ae 0x20c57940558c9a)) (q (w 0x1d6226867880af 0x1ac08180f30cf5 0xbd452640f382da 0x40c11c87a0823b) (w 0x30c0c287b30bee 0x33c39881170f46 0x1e9c319800b08e2 0x1c6425a8055032e))))) (q (q (q (q (w 0x1b3405c87a90b02 0x4742bd85770746 0x136c3db8c4f0f5a 0x28ac32f82f50646) (w 0x1d040cb87a714be 0x1eec58487a50bc6 0x2c24617411780aa 0x65e02a87bb023b)) (q (w 0x68403f86070c3d 0xff40ab86d10e66 0x2f1c1b98c590ade 0xa8441981d117aa) (w 0x1ef20d0c5e30632 0x45e3bf8117032e 0x65e02a81710f75 0xae406f84d702c1))) (q (q (w 0x297c26d870503a3 0x197c06180b70bf6 0x2ef412786530f7a 0x1e8c14e8639038e) (w 0x1d0417982e70f42 0x1e9c3d285e30f52 0x1eec58481170366 0xa020fbc19700aa)) (q (w 0x297c1a881b303a2 0x5b44f641d189b6 0x1eb412984a9047e 0x1e844fe87b7189e) (w 0x17ec301844b03a2 0x1ea43a08bbd0c46 0x65c0d987a70016 0x45c2f1865f0c66)))) (q (q (q (w 0x30c3d980550f76 0x30242dc81608473 0x1e844fe87b70b02 0x8e412c829d0546) (w 0x6cc3d387a90e82 0x297c3308633032e 0x45c2f1865f09b6 0x30e06180550f76)) (q (w 0x116c2fd857f0e0d 0x9ec372823d03f2 0x13f462587a103ea 0x297c26d80c30f46) (w 0x1ea43a086330cbe 0x7dc0cb85e30016 0x1e9408b81b30f4e 0x2e02a87bb1612))) (q (q (w 0x2c061c6530f79 0x1543dd8b090f4a 0x2c24f87b08017 0x24cc32687ba80ab) (w 0x2c9422187ba822f 0x1e9c08b87a51266 0xc0a02ac0550f42 0x1edc1fc85bf074a)) (q (w 0x1eb4389806d0c0e 0x1c1c38a8059009a 0xe1c37686d50e66 0xa9437f86fd0106) (w 0xc9c175877f033e 0xdb458387a30652 0x1ec43a089a710d6 0x2b82041c2a70016)))))))) (q (q (q (q (q (q (w 0xba43d041178c66 0xc344fd80830f46 0x1eec3d38055128e 0x1eea02ac7a71266) (w 0x20e3d3805f1266 0x36606c86470f75 0x3643de8b0500a9 0x1563d380830f6e)) (q (w 0x1ec2041c6330cf1 0x304406cc00b07f6 0x4e4045416185ce 0xc02045c1f50402) (w 0x2b040ea842f0bf2 0x1ea43a0808b044e 0x17dc14e800b0f62 0x22c0b087a28117))) (q (q (w 0x186c4db84510f5a 0x178c14e827b055a 0x27f406887a10efe 0x22e00587b100aa) (w 0x1ef43d1828901b1 0x15431986350c72 0x20c25189b082c3 0x2d043d181450406)) (q (w 0x3644d481e901b6 0x1e841b287a90e82 0x1ec4068877f13fa 0x7e43d680550016) (w 0x3443d687a10efe 0x1ec402a806d13fa 0x1ef40b0808b0016 0x17fc0614083823a)))) (q (q (q (w 0x27f43d0829d0c36 0x1542f18b570f4a 0x17c3dd40838106 0x29ec07840838106) (w 0xbcc24f408b872a 0x30e02a800b0f62 0x2a5a078c02d03e5 0x2843d680d1047e)) (q (w 0x1e8c2fb845305ce 0x131c0ac848b03ea 0x1e842e08273037e 0x1ec402a87410186) (w 0x47604187b70016 0x1542b981f50b81 0x4743de80830f6e 0x1541eb87a280ab))) (q (q (w 0x20c3db80c30f42 0x822005c7410016 0x2dac56a868f027a 0x1562ef81df0b82) (w 0x177c0ef89750c36 0x2fc422d4083853a 0xa2c31180c38452 0x312c1bd870903ea)) (q (w 0x20440da84630692 0x13b426d800b0736 0x72c2bd8b5709c6 0x77c2f38ad51886) (w 0x47645082e7109a 0x30442148c6f01b1 0xb9c08e889b0bc6 0xf5c04140d99142))))) (q (q (q (q (w 0x8c43ed877b08e2 0x181c1d1872e823b 0x177c5e2857b17e2 0x7f456a81df0366) (w 0xf3c1138991045e 0x6cc3cf80270fee 0xa640ef811d1106 0x47644d82310fb6)) (q (w 0x7209ec1b50015 0x6a426b401d818a 0x75c2108c430282 0xe8c51580cd0f3e) (w 0x1fdc4f8884d0ef6 0x18b40ef857b0d1e 0x7445085e71536 0x11ba00ec2310fb6))) (q (q (w 0x1fdc00e80c58462 0x20a00ec11d1136 0x8c43ed801d0586 0x95c611401d9136) (w 0x7644d801d0016 0x8c43ed80c50105 0x7600e80839136 0xe6c118890f0fb5)) (q (w 0x226c00e885d0106 0x354198800a803b 0x3160af888c8107 0x7417a80c71929) (w 0xb2c14782ae823b 0x57e29a8882828b 0x1dec01381450fed 0x1f6c21388a1109a)))) (q (q (q (w 0x1a243cf40278462 0x1f6c21388a1004e 0x47441440278462 0x31a4005411d804e) (w 0x109c450801d0852 0x8c30084b6828b 0x21744468377060e 0x273c45e8b8d0216)) (q (w 0x74426877b031e 0x1e7c11887db14da 0xb9c4f887f7023a 0x8e0138829028a) (w 0x8c00580d502bd 0x228400e8145057e 0x1dec06e4023884e 0x9e11887db109a))) (q (q (w 0x1dec1e7811f0189 0x1f6c011801d109a 0x3164f887f70462 0x1be4368822b0345) (w 0x38c0bd86a30d3a 0x1644d489cb12fe 0x70c01380c510ba 0x1dec06a8ca11106)) (q (w 0x1e7c0058023109a 0xd943fb82310fb6 0x9e49988288047 0x8e01184271142) (w 0x8c43ed80d907c5 0x8c0138427003a 0x33400584271142 0x104450401d8016)))))) (q (q (q (q (w 0x3ca00ec01d084e 0x5d40864023895a 0x31610b8084804f 0x16b2025c0670095) (w 0xe8436640678bee 0x280c272800a81b3 0x290402540f3819a 0x47606a800a8097)) (q (w 0x2c06a81710f9d 0x1faa08fc7d918d2 0x1a2a0a2c7df000a 0xa5440b415f816e) (w 0x1f0c0d987ce82c3 0x208c031887c832f 0x68e10988ee833f 0x7de43c80e70fd5))) (q (q (w 0x209a0fcc2f506fd 0x35c39c42038536 0xbb40f742178196 0x222c04987f483df) (w 0x8ae0f489388453 0x2ef2118c0d510f9 0x1a0c20f42398bf6 0x6d42d785590a2e)) (q (w 0x118a0dac01d0a16 0x116422886b51586 0x186c22585fb036a 0x21f43b788410c46) (w 0x9aa0dac01d033e 0xad403984dd03ba 0xa7433b85fb0672 0xce420780350b9e)))) (q (q (q (w 0x1924325841f182a 0x18e43b7884102e6 0x3540da40358b5e 0x19bc00585cf053a) (w 0x24cc44c4073816e 0x8c4066826481ab 0x193406a41b58016 0xd403940d59372)) (q (w 0x208c2d7866d02e6 0x2a4c395403581aa 0x182039c0cf018e 0x14c400e40618966) (w 0x220400184f681ab 0x104420a857a8007 0xd94346802882e7 0xe001865b0cde))) (q (q (w 0x81a066c0cd0015 0x191c5f64231865e 0x7211ec003003a 0x10b42f942658ca6) (w 0x32dc0b482de84e7 0x178c42d416985ce 0xa06310861b08a6 0x1942d484830791)) (w 0x6041d0821c8513 0x275446f85750c46 0x6062af85df0542 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,116556756058177),(2,8523522113),(3,20937592543552548705730212672303054852),(4,1139516820879122528),(5,1277980),(6,128657491853511),(7,8389353557),(8,128106527785063),(9,9445732883617782431840),(10,7933059328928870760550),(11,8295819993983468025814271247327238),(12,29017319088586640263872516),(14,2080894),(15,56628808704041),(17,7933005268139209949286),(18,382846103252606981),(19,178277269779894975451940126724),(20,17181605972),(21,125358554259597),(24,139100503080984),(25,13423403111),(26,626466576767138258137439985705),(27,60480052191273),(30,564556274995850791849297125479),(31,4077219944862545788633842321121365),(32,1024029),(33,130857454583910),(34,60150848751896925750091861),(35,1062975417483559014),(36,69822948237334),(37,64987179264699844814643318),(42,4649079462215316586537),(43,311994441502579271313374969862),(45,9740205143287027277828),(46,9740205152083120300036),(47,2072805),(48,7933059328927998353510),(49,1026937271796539457),(50,100616656592982),(51,1044928033222156390),(52,70125113998062017867710609),(54,1031441426145919072),(55,574464631308560197744541761668),(56,3006729),(57,1026926829255204964),(58,633891798708759685783421190206),(59,10404346509174138716187),(60,869295895366516764),(65,14294720537),(66,127556637737062),(69,8744788123561736405065),(70,1071984267951915110),(71,11879645343),(72,130848729391143),(73,69825498636343),(74,11678236816),(76,2190755281858463900940390925271046),(77,139098422247448),(78,83568521084952),(79,69825901027369),(80,130855172620390),(82,1153027620029669529),(84,8412210750201925132329),(85,237703832053142425012367704070),(87,77378668915749793855381600),(89,7248584739),(91,8523276335),(93,4686035991409321271351),(94,102266796163139),(95,16979787800),(97,55829766560912632137235276624386375716),(98,1044943976946491494),(102,1253404),(106,122609975935072),(108,250093812170479054772102021124),(110,31132976098837046600343558),(112,160630226750391141527820944769468277506052),(114,172883050415543925195788798998710096887814),(116,7969822190145161552008),(117,1182078346846480990967247469579196805022875654),(118,10256777031044749778962),(119,1315884179167233835520645058114084229238374404),(120,125355601207458),(121,84119149797461),(122,1071974372481482854),(127,572025880072429659),(128,117658348617879),(129,968384432145981542),(130,963870386419851410),(132,70122383470058209267867673),(137,12215132311),(139,8523309103),(140,7416460413526674317414),(141,819750800901554279),(142,1744924),(143,138549740183592),(144,122608030015634),(145,572016533216993353),(146,2150123604822501335320604474130436),(147,7822243738904465031252),(148,17115798332346844420839107683149725700),(149,58337423061432292751884391),(150,8449514106052442095769),(152,59380540940329),(154,2576158201926111010773088008798214),(155,128654740119714),(156,128108474212454),(158,106113677393948),(159,138546787287068),(160,2393487760056462351299445629517828),(162,954868686333665334),(163,3579051189255476060186),(164,30238650376217),(165,163421989087109479419942584324),(166,436900846605951005),(167,69218382699329952165331046),(169,8523653167),(170,1135017063770464328),(172,7382802473),(173,571991241227755547),(174,445890451997155354),(175,2576133444032019622836519527759878),(176,954873085051469896),(178,572010482681241625),(179,1153027620231143593),(180,140750441922743),(181,140750441898167),(182,128106594902118),(183,138549337751580),(184,8389402709),(185,55530773651492),(186,21762362033678585266511876),(188,1328620170230988866),(189,2751668229),(191,954846693685231645),(192,17115859206810940297156129074681348102),(194,866596415248466007042747449399),(196,436884901674221599),(197,22541934731281),(198,729666712316706881),(203,954868685393428505),(206,125907034644564),(207,1026937276158959716),(208,311998672595297419729609916440),(209,64684320575453436704866406),(211,1135000025904070780),(212,163424709612943488351884935172),(213,314467903545020865862642884614),(214,125905155538984),(215,128108473950310),(217,5704785945),(218,125357211287580),(219,7674714822310257369228),(220,7010591510957722165349),(221,106113677860960),(222,106113677795424),(223,55531780341801),(224,71939498959766275853434976),(226,1135012665723715612),(227,30239791325219),(228,106115154387097),(229,8389435421),(232,778601281644417363327619387989393228728523891508619976710),(235,22542404493329),(236,3800358072196287201305),(243,138548733771860),(247,968380035039043728),(251,7896161326729886113815),(252,1153027620230922393),(253,8389402701),(255,314472437090631394267704401926),(257,1135023667216056444),(258,10846928735012546469922),(259,10847144907794660253730),(260,10847144912193109418018),(263,92919941062758),(264,12027736550504518656017),(265,100616656707686),(266,105785658232683075817701406),(267,117662039687254),(268,100616522457190),(269,100617059360870),(270,237708971094869592689223008262),(271,140203773485158),(272,140203772993638),(274,463918595072901142),(276,9298122883533953269857),(277,1044961021927170211),(280,252553672137058329290873110534),(281,2028481146727829771642927361236998),(282,71939498883188589514219622),(284,69827377848368),(285,237708971094752496350132379657),(286,14227767361),(287,118210990497894),(288,130306625151181),(289,4353868498393568370719),(290,117110874767424),(292,34088887476259),(294,1153027620230996064),(295,26391030734853),(297,68726255427652),(299,68726255427613),(301,8559861263435108638802),(303,7416487439517048553536),(304,12818833511),(306,1532030),(307,101162318356581),(308,14295515160),(312,7248412719),(313,138554371817669),(314,255046176606053935253157068806),(317,8389263401),(320,1135017064642912304),(321,106115624263719),(324,8449509606301105332326),(326,954868686333870134),(329,138549337989244),(330,954873082366459969),(331,35738154885167),(333,1135023664531472449),(341,752157768458772502),(342,68726725288027),(345,70124781916130796891324580),(347,1044961022195703972),(349,8389361724),(350,531478637804216339),(354,1004359347591594057),(355,35666780058360824750874646),(356,4353895510643671719959),(358,34088551759894),(362,563005484463104005),(363,207996898847158481117142654980),(364,163424709612975018497682907140),(368,1783450743219552262),(369,60755311598650549368701024),(370,1031442525658071142),(376,9445872501804106449109),(383,69822948237350),(384,1031441426146426982),(386,172880391391568124506847047286924408569860),(388,19607451722954899014019324377672318980),(391,311994441502579295505718198318),(399,35187056746520),(402,1463728159052103746),(408,4362313753),(409,100616656568422),(410,1062975419631042662),(413,262470492258837264976979705860),(414,1031444725486919776),(417,158475367750253137817556353030),(418,69827377815653),(424,1783483732595408962),(425,436899747496976409),(429,842273747377504358),(431,567509084023480361),(432,65289927264458112899137638),(435,104465886945382),(436,15905701936),(437,292766965087789088),(440,4353931536691911606319),(442,1071974922304405606),(443,163424709428498565612926271492),(444,1071984266945257574),(454,138546786828312),(456,999917329072070758),(457,109412279795844),(467,486444291267928105),(468,572022030372405279),(469,869299193968402468),(471,8389492801),(472,7969961824275544604774),(474,1765436344710070278),(475,116561924391109),(476,8412706208291128705224),(477,572016533485404219),(480,179226167279687),(481,179227241021511),(482,179227241136199),(483,869299193969500262),(484,14362935495),(485,7969961824275611672678),(486,53330005188633),(488,97926090784102505085403161),(491,454909745544110086),(496,68725986893865),(498,869295343665283174),(501,40134926172185),(502,65289410742128094764662880),(503,574467049787519289210976862233),(505,486445391383642117),(506,382836206641291283),(510,1824016129241743426),(511,463922444504809545),(512,76170481051454408871673953),(514,1024092),(515,1031445275377049801),(516,120407396073604),(517,129203489095812),(518,69218936178212807294337126),(523,436899746289000473),(524,116559574630424),(526,92364614205468),(527,16979361850),(529,69825901404230),(530,9445732883617581105248),(535,262470491963644306756775067654),(539,1071984269093052518),(541,19607451713049867542484281890147794948),(542,163424709612943488351415107588),(543,314468810017979611402234626054),(544,1805968741356404742),(546,1139516821348753504),(547,1841997538375368710),(548,7248355345),(557,12396644407632368042000),(558,114912724066400),(559,114912455172192),(560,436889300727308305),(561,1769972933713297474),(563,2150163224646783453100124716187652),(569,309517654618940828347625881606),(578,7248551953),(581,6778650665),(583,55531847360553),(584,67405547480326508163293320),(585,1837526928123854914),(586,2069055869455262977641776607903760),(588,8781618563517892575334),(590,60755311598653848641806438),(593,119311441764448),(595,7896161326732772384852),(596,119311441666144),(597,119311441272928),(599,119311307448416),(600,119311307055200),(602,119310501748832),(604,1480779325776184915966646556950532),(605,360328107062009881),(606,906210193905190379607388717102),(609,110621361560689433949634606),(611,6913040425),(613,163424709797464981081071755273),(616,999917328266346598),(618,968384433085554790),(619,20771134775743800416697219755995742214),(624,55531847458893),(631,64987621689283748714471479),(633,572022030774640675),(634,262472305979671137239836409884),(636,40134926188569),(638,869297544702009446),(640,1044953324540182630),(641,121510330736736),(642,139103053717600),(645,139103053258848),(646,7933005282983690838118),(647,139102516748384),(649,9298154428527721807969),(650,16979927166),(652,563005485268672560),(654,37782510914149717935316998),(657,83571407069208),(659,1044943977483362406),(662,12913288357382577635358),(663,68726255288356),(665,122609976205408),(667,1144036915529629793),(668,7181492283),(669,141304291885153),(678,8523726942),(681,572022031244517423),(682,8191345279406278180960),(683,9445732885817342558304),(684,9445732885816805687392),(686,125907571351654),(692,973056536625236998775969464324),(693,14905446649199623692322),(695,1806001730732261442),(700,574464024742419781414476505113),(702,1031445275242733664),(703,1751958535203815490),(704,14499595754981800034340),(712,17594266624019),(713,1031440875853652052),(715,64878367531078),(716,105563317854232),(720,14362271847),(721,7896035226495378194534),(722,828762947690086502),(723,8560181062994285076582),(726,1071984266005733478),(727,141304224292960),(728,14295867554),(730,141304358510688),(731,68726255525973),(736,6778331174),(737,486444291267928132),(740,5704925261),(744,531457195313979417),(747,2028451431934207563698445481984004),(752,8389304349),(758,237703832053155936910962720774),(759,8781695123062290407526),(762,35738289143849),(766,22065331425905233539309572),(770,68726255427657),(773,486444290798067753),(774,563009333559263261),(775,139654017663150),(818,106115691405456),(821,106115691372688),(833,69825297080375),(837,2576133444032019622832671102844934),(839,59380406231075),(840,14351864145614343290884),(841,106114751733918),(842,14499438098204019703812),(843,6510092317),(844,120960776315042),(845,14647012050793696116740),(848,2089330845373127306826069313716228),(849,15089733908562725355524),(850,311980235037580650697946431494),(857,163424709428498568361369796612),(858,118479416232107784859156486),(859,7382859817),(861,8117522257818525302825),(869,7382802512),(870,30529029805961730265759748),(874,3252519),(882,2576158206762478317970666287341574),(883,802215371406646180177395392537),(884,89070240825351),(887,3252549),(890,3252551),(893,147019596748406151595960239036282521747460),(896,69826908086334),(897,572004985391734809),(898,262470491963644302907209203716),(902,10884011393588184809488),(905,12396707466273219805200),(906,88859811120687052333850632),(911,7382474789),(912,53332488200209),(914,900808995714924616),(915,756693807639068712),(917,1026909785281298532),(924,963859390498111574),(925,864780198695960640),(931,968391031363125350),(933,30829600855720030204313616),(938,819744202422255670),(939,3136315823438357200925),(944,729666712316706840),(946,1134996176338190460),(948,106114550341728),(950,423386199433338905),(1022,837758600931737658),(1051,105564458917952),(1061,7248412737),(1063,3763523139640452431888),(1071,1135035763589218428),(1072,490932495651774489),(1073,55531578957860),(1083,77378373727303969975492752),(1108,436899197472735261),(1109,53331481591837),(1111,56631425949743),(1113,4353823461296977666073),(1116,391847256133091353),(1118,436896996301971481),(1122,125355601207443),(1124,12282306724),(1131,68725181480989),(1133,2576175538224595779991507235373062),(1135,486445391383535689),(1146,267426181904570926632681062406),(1148,1031434826929193113),(1151,454903697760395289),(1157,68725986992210),(1160,53332018757661),(1162,3763460089245669244944),(1163,5839167556),(1167,15369314457),(1168,138550947848221),(1169,12349415587),(1171,1134990673343651864),(1177,1024065),(1179,828762948092846230),(1185,8389435452),(1189,53330676416541),(1190,869297544769233046),(1194,116559575195732),(1197,68726255484988),(1198,69825498636350),(1199,12550389884),(1200,68725986992196),(1204,138551351525437),(1205,100063477383175),(1206,30239724216328),(1208,59380137992209),(1210,59380540940324),(1215,30238247641096),(1218,1044961021926908037),(1223,12953354393),(1224,463901001410486308),(1225,64874877435911),(1229,47832447000584),(1230,968375087236694169),(1231,436889300727308313),(1235,35738154770464),(1236,40134926082070),(1238,56628808589347),(1241,531457195314110505),(1245,2576128490155725788155753800007686),(1246,6174711875),(1247,531472590490353686),(1248,855785096552456355),(1253,40134926139417),(1255,436889298781052953),(1258,4362567712),(1260,55531511914569),(1261,55531176370249),(1264,6913040420),(1267,486444290798067748),(1273,53332488560672),(1275,138552760615036),(1277,4362559543),(1278,15369511081),(1279,140754468610253),(1281,6174728277),(1283,995415928669397190),(1284,131400163311678),(1288,9298154428528259072029),(1289,59376379633681),(1292,2072702),(1294,1044961021860053156),(1300,495452589698654230),(1301,68726725288021),(1302,831924723608161131886698168329),(1304,4161200135),(1310,69825901404198),(1318,1507365),(1319,54429986775078),(1321,55531042054180),(1326,6174711827),(1327,8389304397),(1334,53329065615377),(1335,2576128492272046993798200480104454),(1340,8523669566),(1346,5369307143),(1350,53332018872349),(1353,12953395363),(1355,963871487609323672),(1356,6789226004247954530312),(1357,59380406698025),(1358,35738288988189),(1362,204807),(1363,53332153114653),(1366,954869234881167414),(1371,267424065509542275246322860048),(1375,69826169839664),(1376,531454995149824019),(1377,6510305365),(1378,7181475876),(1380,8523669598),(1381,869295894964731967),(1383,1053962173263708200),(1384,64878568857667),(1385,696387),(1386,7181475881),(1388,19042611016973841802141704),(1392,69826907693103),(1394,26391030816776),(1395,572022030372134943),(1396,869299193969320086),(1400,69826907480095),(1407,572010482949677085),(1408,100066431017014),(1412,1024059),(1413,12913153249393488076830),(1415,328801260268757017),(1417,50033483800605),(1420,436879402505281544),(1421,2147688455),(1424,125908377215145),(1427,18444864046566870888793636277804122116),(1429,118210252169369),(1431,855785096552423587),(1434,743134073912107033),(1438,1139536064681705572),(1440,12953510052),(1445,68725986992188),(1446,51682885672982),(1449,5963280979563874981633266538528776),(1450,55531041792005),(1451,8389492795),(1454,531478637804183571),(1459,18144022437896),(1461,61026049794084),(1467,900808995714433052),(1478,22542136057861),(1480,255041340828938943801141018628),(1487,53328260309014),(1490,9445602261633785397393),(1491,1135008272509534236),(1494,4353927053985891147849),(1497,968378385771602067),(1502,8389509168),(1504,972895730301059224),(1505,53332622778400),(1506,7382802497),(1507,68723839320112),(1508,463918595744276488),(1509,9297978736455878959163),(1510,463918595274252305),(1511,572016533216960585),(1512,1044936279962468485),(1513,314470320990737138909272211462),(1515,21103644603738431148913084906686513158),(1519,572022030372397118),(1521,3800421139085892444185),(1528,7247896585),(1529,35666890761363059643064389),(1534,3221561351),(1539,572010485097168925),(1540,59380406312996),(1541,59380406591556),(1544,15369437347),(1550,436871705521209361),(1554,8389435457),(1556,828762398336139292),(1557,125355198021660),(1566,69825901371479),(1569,8389435484),(1572,7382802479),(1573,869297544769233062),(1575,59380406591561),(1577,55531042054185),(1578,8389435451),(1579,55531041751045),(1580,563009333559468092),(1586,328789163828871173),(1587,8389361693),(1588,8389402653),(1589,6107602973),(1591,68726725189661),(1593,35666521794946491247411209),(1596,436900847075696665),(1597,15052975561944064507934),(1598,105563989155904),(1604,11342651420),(1605,68725181521949),(1607,572010484829167638),(1612,64877494984711),(1613,53330676359197),(1615,328789163828887577),(1620,92369245077544),(1625,68725986992193),(1626,7248584771),(1627,106115624263846),(1628,463924643527991334),(1629,864784048261840960),(1630,954856040809250900),(1632,237708971094869580593655521284),(1636,1026926279431553061),(1639,117108189134872),(1646,116559104868380),(1650,292180146544197145004463169561),(1652,531481385576554537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2147c0e7058d 0x8f440e40f580da 0xabe002823c854b 0x8f209bc1cf026d) (w 0x164c152406380c6 0x4b60f6812c839f 0x56a08cc2ed0231 0x17541dd415b8682)) (q (w 0xafe31482c88573 0x2ba163c02105ad 0x18ec27940af85de 0x12e175804a8593) (w 0x2eb2165c3890675 0x18fc57842d78c82 0x4ae0e4812a85db 0x15a20a7c289029d))) (q (q (w 0x17c17842899462 0xa3e322828e85e3 0x61217ec55f07e5 0x18fc27741858c7e) (w 0x7fe31d81fe8607 0x2aa183c64519c9 0x26f423340ab954a 0x4a63158128861b)) (q (w 0x72070cc9901c1 0x194400e43158c9e 0xc9e342801c8647 0x72194c3550039) (w 0x88400e432f869e 0xcde1ab801c8443 0x7219dc3590039 0x16d400e421f843e)))) (q (q (q (w 0x76340801c868f 0x14da1a5c66f0c1d 0x19bc32c434d8cde 0xd563378362869f) (w 0x2a1abc66f0a75 0x32400541338266 0x6c60d8800a8193 0x2a069c0d30015)) (q (w 0x142c00541a5834a 0x2e0a8800a86b3 0x144a03dc13b00f5 0x22cc40f413b8276) (w 0x1cea0a8c3bd047e 0xcca1b1c0d30192 0xb40f9873b0182 0x1645b389ca86db))) (q (q (w 0xd360bb834c870f 0x1342120c2410771 0x1a2a1c7c51701b6 0x177c14e8ae11586) (w 0x1a6a1cdc63315ce 0x2adc3858af10b22 0x122c347817308b6 0x177c529829d0b82)) (q (w 0x77c31981d716aa 0xee64098751074b 0xeee25180d50935 0x250c1e9c31d0239) (w 0xf8e302882287ab 0xd363a3834d0721 0xb04462802d02fd 0xcec19b809487cf))))) (q (q (q (q (w 0xcee32f8826866f 0xfa63ec80370fe9 0xcee2cc81b30675 0x222a1f9c00d0141) (w 0x6cc11e43f79406 0xeda1fdc52307f3 0x3443ce43b788fe 0x105606880628807)) (q (w 0x18a210c471037d 0x105620a85230106 0x18625280610761 0x27da120c4a30481) (w 0x22f411944279246 0x33c60887648853 0x10e606382f70857 0x1f62215c0c70855))) (q (q (w 0x46a221c8990872 0x4b447c827d1822 0x226208dc1c905f2 0x1f641778c530856) (w 0x1540ac412d8392 0x161418a85f285f3 0x11365e5880e8857 0x1da227c3170199)) (q (w 0x11040a384770d92 0xdcc196832b053e 0x654272836f06d6 0x1ddc06880cd1102) (w 0x1fd4079806480ef 0x1de068888100ee 0xc8411b828b0ead 0x83423289c1022a)))) (q (q (q (w 0x216a08ac065126e 0x177c1078c4f093a 0xa5c21c88990302 0x1fd415083730322) (w 0x1d943bb8077022a 0x69c2278881019e 0x33406882f7018e 0x18e403287f480ef)) (q (w 0x177c62740658c6e 0x10cc2488554822b 0x117c0db807b0056 0x1a4c01e820b012a) (w 0xb8c08180f70236 0x12ac0dd82f700d6 0x247c08a88988057 0x1d94066802b10b6))) (q (q (w 0x69c0688881019e 0xf603b8827018e 0x1c1459385d50c31 0x114c1cb839d0306) (w 0x110a03dc4e513e6 0x1ec42d810304ea 0x2b0c23b8a5d0e42 0x13944888a031116)) (q (w 0x88c0e188490eee 0x17fc365844280f7 0xfc4225834702da 0x5dc1de85550aae) (w 0xb8c06d8105137e 0x19411184b500d6 0x19644581bb0392 0x216c4ed89fd1131)))))) (q (q (q (q (q (w 0x11e4269839500ca 0xf444584651406 0x34444080cd00f6 0x31c17b80cf0eca) (w 0x118a01ec077104e 0x1a2c1da85e50baa 0x139457f81170e42 0x1ee1b281b480ef)) (q (w 0x3de0f581e50e55 0x1ec06883310f31 0x4140cf8a18820b 0x322c44c411b86ca) (w 0x1ec082823d0236 0x1564090800a80f7 0x202a005c13d0192 0x208c2f1816b16ae))) (q (q (w 0x6f45d2410580f6 0x486584880a8237 0xe1426980b500e9 0x48433281bd080a) (w 0xc8431c807b1046 0x48203ac1050fe2 0x1ec4118075065e 0xdfc020813c80eb)) (q (w 0x1d603d882300ea 0x202a082c32902d1 0x1a2a0a3cb0904ca 0x2542f1826d01fe) (w 0x1fc463481a502ca 0x1d4420876f02d6 0x2c414581470c66 0x1ec411837d06fe)))) (q (q (q (w 0x7ec5e940b18242 0x25c0b28bdf0cee 0x202c1a486650fe2 0x18cc05883211612) (w 0x21043b78075028e 0x10fa03ac07b1046 0xb640738b4d014e 0x8e413d824f03a2)) (q (w 0x21043b780b7053a 0x29e31c85e30cbe 0x70c05389230fa9 0x47443e83471856) (w 0x1d403d88230082 0x8cc065887c8163 0x30ac01688bd0e56 0xb0405888410ede))) (q (q (w 0x17641278704828f 0x197c331841b04ba 0x138c4b0800f14ba 0x1f54634811d10fa) (w 0x51c0e182c103ca 0x2c6420876f0162 0xb7c06d8b9f1855 0x1fc403d88230652)) (q (w 0x2e4448541478162 0x43408e804d10fa 0x1f544d4810b031e 0x51c0e189c10432) (w 0x7d416f80db0ede 0x1ec4118329196e 0x196c1ab80b10fe2 0xd24090414780ea))))) (q (q (q (q (w 0x2ef2090c07b1046 0x86461541698bfe 0xdec1458169196e 0xd1c05887f10242) (w 0x208c0a3813d00ea 0x61203ac04100f6 0x2c622388db0e46 0x4860558af10215)) (q (w 0x51e02984cb0875 0x1fc414e81c7014d 0x1d417987d505ce 0x1982053c07b1046) (w 0x21f40bbc5e307a6 0x5940af40a7814e 0x9920afc2ad04ca 0x178c5ab880b014e))) (q (q (w 0xa745ab880b02be 0x1fc4420876f0bc6 0x1d417987d505ce 0x221a03ac07b1046) (w 0x3343cc40a78722 0x178443e415f80ea 0x57c03a879901a2 0x57e63480cc80eb)) (q (w 0x16941908a790651 0x36c1bb87f105b6 0x75c0fa80f10216 0x1e640c78b8d044e) (w 0x3dc3ea829d01a2 0x210406582c103aa 0x21f407bc07b1046 0x2a43a3418189ca)))) (q (q (q (w 0x36c06f8887164e 0x42c45e83cd10ae 0x21043b789cb14da 0xa740e3818f171a) (w 0xbcc3cc87f10faa 0x21f40c082f505ce 0x208c27284e909b2 0x148405340a980f6)) (q (w 0x175435b8b270bf2 0x145c420876f0e0a 0xf046748390814f 0xd4c45482e1110e) (w 0x1a6c34a86f3014e 0x22ac39088410ede 0x63c2a3851710ae 0x29c06f810a814f))) (q (q (w 0x18e414e8b8d038e 0x1fc43ea818f082e 0xbd417382f30f32 0x3dc054807b1046) (w 0x286403b841e814f 0x1cc3ea829d1586 0x1d444c88410ede 0x29c43e807b1046)) (q (w 0x2ecc130851480e7 0xb41f3817f09aa 0x8cc3f882e71682 0x27cc5018857110e) (w 0x21f40398799031e 0x21043b780a9014e 0x1ec41180751132 0x1de0ff862080e7))))))) (q (q (q (q (q (q (w 0x2864420876f0bfe 0x29e14e80751132 0x2a603a841f1131 0x1ec4118a931855) (w 0x5fe25c85d681ef 0x1f5431c89b30151 0x5fa054c07301ee 0xf3453680a902f6)) (q (w 0x30ac3cc887d0386 0x21043b780cd023a 0x2a603980f70faa 0x45c3198ae70e95) (w 0x312c597880b0652 0xa745368227014e 0x7540e687990386 0xb9c5a080cd1856))) (q (q (w 0x3dc3ea80a90fe2 0x1ce03d882300e6 0x61ac813d0001 0xfac42b850f07ce) (w 0x7540b58223020e 0x1cc2d782e71682 0x1ec41180751132 0x16ec53c8526814f)) (q (w 0x111405783c90642 0x7340538799133a 0x2d04082802d03e6 0x1ec41185af05ce) (w 0x88c03a889900e6 0x19341aa8a18814f 0x11141c2808f04fe 0x1cc2d782f50376)))) (q (q (q (w 0x1d444c807b1046 0x2262054c0a70446 0x5fa0c0c0751432 0x5240c5817b038e) (w 0x14141ac887d016e 0x29c3f888410ede 0x60414e80a90f32 0x2a603a889900e6)) (q (w 0xc444ff84350015 0x19b4324841f0be2 0x16bc05480350c9a 0x226403d882300e6) (w 0x2e05387f100ea 0x1c045898179040d 0x29e417f8249022e 0x210420785b110fa))) (q (q (w 0x1fc431c83211526 0xc4408d83370012 0xbcc126864d1016 0x1d444c80730b5e) (w 0x1f5407b807b1046 0x22643258b3d0016 0x173421b400b80ea 0x25d434780e0806b)) (q (w 0x34c0c640738c6e 0x1ee04d879c80eb 0x2dac0a0837709ad 0x2d5431c81d7044e) (w 0x25d46218c0900aa 0x26e0ef8bbd0bce 0x204c3a8829d037e 0x29e06687870016))))) (q (q (q (q (w 0x29c054ca19104d 0x1ec0d981be814f 0x29c066800b184a 0x1e0408e8196814f) (w 0x2a053c0cd014e 0xa9405384f11886 0x12f2070c00b0842 0x1cb402d807f0146)) (q (w 0x31ac2c0405b8d52 0x2b542bd802100b6 0x77c4f38131045e 0x384054407f8bbe) (w 0xc6c278895a8153 0xa9405480a701c3 0x286444540f78016 0x269c13581431406))) (q (q (w 0x2c0ef83170bbe 0x9942264117854e 0x28642fa83211656 0x29c07b8117062e) (w 0x1ea07bc2a50152 0xa9407b81b304ae 0x29e05480a70016 0x29e05384210015)) (q (w 0x2a605389330f85 0x29c0548a190fb1 0x9945ab87f8814f 0x3de13287f88153) (w 0x2c41385e70151 0xba412240a99432 0x2c07080cc822f 0xa94053803d0152)))) (q (q (q (w 0x6cc612807a814f 0x2a4053800b054a 0x38606880a79432 0x3843ce89330151) (w 0xcc408e80a681c3 0x29e50c80a901c2 0x155a070c32f03f1 0x44e06a83bb0226)) (q (w 0xcbc0668b570f09 0x4c6053800b0bce 0x8bc56a82d500b5 0x179c62184db0b02) (w 0xe04145899103be 0x179c1a387930c16 0x4743c4813d03be 0x2c0538131019a))) (q (q (w 0xd1c12b802880b7 0x16c00580a70842 0x4c60e580cc80b7 0x16e005805b0f02) (w 0x334424807f1101 0x1f64005829d00f6 0x16c03d80d100b6 0x1fe098800a80b7)) (q (w 0x1e0c098c3470209 0x50e02d80a700fe 0x5e60688b4d1101 0x12d4440812d10b5) (w 0x145c0bc41818962 0x25405a81810026 0x2ba413e888b01b6 0xe0c0478cb71656)))))) (q (q (q (q (q (w 0xd1c19482ef0376 0x16c0a1807b0fea 0xd7c3ee4013814e 0x1fec3a6809b020a) (w 0xd9414e8b5704ca 0x4c05385e7068e 0x9943e0405b8016 0x16c00585e716ae)) (q (w 0x36c1dd888080b7 0x50416881e118ae 0x25c15a88b91116 0xc841978337101e) (w 0x1ca04dc6391092 0x5ec47f85770c56 0x222c0ef829d0bbe 0x2c424851701aa))) (q (q (w 0x1ce009805b0fb2 0x12a426983f71101 0x11742128559095e 0x23fc191885b10be) (w 0xc54110829d0ed2 0x26c00e85f707d2 0x26e3ec83470fea 0xeaa05ac283044d)) (q (w 0x26c19487d903be 0x4c02d80730016 0x140c0894013814e 0xbcc009405b8946) (w 0x4c1a3811b014e 0xd1c12680a7066e 0x4e50c80a70026 0xf42039c5f702b1)))) (q (q (q (w 0x15dc2738561064a 0x26e156865f0af6 0x17dc075825f0141 0x5640fa81fd08b2) (w 0x204c3a885c10916 0x5cc315881715aa 0x122c2638a531536 0x1d2053c3d70bbe)) (q (w 0x2b1402b40758192 0x18e44c9818906e2 0x2f1414c8c0900aa 0x177c4b881df12ea) (w 0x186c053805480af 0x15c26385df0ea2 0x4c00581df053a 0xa844a580cc80af))) (q (q (w 0x15c00987810f86 0x65c34b811c814f 0x4c02b80a70f86 0xa92053cc8900af) (w 0x209c08e800b0b6e 0x316415240eb8026 0x66c66741138632 0x177c089831913aa)) (q (w 0x44c08e829a8227 0x2c00980a701d6 0x130c038805c81d7 0x44e56188f480e3) (w 0x44c0b685ad00e9 0x114c14a8bc50bee 0x1cf43c181891096 0xa940d980310f12))))) (q (q (q (q (w 0x4c08e82a10bbe 0x29c00580eb00ae 0x9e1e6802681d7 0x23243ef88af0d42) (w 0x7540ed81e3090a 0x88c2af857711be 0x44e2ef87871026 0x17dc1698c490351)) (q (w 0x544042804303ea 0x315c40b856302da 0x204c6048a530aee 0x10f2021c6390bbe) (w 0x17bc1b1408582ea 0x5060b68c490bee 0x504013c1a9004d 0x204c111881702a2))) (q (q (w 0x5062ef84850c72 0x10c0ed81e3022a 0xdb2021c5df090a 0x1f7c17488c91246) (w 0x4c00581130086 0x3ac053878700ae 0x10c08e82a48087 0x10c34b80128087)) (q (w 0x14b405185448087 0x15e354871900ba 0x1762f3831d0c19 0x31e4085838f103d) (w 0x28e272818f154e 0x15a021c0430151 0xa241da40578d2a 0x34c20540a78d4a)))) (q (q (q (w 0xbcc5d340a98192 0x28ac04e40eb8fb2 0x44e1328804813b 0x3ac62a8a2b023a) (w 0x2c0218a190bbe 0xbcc13340eb8026 0x3ac02e85df0fb2 0x2c50c80430026)) (q (w 0x1a075c00b098e 0x7243f540078ac6 0x9e452741438f9e 0x158c0138c4904ee) (w 0x12144f3857718ae 0x150404d41758bbe 0x1c7c4a141798cbe 0x6062f3861902f2))) (q (q (w 0x118c0c382710769 0x2b1404d817903f6 0x16dc2f38485055a 0x2c6416380708137) (w 0x188c22881a9014e 0x9dc5608b2680e3 0x188c22880710102 0x76c0f1894304b2)) (q (w 0xab458481810136 0x1c62db85e7090a 0x138c35b835f00a9 0x312202ac5e71886) (w 0x78c013816f00ce 0x177c0ba848503b6 0x9e0b683cf1092 0x216a033c32906cd)))))))) (q (q (q (q (q (q (q (w 0x4fc2ef8027189e 0x4743b140278f3a 0x964562830e8137 0x1864621866109ce) (w 0x1c4229851904e2 0x27465a82ad0136 0x1e431c80271456 0xd9400985df019a)) (q (w 0x19c179800b1432 0x222a038c04301d6 0x216c1ca850d01e6 0x177c27289d90b86) (w 0x2e41cf80068137 0x69c2bd8ac50aee 0x1e424877703aa 0x31a404d80d112a9))) (q (q (w 0x3ac0058a190026 0x78c02b409b80e2 0x2b0c1e6811103b6 0x13945018a5d02ea) (w 0x1d1c4454057831e 0x42c04ec0db01ce 0x1ddc1e780571102 0xb0202bc18f1092)) (q (w 0x114c1388619000e 0x1e743fa805710b6 0x31a42ef806705e6 0x10c07580130136) (w 0x1e0058a1900e2 0x179c515805d0839 0x2c50c80070fb2 0xdd444540078026)))) (q (q (q (w 0x89c18381f500e6 0x22043ce87f51812 0xf3c14e85df03be 0x15c16182f880af) (w 0x1c07580cd1432 0x314c42d40578016 0x2c02b8a191102 0xe9a02bc11d000e)) (q (w 0x177c50c888109ca 0x15c00980070016 0x1fd419480b480af 0x15c238835f1432) (w 0xa7400581df0086 0x3ac0038055000e 0x1b32003c0130016 0x30242bb862512d6))) (q (q (w 0x10e06881428027 0xd3202ac2f3023d 0x4bc1fa40578cae 0x1762b787050d92) (w 0x19e341838f0091 0x1c60ea88c91991 0x9a2039c0fb0e49 0xbcc213409b9526)) (q (w 0x2d6612800a814f 0xd428082850695 0x12a41d840eb886e 0x47e53c80068223) (w 0x16bc17380af07cd 0x23c13f8354825f 0x6ec17a8445070a 0x19241a5413f8b5e))))) (q (q (q (q (w 0x10da0a1c007050e 0x620bac6770bee 0x662ba81e30546 0x47e0038339023d) (w 0x1c9209fc64d027d 0x5e654980cb01ae 0x52e123824b0295 0x16044dd80810d69)) (q (w 0x2b0c24284e1158a 0x2c2ef8007196a 0x143401780228303 0x6164f0800a805f) (w 0x18ac24482431229 0x158415c4187890a 0xf5a0c4c0070016 0x63600581df0302))) (q (q (w 0x29bc128814d0df5 0xe8c36e860317a6 0xff435b84850916 0xe6c3478ad50af6) (w 0x1c2ef8ac309c2 0x53614e800b03be 0x180c4ae81870aed 0x18cc2ef851f0a9a)) (q (w 0x2c00384c703be 0x2fc40108cc0830f 0x1c241a082888323 0x104422d86a1010a) (w 0x18642ba81db0546 0x25d417e88af0c36 0x18cc2ef85ff0abe 0xd820cac0070016)))) (q (q (q (w 0x6430c41978952 0x17fc2af89750c36 0x66003800b0bbe 0x8bc2bd81730321) (w 0x177c1eb83a50916 0xa7400581df000e 0x64608a800a82e7 0x1524190817d06f5)) (q (w 0x5020beca6f0cf2 0x60405181db03c6 0x16640d58061054a 0x205c3e1881f106e) (w 0xb0c20a800b0ea2 0x612051c0070126 0x1c9439c8023063e 0x24c20a8a93019e))) (q (q (w 0x28c0638107000e 0x32a418f81808047 0x105408380230e8a 0x2a9439e4023800e) (w 0x50452681808283 0x50605182f30046 0x66e17f8ae10461 0x66c3ff80611009)) (q (w 0x15dc24285630c9a 0x2c2ef80bf02ca 0x61416180070c66 0x1ba2030c2f3149a) (w 0x1843b180cb01ae 0x85c43c40619526 0x24c549814100c2 0x18601180a3000e)))))) (q (q (q (q (q (w 0x78c5e98c490109 0x60456184e103b6 0x19c3e080570f9e 0x1e040d58165090a) (w 0x1f243e287450fa2 0x2c2ef802300c2 0x203a011c0070126 0xd5c01780a5023e)) (q (w 0x15e00380931116 0xc84624870114dd 0x22ac0b38bd3026a 0x19c0c7880f180e) (w 0x6ac0b28485004e 0xd5c44580570f3a 0x1ddc42487d910b6 0x177c04980a30046))) (q (q (w 0x8e00386330016 0x126465d82870565 0x5b4199821301f6 0xd4437a83c10846) (w 0x120c0dc83210e02 0x205c40986330016 0x9e1748007082a 0x207c28f80e5191d)) (q (w 0x204c56184e1004e 0x18cc24284150ea2 0x9e00585df000e 0x9c02bc2450549) (w 0x1f7c17488370b32 0x8c00384150f86 0x1860e48b00804f 0x76c382814b0b95)))) (q (q (q (w 0xea42bb83a317a6 0x139431584691816 0x2b0c24284e1151a 0x177c0038633196a) (w 0x135439240858016 0x7540f580c912ea 0x177c0428c291682 0x28e54982f30016)) (q (w 0x75406489750345 0x28c0428c291682 0x177c549806105e6 0x108c08c40858016) (w 0x21401d87490eb6 0x1d5201dc0070016 0x2a4c3f580cb01ae 0xccc26a8072810b))) (q (q (w 0x7ac0ea8a9312ea 0x3040d140739682 0x75403989750666 0x18401d80851682) (w 0x2c2ef8a9305e6 0x10c07987d08077 0x282021c7bf0096 0x2cbc11f83211412)) (q (w 0x73402189750b46 0x754462802d0e4e 0x1f243df82e71682 0x2c2ef80270076) (w 0x8e01180070c66 0x534152864b0699 0x204c3a88817103e 0x1c2638415104e))))) (q (q (q (q (w 0x9e01181870016 0xee14e8bfd0319 0x1f840a680d10fd5 0x532021c03b0e92) (w 0x26743b388791072 0x34401681f3039a 0x88c17a80431682 0x543f54043830e)) (q (w 0x1d243f087ed029a 0x61c00584c70fca 0x14fc08540158076 0x36c190848b0cf2) (w 0xb40f985a5165e 0x541738b410062 0x131c11186330086 0xd3200ac00b000e))) (q (q (w 0xa42528497099e 0xd5c445814d047e 0x543bb884910b6 0x8c2638187004e) (w 0x1f0a00ac0070016 0x8e0038415106e 0x9e0038633032d 0xc616184a91781)) (q (w 0xcfc30d82a31229 0x10e2948673137e 0x207c3b680e70af2 0x6540b681510062) (w 0x1f0c40b88130bbe 0x8c00a807b082a 0xc600580070c66 0x54018850f0549)))) (q (q (q (w 0x1c20a8827102e 0x177c03889748063 0x18600384150016 0x2a5c038c16d0a01) (w 0x1f0c17480610426 0x1f7c0118007082a 0x1c20a88170062 0x21dc17187248063)) (q (w 0x2a4c0dd80c7019e 0x18617985af0236 0x2c4c2bb8c5701b1 0xb0406481d51816) (w 0x1ce39c88070172 0x1cc17f81f517a1 0x5b40888109100e 0x199454982c30bbe))) (q (q (w 0x2c51882f30236 0x16bc1268321000e 0x315c20786cc80e7 0x7540068b130aee) (w 0x3616086490192 0xc1406983110491 0x28400683930036 0x12457081f501be)) (q (w 0x65403987ff05fe 0x18403d80bd1462 0x93433283210286 0x177c54982f30236) (w 0xb0c00386330016 0xc400a85af0c96 0x6e32687c0801b 0x6a024c00700ce))))))) (q (q (q (q (q (q (w 0x65402487d10e06 0x1f243e2813f00f6 0x541618007001a 0x5e43e4400d8062) (w 0x16bc00680290a1e 0x192006c031002a 0x302c501839509a6 0xa4c0d3802b1116)) (q (w 0x12d403580cf01d2 0xbcc2ef81bb019a 0x10c084401b88e2 0x9c44580e70eda) (w 0x6c03d819502da 0x1c319800b0bbe 0x1f644248031002a 0x220200dc00d10b6))) (q (q (w 0x1f6400d802b814e 0xaf2006c031001a 0xe84092870502ba 0x9245898c0b0746) (w 0x19343ee83110312 0x1f8461480850642 0x16bc004824d0e92 0x1c319800b0bbe)) (q (w 0xc4179800d002a 0xe84151870c8013 0x186c30c8c49040a 0x25d40ed8a3d0aea) (w 0x157c00385ff0bbe 0x1fd408c80190016 0xc400a800910b6 0x2bc0004009801a)))) (q (q (q (w 0x143c2d7812f02d6 0x243e487d90f7e 0x600a8031001a 0xbac4ce821918f9) (w 0x73402280a08013 0x5642fb82c118fa 0x2440f82eb0c66 0x1d4440981730fbe)) (q (w 0x540058001098e 0xbac02b8007082a 0x1d4440981730fbe 0x1c0008415002a) (w 0x1ec1dc81be8013 0x1c20a800b0012 0x7ca004c001002a 0x2bc0a1802d046a))) (q (q (w 0x16bc222813f1682 0xfc0f3400d800e 0xf944458089010e 0x216c0b987f50096) (w 0xbd400687771092 0x131c11180150c66 0x2400580070002 0x3601c83a48013)) (q (w 0x1ec0df8227196a 0x40ef829d0012 0x1c00585df002a 0x1fe453786828003) (w 0x213c1ec864d0732 0x204c3ef809302ca 0x17ec13884850ea2 0x45e784530c32))))) (q (q (q (q (w 0x1054413800b0bbe 0x20dc08b80070b32 0x10540008191054a 0x4540004009800e) (w 0x177c09140158016 0x207a00dc0070016 0x2b02016c7030606 0xb8434a86d5040e)) (q (w 0x54c0054031876a 0x19343fc403f800e 0x5415287df005a 0x24413883700f6) (w 0x45c00384150f86 0x10543e18015054a 0x26c4aa4009800e 0x246278ca9020e))) (q (q (w 0x5600585df0002 0x24c0b2849502f9 0xfc2428cb50036 0x188c14586190bf6) (w 0x177c22980070c66 0x49c5a0402d8016 0x6c20c802d010a 0x177c00082f3189e)) (q (w 0x19241f940438016 0x21432582130b62 0x6c021809b005a 0x2a4c22986190bee) (w 0x177c00082f3189e 0x177c059402d8016 0xc402783dc8087 0x18cc0498165109e)))) (q (q (q (w 0x3c2018c781150a 0xc43df8b4106f2 0x2a1401685bb0086 0x121401f86190bee) (w 0x177c229801b196a 0x41e780070016 0x17c200ac0150012 0x1924282866d0b62)) (q (w 0x177c5498c4f0052 0xb62d780010016 0x7041e480c50695 0x19b417882410b62) (w 0x1f3c3248505159e 0x6c01685bb189e 0x177c00a864b0b5e 0x41e780070016))) (q (q (w 0x313c01540158012 0x177c00480150fb2 0x6fa004c0010016 0x240ef8a53091e) (w 0x472000c00b0002 0x28ac152800998d2 0x56000800b0bbe 0x6e00080b50f85)) (q (w 0x1c00083450015 0x39c0cb881e8057 0x1664319828d0242 0xd740388100805b) (w 0xb41b383330426 0x250c4b4803f0056 0xa940318c6f102e 0x432d800b0bbe)))))) (q (q (q (q (q (w 0x8c1ea8007002a 0x5600d80010016 0x1c152806307c5 0x2c00a83d50002) (w 0xd5c01440158002 0x196c011ca2b0037 0x44a1800a805b 0x10e03f80008063)) (q (w 0x5a2022cabf00b9 0x29e4190837b0516 0x125a024c0070002 0x10fa025c6930a66) (w 0x19943808679012e 0x4dc160404f8642 0x1a4c099830b0caa 0x9c3ca804f06f6))) (q (q (w 0x12401f873d0f0a 0xc7418982f3027a 0x400386330062 0xa8c0ed8044804f) (w 0x38c06f80b10026 0x484552804581ce 0xfc12983a3004e 0x197c26d84ed196a)) (q (w 0x4f4024811900f2 0x177c018831d0626 0x1c00086330016 0x482013c2f306ca) (w 0xe8c27e87e5008a 0x12412987ff007e 0x4f426d84ed0626 0x1e34637865f1286)))) (q (q (q (w 0x18cc013875b1056 0x177c000802d06ca 0x9e17980070016 0x177c000802d0031) (w 0x6601380070016 0x8fc0ba804b1595 0xc609e816d0952 0xfc01881f70241)) (q (w 0x6408c8661063a 0xbcc01388510f26 0x401683650c66 0x66003800b0bbe) (w 0xb9c09080450f7d 0x31bc3e2801506ca 0xe8c01f89430626 0x1d1427684db04a6))) (q (q (w 0x1c00086330cbe 0x4a013c00b0bbe 0x1efc09080df149a 0xe8c01f8c6f06ca) (w 0x197c27684db04a6 0x1f3c3c080270c66 0x2c2ef8001005a 0x540218019000e)) (q (w 0x25405683ec8027 0x253407e821b06f6 0x8fc0098c4b0692 0x31bc09e87c90952) (w 0xac4a183130f82 0x1e040138253072a 0x5402180190f9e 0x2c2ef8001005a))))) (q (q (q (q (w 0xd6c3df4013800e 0x25c06d80e7012a 0x1c241e1845b137e 0x188c55f84630de6) (w 0x13c1bd828b011e 0xfc01380130fa2 0x13b418987c10056 0x197c4a1813d09b6)) (q (w 0x1d143e7878118de 0x177c01680190f8a 0x1c00086330016 0x2a009c043002a) (w 0x4e009800107aa 0x313c0648cbd0581 0x2c2ef8943063a 0x5417980130002))) (q (q (w 0x56000800b07aa 0x250c18e86050839 0x40058013002a 0x1c2410480c28027) (w 0x136c0b985810da6 0x131c14e87930e7a 0x77c431868f196a 0x4c01f827b1886)) (q (w 0x2c2ef8001005a 0x89a00ac043000e 0xa740ef81bf001a 0x177c0038013196a) (w 0x279c00a400d8016 0xb4021800d0f26 0x77c00080070bbe 0x2d4a006c00b0026)))) (q (q (q (w 0xb2c23180210da6 0xa7401d848f01fe 0x177c3478cb5098e 0x77c431852f15aa) (w 0x4c01f80011886 0x11c400386330016 0x3423881bf001a 0x7ba000c00b0026)) (q (w 0x2f4c372400780d2 0x482005c7511026 0x56c1fa400d8c66 0x1e2009c70500ba) (w 0x1f7c3c1801585ea 0x14c15487148033 0x1efa010c6d3076a 0x252013c07905e6))) (q (q (w 0x6940d8866b078e 0xb602883da8057 0x2018c56d0001 0x1c6c10a403b80da) (w 0xf1442786f50332 0xe450985ec807f 0xd0411d822d15b2 0x51c236848c8073)) (q (w 0x26a408683c3009a 0x2c243ee404381ce 0x4e4115840c808b 0x74c11082548093) (w 0x244116404b81ea 0xa0402c899f0bee 0xc22026c29d10b6 0x2743b28c1d0172))))))))) (q (q (q (q (q (q (q (q (w 0x18e40bd804d0aba 0xedc34c404f8002 0x1bc1d982b7041e 0x7b417985870602) (w 0x14600081af130a 0x222c02680490001 0x1263ec87f50126 0x1fd41f581dd0bf9)) (q (w 0x1b442d87d9023a 0x408380510092 0x14e132880e8093 0x13409c822b009e) (w 0x7d4025404f8002 0x16c44580e705a6 0x32c3b2831510be 0xd1c31c832301ae))) (q (q (w 0x1fd4132880f056a 0x1b442d8b350002 0x1f64024829d009e 0x43fa810700a2) (w 0x12404188268093 0x27f4000404982ee 0x13e13287848097 0x12602481770805)) (q (w 0x2d0400080cb0359 0x15e2d9800080a3 0x202dc3ad0001 0x1624000405d83da) (w 0x18e2c2800080c3 0x2032c5830001 0x7c4000406783d2 0x1ae2c3800080d3)))) (q (q (q (w 0x1b9a036c0310ad5 0x3044000406f8062 0x1ce203800080e3 0x203cc1ad0001) (w 0x2c84000407f943a 0x21e1728000810b 0x2044c40d0001 0x4e4000408f8602)) (q (w 0x24e01882328123 0x204ac3350001 0x6bc0004047808e 0x17e02f80008137) (w 0x204ec33d0001 0x157400040a3839e 0x29e0a78000814b 0x2056c57d0001))) (q (q (w 0x22c00040af833a 0x2ce11580008117 0x5fa000c42b0001 0xc421440b58062) (w 0x29406587648063 0x2a62059c0910166 0x2cc42d840300b2 0x5dc02882e7053a)) (q (w 0xba405340498092 0x209c041879c80a3 0x126024817701a2 0x26c023808b00d5) (w 0x114c02687d90117 0x196c02440a790b6 0x173c1d788128167 0x1f1205ec0470096))))) (q (q (q (q (w 0x20ac05e80bf961e 0x23e1c4838b011e 0xec02e80bf1055 0x1e2404783890716) (w 0x122004c0090166 0x17c424403b80be 0x26068803b0012 0x24411f85a70129)) (q (w 0x12604880ea8077 0x6e0b880090035 0x1f62047c04b0075 0x23c053804d00ba) (w 0xbe017803a811f 0x2f0a023c05d008d 0x118400b83b505da 0x124c23186f5078a))) (q (q (w 0x188c2fd85e506a2 0xa7405b8ac30c42 0x216c02387d908a6 0x1fd4047879d005e) (w 0x6c44087771092 0x8a00bc4830012 0x6e00b85cf0012 0xa743ec805d0115)) (q (w 0x12442d84530c46 0x5e00b85cf0036 0x2425381710451 0x33c3934017802e) (w 0x71200dc071018e 0xa945a58c690632 0xabc41340238012 0x2400b8023005f)))) (q (q (q (w 0x126024803a802f 0xfa00bc05f002d 0x1644cf8b1912da 0x2d5c089403f88a6) (w 0x22e00488810bc6 0x17cc48b80351115 0x18c0358395085a 0x39c3ce40358122)) (q (w 0xef444589bf018e 0x19c2d380890eca 0x2940458171006a 0xfa045c6390122) (w 0x28c3c980591336 0xfe00487cf10a2 0x23e03185cf1455 0x5c43ec804d0719))) (q (q (w 0x1fd2026c08b007e 0x22e00487eb02e2 0x1360258017009a 0x2560048c691101) (w 0x31c03883930b4d 0xbd40528091006a 0x319c3bb80310f3a 0xc604a84e5137a)) (q (w 0xb3204ac31d1695 0xc3413c8bf301da 0x175417086bf0926 0x1a5435186b30bca) (w 0x297414086230d36 0x60c0c98025038e 0x273c14e845313e6 0x1ddc42487d910b6)))))) (q (q (q (q (q (w 0xc401f84e5012a 0x12c026808b0c72 0x80a00bc05f002e 0x9600482a5011e) (w 0x9402e82f70581 0x9600b809b00ba 0x80c3c4873d0a39 0x2406682a50366)) (q (w 0x1fd2018c017038a 0xa940e280311966 0x209a018c009002e 0xa9404a87d91936) (w 0xc40128009002e 0x9cc035401780be 0x10dc01d8067043e 0x2aa012c0910112))) (q (q (w 0x1db40848529067e 0x154c058403181ce 0x38c090403b97a6 0x297c1b2803b0102) (w 0x178c224865f09b6 0xb61ce802c8077 0x207a007c00f0e09 0x16641b180310206)) (q (w 0x26c3308319106e 0x2415280470b9e 0x17404d800900fe 0x5c004804b028a) (w 0x31bc02582a48063 0xc400480470b9e 0x24025802e8063 0xe433c40318062)))) (q (q (q (w 0x8e420984f50982 0xa742f1840504f6 0x28c3c98003106a 0x1f3c3198009016e) (w 0x19543e040038012 0x1ac21685f30176 0x1e201cc7c500c6 0xe601c803f8192)) (q (w 0x17cc32a80cd0d75 0x24031806b085a 0x3241c9404d827a 0x1a411381f5011a) (w 0x17dc02681d500ce 0xa7432f84d3177a 0xe600185e30072 0x245c0738c731335))) (q (q (w 0x18cc06687810076 0xee3e487450f8a 0x71c0bd8aa50025 0x10bc6324013853a) (w 0x4c39e878d001e 0x2b4c1fe806d16ba 0x2c2452f8633131e 0x8e40e3840509b6)) (q (w 0xfac3b0400f853a 0x32406680138e4a 0x3c0ea806700d2 0xc01c80910076) (w 0x3e15787c28007 0xfec17d807106c5 0xc40018009019a 0x1f45164003802e))))) (q (q (q (q (w 0x1c1c36b80210e2a 0x180c2bf83fd08c6 0x9ec11c8bbd09b6 0x6452f829d080a) (w 0x1d2400487eb06ca 0xc0a287bf0fc2 0x10401880170012 0x266c10880b48007)) (q (w 0x1a8c37c89cb070e 0xd442d805912fe 0x5ec05b88490eee 0x2414e8881038e) (w 0x75c0d4800c8033 0x5ec0e3801903aa 0x1f64424829d016e 0x3603d83650fea))) (q (q (w 0x6a457286150ce9 0x1644d484bb005a 0xf14585804910b6 0x1be439180431116) (w 0x2dc0c58149088e 0x1ddc319807b001a 0x1f6400488811092 0x1c4149400d8fea)) (q (w 0xbc006801985ea 0x5c00480310006 0x1ac21680008007 0x6023809b00ba) (w 0x134c32f400d8006 0x2c2413287c10d76 0x1784004813d0bc6 0xb600483470052)))) (q (q (q (w 0xbec038807506c5 0x5c001800d005a 0xc01682a50bc2 0x360068009002e) (w 0xd1c01485e10199 0x334006402d8012 0x3401682a50bc2 0x3600480170006)) (q (w 0x169c44583bd1165 0x18e40488035004a 0x9600488810fea 0xef415882210141) (w 0x115c19b84bb0702 0x203c2e886b3012e 0x25fc11681f504ca 0x4f4012885b00b2))) (q (q (w 0x5ec1a3829d1092 0x43ec87f50c72 0x17f4012885a805b 0x1f64424817b005a) (w 0x1e72000c7f50002 0x14a000c0010032 0x1fd4000882713f6 0x17c00b8003001a)) (q (w 0x7d414582268003 0xd3c1a48c4b06f6 0x75405480790812 0xb0403880c901a6) (w 0x80a001c2e70056 0x2400080030046 0xba40438a96801b 0x116a00bc21300a2))))))) (q (q (q (q (q (q (w 0x118c383802100fa 0x1b9411c86030afe 0x136c584829d04f6 0xf3c52f85e30676) (w 0xfec3a888130586 0x80c2cc8017001e 0x18cc0048003054a 0x136c1c3800a8043)) (q (w 0x2c2420285e30892 0x3c010816114be 0x80c2cc800d002e 0x241fd8003054a) (w 0x33431980010586 0x100413286ba8007 0x1a4064834700f2 0xac5a0810500e2))) (q (q (w 0x3da005c00905ce 0x1e240d0400d9612 0x80c152800d0366 0x2400080030016) (w 0x8fc1f74003819a 0x216c445844b0122 0x63c4e78a030a96 0x2e004888109ca)) (q (w 0x12a410c83cb0ec9 0x92c131400f810e 0x173c0ea86910afe 0x1bc032806b0dd6) (w 0x96c48b85c9072a 0x21243bb829d02f6 0x2441e7879d0fb2 0x86004888108ca)))) (q (q (q (w 0x8449080c11299 0x168c44587650172 0x2c17380a5001e 0x1043ce80170fb2) (w 0x16414e8a988017 0x1f64005885b001f 0x5c17380410f3a 0xa942f082028017)) (q (w 0xa2005c0090016 0xc74634834711ae 0xa92010c00b0012 0x8400480238bc2) (w 0x1d92010c0010006 0x86416f80a50182 0x9619482e705ba 0x36c01289a910b5))) (q (q (w 0x1f64173832905be 0x2c01082030f3a 0xc0008009002e 0x5e00480a28017) (w 0x8c00b85e10031 0x1c43b240098012 0x2406782eb018e 0x17c00080030016)) (q (w 0xa742f184730003 0x2ab43b18835079a 0x12c20e8cdd00ce 0xe08e87931102) (w 0x26173807102dd 0x12c3ec80dd0fea 0x5c43bb88490f3a 0xe06680030002))))) (q (q (q (q (w 0xcfc1a082a30439 0x17fc0b48a5f0c32 0x2e00085e314f2 0x1f3c5ab87c104ca) (w 0x9c2f1804b0e8a 0x2d0200bc11d079e 0x5c3ec4021807e 0x1f7200bc0210096)) (q (w 0x9943fd874d01ba 0xd1c014804f0002 0xa74584861b0bfe 0x400b811d0bc6) (w 0xa740b481308047 0x8e00080170046 0x21243bb80dd0fe9 0x24015c001004b))) (q (q (w 0x5c011879d1102 0xe0668003023a 0x174003400998d2 0x2202003c2e700ae) (w 0x1c3fa80850126 0x21243bb84830006 0x10c4266813a800f 0x32c3b2806700c2)) (q (w 0x5e02d807301ae 0x444080250fb1 0x8c16180ee8047 0x13940858b8d14ba) (w 0x1c3ec80171102 0x21243ce8635031e 0xc1e784830012 0x7fc2a440078002)))) (q (q (q (w 0x442487770a3e 0x2145538880802f 0xc00480071116 0x43c30084ca8047) (w 0x212414782d30a42 0x39c1008003031e 0x222c3fa83e90002 0x5a012c0010fb2)) (q (w 0x36c0854017831e 0xb9c00b832905be 0x63c01187d9004a 0x1684004879d1116) (w 0x1e0008003000e 0x1e00380090031 0x182004c0410005 0x32c3b2806706d2))) (q (q (w 0x1f642ff829d01ae 0x4004805b010a 0x1bbc0378478802f 0x1c4c2f2870b0252) (w 0xa74164817b0c36 0x12c3ec818b0bfe 0xc1e780171102 0x1e744248777000e)) (q (w 0x217a00bc0010012 0x2740568503062a 0x8e00380170012 0x11e42e4832500dd) (w 0x2c4c4d685391722 0xa7440781f502f6 0xac194816b196e 0x8c440804b0fb2)))))) (q (q (q (q (q (w 0xf3c3ce8017068e 0x21243bb80070006 0x62001c0010012 0x1da001c0030012) (w 0x18d40c78ad11636 0x1e14e80010bfe 0x6a001c05f0005 0x18ac16b40098096)) (q (w 0x29e200bc00107fe 0x31ea00dc00104de 0xa8c0b184c1088e 0x29e4564865f0522) (w 0x8e00085e302d2 0x2f342cb8ce917ad 0x2b441df8bc9002e 0x5e00080590bfe))) (q (q (w 0xc8431582c50039 0x89415f82cf1972 0x8040008635077e 0xfa43ec888b0bee) (w 0x284200ec00110b6 0x12ac2ab8425140e 0x3245bb402581aa 0xae00182f31246)) (q (w 0x27c001804b0f91 0xb600080030fca 0x31a406480790581 0xbe1f0865b00aa) (w 0xac3e4402d805a 0x39c514402b8006 0x17fc3a287810046 0x9c015804b0002)))) (q (q (q (w 0x9e02080cd005a 0x1d243c180170045 0x18ec001809f0fca 0x5e0008027005a) (w 0x9c04f80410029 0x1f6200ac001002e 0x404f80178096 0x1fd2013c01500be)) (q (w 0x54013802b80be 0x2617a8008802b 0x33c06380710ea9 0x99402587c0804f) (w 0x9943ff402d9612 0x1aa01ac0030063 0x75430a83df072a 0x80402c81d9193e))) (q (q (w 0x4401a804f0002 0xb41118037003e 0x4600080150006 0x4458482650fb9) (w 0x17c00b8011802a 0x216c27c879c805b 0xb4100805f0006 0x4401580010022)) (q (w 0x42004c0090023 0x64008402b82be 0x2ba00cc05f0056 0x7c3fe402b88e2) (w 0x31c03882c100d2 0xd1c0dd80e105ea 0x6ec07080450002 0x641a380110012))))) (q (q (q (q (w 0x9400e401f802a 0x6ec0018033019a 0x44111802b003e 0x2400a8019068e) (w 0xbd4013805f0002 0x1c439c40098022 0x4617a80cf018e 0x1c945a588611455)) (q (w 0x1c40348cdd0ec2 0x47401080c91682 0x5600482e70006 0x1c40ea80690025) (w 0xc01080c91682 0x1e32009c00905ce 0x4c00187c9000e 0x566348014800f))) (q (q (w 0x4c3ce89cf0fb1 0x54025805f000e 0x31c0388724800f 0x2406782e70006) (w 0x3e40958b408027 0x4200ac0010012 0x40038015187a 0xaec1898030800f)) (q (w 0x196c003800302aa 0xb9c0074015805e 0x216c00b800f8012 0x1c00183270f3a) (w 0x1c00a8009020a 0x36c1558cb6802b 0x4400982e705be 0x2400383291656)))) (q (q (q (w 0x82003c001002a 0x240b4829d0082 0x4c400440118002 0x216a008c0070022) (w 0x1f640018011001e 0x1ec025805f0022 0x2202001c011000e 0x1c00485af025a)) (q (w 0x44001801301a2 0x4c0968008800f 0x34400380290022 0x2a001c05f0006) (w 0xa8c294834317c6 0x19dc584854d0036 0x17fc0b881690046 0xc000863b0ea2))) (q (q (w 0x2602f8202800f 0x166408e82a5000e 0x4741fc40078006 0x1e0018599000e) (w 0x1c020805f104d 0x166400383310006 0x3441340078006 0x1e001800700be)) (q (w 0x1a005c11d0d2e 0x24cc03d400d8106 0x2e003800d0016 0x196c4938b4b0549) (w 0xc003800b07f2 0x2f1c0ab8098801b 0x415085e313aa 0xfe432d89270e7a)))))))) (q (q (q (w 0x178400680070016 0x24001800b054a 0x344000c0030016 0x1c00182a4800f) (w 0xe0018826800f 0x1a004c2eb0001 0x3340004005800a 0x2e01e8000800f)) (q (w 0x1a000c2930001 0x2a001c0030082 0x1c02087d90082 0x104002895e8017) (w 0x2002c003000e 0x14226800900e2 0x2c0038041153a 0x5f0006))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h22 h28 h44 h52 h56 h58 h60 h64 h74 h89 h90 h94 h122 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u101 Z1890 101),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z314 7),Z4138,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),(R (R Z2164 u105 105) u122 122),(R Z3262 u123 123)⟩,⟨Z541,(R (R Z1469 u61 61) u157 157),Z2365,Z3666⟩,⟨Z761,(R Z1656 u94 94),Z2583,Z3940⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1915 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 (R u22 Z1197 22) 56),(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨Z599,Z1553,Z2389,Z3756⟩,⟨Z780,Z1729,(R (R Z2641 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4091,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u37 Z2278 37),Z3425⟩,⟨Z656,Z1572,Z2450,Z3897⟩,⟨Z808,Z1787,(R u37 Z2706 37),Z3983⟩⟩,⟨⟨⟨Z182,Z4115,Z182,Z182⟩,(R (R u22 Z1097 22) u150 150),(R Z2060 u120 120),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z497,(R (R Z1391 u89 89) u123 123),Z2340,Z3601⟩,⟨(R u7 Z723 7),Z1603,(R u57 Z2493 57),Z3920⟩,⟨Z880,Z1846,(R u56 Z2767 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,Z943,(R u101 Z1898 101),Z2843⟩,⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R (R Z2191 u44 44) u171 171),Z3306⟩,⟨Z551,(R u125 Z1493 125),Z2370,Z3690⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),(R (R Z2592 u113 113) u122 122),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z993 u52 52) u148 148),(R u101 Z1935 101),(R u57 Z2922 57)⟩,⟨(R u7 Z344 7),(R u56 Z1201 56),Z2254,Z3352⟩,⟨Z618,Z1557,Z2401,Z3773⟩,⟨Z790,Z1749,(R Z2645 u123 123),Z3966⟩⟩,⟨⟨⟨Z153,Z4099,Z153,Z153⟩,(R u22 Z1028 22),(R u101 (R u71 Z2000 71) 101),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u90 (R u74 Z472 74) 90),Z1355,(R (R Z2299 u61 61) u173 173),Z3446⟩,⟨(R (R Z678 u10 10) u142 142),Z1580,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u1 Z823 1),Z1813,(R u37 Z2719 37),Z3987⟩⟩,⟨⟨⟨Z186,Z4119,Z186,Z186⟩,(R (R u22 Z1101 22) u150 150),(R u57 Z2074 57),(R u125 Z3186 125)⟩,⟨Z509,(R u90 Z1422 90),Z2344,Z3613⟩,⟨(R u71 Z736 71),Z1609,(R u57 Z2506 57),Z3924⟩,⟨(R u90 Z899 90),Z1861,(R u22 Z2773 22),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u37 Z1906 37),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 (R u22 Z1186 22) 56),Z2203,Z3317⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u22 Z1508 22),Z2376,Z3703⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),Z2607,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z997,(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R u71 Z368 71),(R (R Z1231 u86 86) u120 120),Z2262,Z3375⟩,⟨(R Z625 u5 5),Z1562,Z2414,Z3823⟩,⟨Z798,Z1754,Z2683,Z3971⟩⟩,⟨⟨⟨Z157,Z4105,Z157,Z157⟩,(R Z1049 u5 5),(R u56 Z2025 56),(R u125 (R u121 Z3143 121) 125)⟩,⟨(R u90 (R u74 Z482 74) 90),(R (R Z1364 u28 28) u155 155),(R u101 Z2317 101),Z3472⟩,⟨(R Z702 u94 94),Z1584,Z2474,Z3909⟩,⟨(R u65 Z849 65),Z1819,(R u56 Z2754 56),Z3991⟩⟩,⟨⟨⟨Z247,Z4128,Z247,Z247⟩,(R u7 Z1139 7),Z2117,Z3229⟩,⟨Z522,Z1428,Z2348,Z3639⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3928⟩,⟨(R u90 Z910 90),Z1868,(R (R Z2802 u86 86) u120 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4068,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,(R u37 Z1910 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z335 7),Z4156,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u22 Z1193 22),(R Z2218 u105 105),Z3321⟩,⟨(R u74 Z576 74),(R u22 Z1515 22),Z2383,Z3752⟩,⟨Z776,Z1724,(R (R Z2616 u52 52) u179 179),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1018,Z1958,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z387,(R u57 Z1251 57),(R Z2272 u124 124),Z3386⟩,⟨(R Z651 u69 69),Z1566,Z2434,Z3866⟩,⟨Z802,Z1761,(R (R Z2698 u120 120) u124 124),Z3975⟩⟩,⟨⟨⟨Z161,Z4109,Z161,Z161⟩,(R u22 Z1087 22),(R u56 Z2031 56),(R u125 Z3155 125)⟩,⟨(R u74 Z488 74),Z1384,Z2333,Z3506⟩,⟨(R u7 Z714 7),Z1589,Z2485,Z3914⟩,⟨Z868,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u22 Z2762 22),Z3997⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,(R u7 Z1149 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z529,Z1437,Z2356,Z3651⟩,⟨(R u71 Z751 71),Z1652,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3936⟩,⟨Z919,(R u37 Z1876 37),(R u56 Z2807 56),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u101 Z1892 101),(R u56 Z2815 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2170,Z3293⟩,⟨Z543,(R (R Z1470 u61 61) u157 157),Z2366,Z3668⟩,⟨Z762,Z1657,(R (R Z2588 u113 113) u122 122),Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 Z1932 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z341 7),(R u56 (R u22 Z1198 22) 56),Z2250,Z3327⟩,⟨Z602,Z1554,Z2392,Z3757⟩,⟨Z782,Z1732,(R (R Z2642 u113 113) u123 123),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1341,(R u37 Z2287 37),Z3427⟩,⟨Z667,Z1574,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3898⟩,⟨Z811,Z1788,(R u37 Z2710 37),Z3984⟩⟩,⟨⟨⟨Z183,Z4116,Z183,Z183⟩,(R (R u22 Z1098 22) u150 150),(R Z2061 u120 120),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z499,(R Z1392 u123 123),Z2341,Z3608⟩,⟨(R u7 Z725 7),Z1605,(R u57 Z2497 57),Z3921⟩,⟨(R u22 Z883 22),Z1848,(R u56 (R u22 Z2768 22) 56),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R u65 Z21 65),(R u65 Z21 65)⟩,Z944,(R u101 Z1899 101),Z2850⟩,⟨⟨(R u71 Z327 71),Z4145,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,(R (R Z2193 u44 44) u171 171),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R Z1494 u89 89) u94 94),Z2371,Z3691⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨(R u71 Z363 71),(R u56 Z1202 56),Z2256,Z3353⟩,⟨(R Z620 u5 5),Z1558,Z2404,Z3818⟩,⟨Z794,Z1750,(R (R Z2646 u113 113) u123 123),Z3967⟩⟩,⟨⟨⟨Z154,Z4100,Z154,Z154⟩,(R u22 Z1030 22),Z2011,(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u90 (R u74 Z476 74) 90),Z1358,(R u101 Z2304 101),Z3449⟩,⟨(R u74 Z679 74),Z1581,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨(R Z833 u145 145),Z1814,(R (R Z2722 u61 61) u181 181),Z3988⟩⟩,⟨⟨⟨Z187,Z4121,Z187,Z187⟩,(R (R u22 Z1102 22) u150 150),(R u57 Z2076 57),(R u125 Z3187 125)⟩,⟨Z512,(R u90 Z1423 90),Z2345,Z3632⟩,⟨(R u71 Z739 71),(R (R Z1627 u28 28) u160 160),Z2511,Z3925⟩,⟨(R u90 Z904 90),Z1865,Z2784,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u37 Z1907 37),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z332 71),Z4151,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,Z2205,Z3318⟩,⟨(R u74 Z573 74),(R u22 Z1509 22),Z2379,Z3742⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),Z2610,Z3951⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,Z999,(R u101 Z1940 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z369 71),(R (R Z1232 u86 86) u120 120),Z2264,Z3382⟩,⟨Z628,Z1563,Z2415,Z3824⟩,⟨Z799,Z1755,Z2689,Z3972⟩⟩,⟨⟨⟨Z158,Z4106,Z158,Z158⟩,(R (R Z1072 u69 69) u86 86),(R u56 Z2028 56),(R u125 (R u121 Z3144 121) 125)⟩,⟨(R u90 (R u74 Z483 74) 90),(R (R Z1365 u28 28) u155 155),Z2329,Z3500⟩,⟨Z705,Z1585,Z2480,Z3910⟩,⟨(R (R Z859 u89 89) u113 113),Z1822,(R u56 Z2755 56),Z3992⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4129,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u7 Z1145 7),Z2122,Z3231⟩,⟨Z523,(R u90 Z1431 90),Z2349,Z3644⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,Z3929⟩,⟨(R Z913 u86 86),Z1869,(R (R Z2803 u86 86) u120 120),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,Z961,(R u37 Z1911 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z336 7),Z4157,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u22 Z1194 22),(R (R Z2219 u105 105) u123 123),Z3322⟩,⟨(R u74 Z585 74),Z1516,Z2385,Z3753⟩,⟨Z777,Z1726,(R (R Z2618 u52 52) u179 179),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨(R u1 Z398 1),(R u57 Z1253 57),(R Z2273 u124 124),Z3388⟩,⟨Z652,Z1568,Z2435,Z3868⟩,⟨Z803,Z1763,(R (R Z2699 u120 120) u124 124),Z3978⟩⟩,⟨⟨⟨Z163,Z4112,Z163,Z163⟩,(R u22 Z1089 22),Z2033,Z3158⟩,⟨Z493,(R Z1388 u89 89),Z2335,Z3521⟩,⟨(R u7 Z716 7),Z1590,Z2486,Z3915⟩,⟨(R u22 Z871 22),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2764 56),Z3998⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4133,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u71 Z1158 71),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z535,(R Z1445 u124 124),Z2358,Z3661⟩,⟨Z754,(R Z1653 u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3937⟩,⟨Z921,(R u37 Z1885 37),(R u56 Z2808 56),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,Z938,(R u101 Z1895 101),Z2821⟩,⟨⟨(R u71 Z319 71),Z4140,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),Z2185,Z3294⟩,⟨Z545,(R (R Z1472 u61 61) u157 157),Z2367,Z3670⟩,⟨Z764,(R Z1658 u94 94),(R (R Z2589 u113 113) u122 122),Z3944⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4074,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z973,(R u101 Z1933 101),(R u57 Z2920 57)⟩,⟨(R u7 Z342 7),Z1199,Z2251,Z3328⟩,⟨Z605,Z1555,Z2394,Z3767⟩,⟨Z787,Z1734,(R Z2643 u113 113),Z3964⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u22 Z1025 22),(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨(R u65 Z424 65),Z1352,(R u37 Z2291 37),Z3443⟩,⟨Z668,Z1577,(R (R Z2457 u44 44) u176 176),Z3899⟩,⟨(R u1 Z814 1),Z1791,(R u37 Z2712 37),Z3985⟩⟩,⟨⟨⟨Z184,Z4117,Z184,Z184⟩,(R (R u22 Z1099 22) u150 150),(R u57 Z2067 57),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z500,(R (R Z1393 u89 89) u123 123),Z2342,Z3610⟩,⟨(R Z728 u143 143),Z1606,(R u57 Z2499 57),Z3922⟩,⟨(R u90 Z892 90),Z1849,(R u56 (R u22 Z2769 22) 56),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 (R Z1904 u69 69) 101),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z328 71),Z4146,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1183 22),(R (R Z2194 u44 44) u171 171),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u22 Z1502 22),Z2372,Z3694⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),Z2594,Z3948⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4080,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨(R u71 Z366 71),Z1213,Z2258,Z3359⟩,⟨(R Z621 u5 5),Z1559,Z2408,Z3820⟩,⟨Z795,Z1752,Z2676,Z3968⟩⟩,⟨⟨⟨Z155,Z4101,Z155,Z155⟩,(R u22 Z1032 22),Z2022,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u90 (R u74 Z478 74) 90),(R (R Z1362 u28 28) u155 155),(R u125 (R u101 Z2310 101) 125),Z3469⟩,⟨(R u74 Z683 74),Z1582,Z2469,Z3907⟩,⟨(R u65 Z840 65),Z1817,(R u101 Z2729 101),Z3989⟩⟩,⟨⟨⟨Z188,Z4122,Z188,Z188⟩,Z1129,(R u57 Z2080 57),(R (R Z3210 u94 94) u122 122)⟩,⟨Z515,Z1425,Z2346,Z3633⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2541,Z3926⟩,⟨(R u90 Z905 90),Z1866,Z2796,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R u37 Z1908 37),(R u56 Z2869 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4152,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1189 56),Z2214,Z3319⟩,⟨(R u74 Z574 74),Z1510,Z2380,Z3746⟩,⟨Z774,Z1712,Z2613,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z370 71),(R u57 Z1248 57),Z2267,Z3384⟩,⟨Z631,Z1564,Z2418,Z3825⟩,⟨Z800,Z1758,(R (R Z2694 u120 120) u124 124),Z3973⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R (R Z1073 u69 69) u86 86),Z2029,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u90 (R u74 Z485 74) 90),(R (R Z1366 u28 28) u155 155),Z2330,Z3501⟩,⟨(R u7 Z710 7),Z1586,Z2483,Z3912⟩,⟨Z864,Z1825,(R u56 (R u22 Z2757 22) 56),Z3993⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4130,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z525,(R u90 Z1432 90),Z2351,Z3645⟩,⟨(R u71 Z748 71),Z1642,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3930⟩,⟨Z917,Z1870,(R (R Z2805 u86 86) u120 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4070,(R u1 Z36 1),(R u1 Z36 1)⟩,Z964,(R u37 Z1913 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨(R u7 Z338 7),Z4160,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 (R u22 Z1195 22) 56),(R (R Z2220 u105 105) u123 123),Z3323⟩,⟨(R u74 Z588 74),(R u22 Z1520 22),Z2386,Z3754⟩,⟨Z778,Z1727,(R (R Z2619 u52 52) u179 179),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4089,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1020,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨(R u1 Z402 1),(R u57 Z1254 57),(R Z2275 u124 124),Z3390⟩,⟨Z654,Z1569,Z2439,Z3895⟩,⟨Z804,Z1765,Z2700,Z3979⟩⟩,⟨⟨⟨Z164,Z4113,Z164,Z164⟩,(R u22 Z1091 22),Z2048,Z3178⟩,⟨Z494,(R (R Z1389 u89 89) u123 123),Z2336,Z3524⟩,⟨(R u7 Z720 7),Z1591,Z2487,Z3916⟩,⟨(R u22 Z876 22),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2765 56),Z4034⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4134,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),(R u74 Z2158 74),(R (R Z3237 u61 61) u191 191)⟩,⟨Z538,Z1447,Z2359,Z3663⟩,⟨Z758,(R Z1654 u94 94),Z2579,Z3938⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u56 Z2810 56),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z940,(R u101 Z1896 101),Z2832⟩,⟨⟨(R u71 Z320 71),Z4141,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2188,Z3300⟩,⟨Z546,(R (R Z1473 u61 61) u157 157),Z2369,Z3689⟩,⟨Z765,Z1659,(R (R Z2591 u113 113) u122 122),Z3945⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4077,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z2921 57)⟩,⟨(R u7 Z343 7),(R u56 Z1200 56),Z2253,Z3351⟩,⟨Z609,Z1556,Z2398,Z3769⟩,⟨Z788,Z1735,(R (R Z2644 u113 113) u123 123),Z3965⟩⟩,⟨⟨⟨Z152,Z4094,Z152,Z152⟩,(R u22 Z1027 22),(R u101 (R u71 Z1999 71) 101),(R u125 (R u121 Z3132 121) 125)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1353,(R u37 Z2294 37),Z3445⟩,⟨(R (R Z675 u10 10) u142 142),Z1578,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u1 Z821 1),Z1799,(R u37 Z2716 37),Z3986⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,(R (R u22 Z1100 22) u150 150),(R u57 Z2070 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z503,(R u90 Z1421 90),Z2343,Z3611⟩,⟨(R u71 Z733 71),Z1608,(R u57 Z2503 57),Z3923⟩,⟨Z894,Z1852,(R u22 Z2771 22),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,Z1905,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z330 71),Z4147,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1184 22),(R (R Z2195 u44 44) u171 171),(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1503,Z2375,Z3696⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),Z2606,Z3949⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4082,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨(R u71 Z367 71),Z1225,Z2260,Z3372⟩,⟨(R Z623 u5 5),Z1560,Z2411,Z3821⟩,⟨Z796,Z1753,Z2677,Z3970⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,Z1041,(R u56 Z2023 56),(R u125 (R u121 Z3142 121) 125)⟩,⟨(R u90 (R u74 Z480 74) 90),(R (R Z1363 u28 28) u155 155),(R u125 (R u101 Z2316 101) 125),Z3470⟩,⟨(R u74 Z685 74),Z1583,Z2471,Z3908⟩,⟨(R u65 Z843 65),Z1818,Z2753,Z3990⟩⟩,⟨⟨⟨Z189,Z4123,Z189,Z189⟩,(R u7 Z1137 7),Z2086,Z3211⟩,⟨Z519,Z1426,Z2347,Z3635⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2547,Z3927⟩,⟨Z906,Z1867,(R (R Z2801 u86 86) u120 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,Z956,(R u37 Z1909 37),(R u56 Z2875 56)⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,(R u56 Z1191 56),(R (R Z2217 u105 105) u123 123),Z3320⟩,⟨(R u74 Z575 74),(R u22 Z1514 22),Z2382,Z3750⟩,⟨Z775,Z1723,(R (R Z2615 u52 52) u179 179),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1017,Z1957,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z386,(R u57 Z1250 57),(R Z2270 u124 124),Z3385⟩,⟨(R Z647 u69 69),Z1565,Z2432,Z3854⟩,⟨Z801,Z1760,(R (R Z2695 u120 120) u124 124),Z3974⟩⟩,⟨⟨⟨Z160,Z4108,Z160,Z160⟩,(R u22 Z1080 22),(R u56 Z2030 56),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u90 (R u74 Z486 74) 90),Z1375,Z2332,Z3505⟩,⟨(R u7 Z713 7),Z1588,Z2484,Z3913⟩,⟨(R u22 Z865 22),Z1831,(R u22 Z2760 22),Z3994⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4131,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z526,(R u90 Z1434 90),Z2353,Z3647⟩,⟨(R u71 Z749 71),Z1651,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3935⟩,⟨Z918,(R u37 Z1875 37),Z2806,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,(R u37 Z1914 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u22 Z1196 22),(R Z2221 u123 123),Z3324⟩,⟨Z597,(R Z1523 u26 26),Z2388,Z3755⟩,⟨Z779,Z1728,Z2630,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4090,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨(R (R Z410 u10 10) u137 137),(R u90 (R u74 Z1328 74) 90),Z2276,Z3424⟩,⟨Z655,Z1571,Z2444,Z3896⟩,⟨Z806,Z1773,(R u37 Z2703 37),Z3982⟩⟩,⟨⟨⟨Z181,Z4114,Z181,Z181⟩,(R u22 Z1094 22),Z2055,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z496,(R (R Z1390 u89 89) u123 123),Z2339,Z3599⟩,⟨(R u7 Z722 7),Z1598,(R u57 Z2490 57),Z3919⟩,⟨(R u22 Z877 22),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 (R u22 Z2766 22) 56),Z4035⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4135,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),(R u74 Z2161 74),(R u125 Z3240 125)⟩,⟨Z540,Z1450,Z2361,Z3665⟩,⟨Z759,(R Z1655 u94 94),Z2580,Z3939⟩,⟨Z924,(R u101 Z1889 101),(R u56 Z2811 56),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
