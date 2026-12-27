import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2051553 : Store4 := (node (node (node (node (node (lf 155653) (lf 59926403964965) (lf 123159329734800) (lf 3326241)) (node (lf 1677893651) (lf 132504104607889) (lf 69825364451359) (lf 1277980)) (node (lf 33537319477269) (lf 4094124061) (lf 7584194605) (lf 33537319477269)) (node (lf 123708011454609) (lf 292768064666468384) (lf 1007723) (lf 123708011454609))) (node (node (lf 2751668233) (lf 3288719399) (lf 531476438915366982) (lf 3211583)) (node (lf 47832447049751) (lf 34638307581975) (lf 53332488618016) (lf 123156845821996)) (node (lf 4228112411) (lf 1564735) (lf 13503521126143666995246) (lf 4228112411)) (node (lf 1315075282931302404) (lf 9445602263833815416992) (lf 572024230805094494) (lf 1315075282931302404))) (node (node (lf 1302673) (lf 1450033) (lf 4501428942933745877018) (lf 3318163)) (node (lf 18143619768329) (lf 31339772715033) (lf 4353900032388126785574) (lf 139650460008506)) (node (lf 35736342749213) (lf 69823216672799) (lf 508967238281003056) (lf 35736342749213)) (node (lf 127005338427555) (lf 57179973926920) (lf 141304291655872) (lf 127005338427555))) (node (node (lf 10805715081) (lf 91882494649641645491191824) (lf 761933) (lf 85772107743256)) (node (lf 7969822186296669536392) (lf 1531963) (lf 7449976939) (lf 139653412798566)) (node (lf 87046200935750735069642768) (lf 140200551866543) (lf 1007667) (lf 87046200935750735069642768)) (node (lf 828759099802173576) (lf 15906513101) (lf 3244303) (lf 828759099802173576)))) (node (node (node (lf 1409359877) (lf 59927477723173) (lf 6107619411) (lf 3162407)) (node (lf 10182728842672787832836) (lf 8855301943827363070096) (lf 140202833862875) (lf 94569274638376)) (node (lf 88521223348365) (lf 4094009373) (lf 132507057627309) (lf 88521223348365)) (node (lf 2885984291) (lf 106115691389105) (lf 8523833435) (lf 2885984291))) (node (node (lf 11275534473) (lf 7449468971) (lf 122060287959190) (lf 3211591)) (node (lf 100615582834835) (lf 4353683833214512447510) (lf 9445746397716005191840) (lf 139649520484396)) (node (lf 6375858207) (lf 69823350956091) (lf 140203907735787) (lf 6375858207)) (node (lf 30239724216359) (lf 6912925767) (lf 572022031244836926) (lf 30239724216359))) (node (node (lf 1187857) (lf 62125695688745) (lf 1810525) (lf 3342691)) (node (lf 252215324504653832) (lf 4362543145) (lf 15503769766) (lf 126456722931776)) (node (lf 53330676293663) (lf 106115691405495) (lf 141303419363505) (lf 53330676293663)) (node (lf 1035923583082487970) (lf 181426532859980) (lf 3195139) (lf 1035923583082487970))) (node (node (lf 14027202705) (lf 106114751783081) (lf 123709890863261) (lf 102264782405656)) (node (lf 50031738724379) (lf 4501284810151336230938) (lf 8255299691) (lf 50031738724379)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 549504032302579762) (lf 123705863954589)) (node (lf 1400875) (lf 1062970472298815628) (lf 3195157) (lf 1400875)))) (node (node (node (lf 2483200005) (lf 3984766962290204688396) (lf 5570600981) (lf 3244331)) (node (lf 10537345173) (lf 3959840803) (lf 140202699579551) (lf 123156577386536)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 62129856929895) (lf 8117414155484147122316)) (node (lf 3422871587) (lf 141300197744801) (lf 7315628093) (lf 3422871587))) (node (node (lf 112710479126669) (lf 11879702699) (lf 15034163414) (lf 3195211)) (node (lf 118209782161559) (lf 855785096552431766) (lf 6913024035) (lf 123157516910646)) (node (lf 12819112095) (lf 69823350956079) (lf 140203773485287) (lf 12819112095)) (node (lf 10847144907794660253730) (lf 5436399685) (lf 1153061708313116862) (lf 10847144907794660253730))) (node (node (lf 5435957257) (lf 62125695672361) (lf 761947) (lf 3211631)) (node (lf 119307817394327) (lf 12416639145) (lf 62129454243881) (lf 1753174)) (node (lf 35736342732817) (lf 106115691372719) (lf 1153054011731607728) (lf 35736342732817)) (node (lf 26940786663433) (lf 15705260236) (lf 3285391) (lf 26940786663433))) (node (node (lf 1812127763) (lf 97318390276241) (lf 123160135041180) (lf 139648178307096)) (node (lf 102814874558611) (lf 105015911211163) (lf 16040960235) (lf 102814874558611)) (node (lf 88521223381137) (lf 35738356260921) (lf 974903) (lf 88521223381137)) (node (lf 10994736874783114616866) (lf 53331750395921) (lf 3326231) (lf 10994736874783114616866)))) (node (node (node (lf 22541129293829) (lf 1062952877763674252) (lf 5503483924) (lf 3309873)) (node (lf 47830433718291) (lf 1515669) (lf 53332690051105) (lf 139649252048936)) (node (lf 2214846487) (lf 12953559213) (lf 69826572574767) (lf 2214846487)) (node (lf 11476983971) (lf 9445602264933595545776) (lf 67077457805372) (lf 11476983971))) (node (node (lf 112161730035853) (lf 11745452199) (lf 6241869907) (lf 3342667)) (node (lf 963857191877664914) (lf 104465886920854) (lf 61029808365639) (lf 139650191573046)) (node (lf 12819095703) (lf 69823216705591) (lf 62129856946225) (lf 12819095703)) (node (lf 100616656707747) (lf 7046995977) (lf 141304358772929) (lf 100616656707747))) (node (node (lf 2951695242168969035784) (lf 62126769446953) (lf 794717) (lf 3342703)) (node (lf 119309428007061) (lf 12953526441) (lf 7584161833) (lf 139653010145376)) (node (lf 53328528744465) (lf 140200686117023) (lf 974931) (lf 53328528744465)) (node (lf 3837174991453258285064) (lf 7315497029) (lf 3178765) (lf 3837174991453258285064))) (node (node (lf 10403111059) (lf 132503030833297) (lf 69825498701911) (lf 102265050841116)) (node (lf 981871590655615122) (lf 103366643761306) (lf 1941613) (lf 981871590655615122)) (node (lf 123705863938193) (lf 35738356162593) (lf 7986798679) (lf 123705863938193)) (node (lf 102816082649251) (lf 12396716473473078755344) (lf 3326235) (lf 102816082649251))))) (node (node (node (node (lf 141839281831940) (lf 33538393350181) (lf 712787) (lf 3178789)) (node (lf 15944596496389) (lf 8855301943827497320616) (lf 69825364418591) (lf 126454307012636)) (node (lf 51131384602653) (lf 35738221912093) (lf 7315497005) (lf 51131384602653)) (node (lf 8265006124671624773776) (lf 292768064398032928) (lf 1007707) (lf 8265006124671624773776))) (node (node (lf 92919001391241) (lf 4228259887) (lf 531476438915366934) (lf 3277119)) (node (lf 10256632915856673923090) (lf 2287648496959042666518) (lf 123710025212113) (lf 1409068)) (node (lf 6375596059) (lf 35738356244535) (lf 13503584177088541573166) (lf 6375596059)) (node (lf 1368103) (lf 630853) (lf 572024230805094462) (lf 1368103))) (node (node (lf 1433745) (lf 26941189365801) (lf 14967087323) (lf 3342687)) (node (lf 18143619751945) (lf 3825655849) (lf 4353927054535982366758) (lf 117660629778496)) (node (lf 53328528793629) (lf 96111964126363120197550110) (lf 508967238012370992) (lf 53328528793629)) (node (lf 127005875298467) (lf 57179973910536) (lf 141303352131776) (lf 127005875298467))) (node (node (lf 11879456905) (lf 97318524526761) (lf 761885) (lf 92369177608216)) (node (lf 7969822190145161560200) (lf 34638710399003) (lf 7315742819) (lf 139654083887216)) (node (lf 87046201075363972919820304) (lf 140200551866527) (lf 811091) (lf 87046201075363972919820304)) (node (lf 101166882300070) (lf 15906611405) (lf 3260687) (lf 101166882300070)))) (node (node (node (lf 2483101701) (lf 59926403915789) (lf 5839151123) (lf 3211559)) (node (lf 86321931657363) (lf 3959873587) (lf 140202833862871) (lf 100066832859176)) (node (lf 6936696433977169445004) (lf 11658630518499585654812) (lf 131957302051020) (lf 6936696433977169445004)) (node (lf 3422855203) (lf 106115691389089) (lf 8523833403) (lf 3422855203))) (node (node (lf 1155085) (lf 4228243495) (lf 118761685827734) (lf 3227975)) (node (lf 118207768879251) (lf 4353710855362368028694) (lf 9445746397716005126304) (lf 102266795671606)) (node (lf 3468267126628559306774) (lf 35738356211759) (lf 140203907735783) (lf 3468267126628559306774)) (node (lf 56628540153895) (lf 179227241136199) (lf 140754603065566) (lf 56628540153895))) (node (node (lf 1140957193) (lf 62126769446959) (lf 6510321755) (lf 3195245)) (node (lf 252219172996694024) (lf 4362543129) (lf 130857387475110) (lf 131954281152576)) (node (lf 18143888220177) (lf 106115691405487) (lf 132507057660081) (lf 18143888220177)) (node (lf 1035927981531660455) (lf 1794253) (lf 3219847) (lf 1035927981531660455))) (node (node (lf 7674638256168252833928) (lf 132503030849705) (lf 123160135155916) (lf 105563317338136)) (node (lf 10404368998033204142098) (lf 4501284810151336165402) (lf 7449960491) (lf 10404368998033204142098)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 1040503) (lf 106113677910169)) (node (lf 32438613270563) (lf 1712209) (lf 3211543) (lf 32438613270563)))) (node (node (node (lf 4630683653) (lf 846773498580123788) (lf 6241689621) (lf 3309867)) (node (lf 85772108734610) (lf 3959840787) (lf 1144037465621479582) (lf 1376296)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 69826572574827) (lf 8117414157133615890572)) (node (lf 6644097059) (lf 141300197728441) (lf 8188166236) (lf 6644097059))) (node (node (lf 112711552868493) (lf 11879702695) (lf 14564376728) (lf 3244363)) (node (lf 100615985488019) (lf 104465954168998) (lf 7181459491) (lf 1490998)) (node (lf 10671579287) (lf 69823350956063) (lf 1080995317913796782) (lf 10671579287)) (node (lf 10847144912193109426215) (lf 4765294601) (lf 140203706269886) (lf 10847144912193109426215))) (node (node (lf 3288604689) (lf 35737416605713) (lf 6241869853) (lf 3244399)) (node (lf 119307280507017) (lf 12416639129) (lf 860263) (lf 139652339056726)) (node (lf 53328528777233) (lf 106115691372703) (lf 1153054011597390000) (lf 53328528777233)) (node (lf 26940786647049) (lf 1679437) (lf 3293443) (lf 26940786647049))) (node (node (lf 3025491222364862709779) (lf 132503030833321) (lf 1826911) (lf 92369446043676)) (node (lf 120409073885339) (lf 104466222637226) (lf 15906726059) (lf 120409073885339)) (node (lf 106113677893785) (lf 35738356260913) (lf 8523800679) (lf 106113677893785)) (node (lf 102816082665643) (lf 7584096337) (lf 3195163) (lf 102816082665643)))) (node (node (node (lf 22541666164741) (lf 1062952877965025420) (lf 6174572564) (lf 3195187)) (node (lf 30238650343447) (lf 12617973908) (lf 53332622934096) (lf 100067101294636)) (node (lf 4228128799) (lf 12953559197) (lf 69826438324327) (lf 4228128799)) (node (lf 11409866915) (lf 9445602264933595545760) (lf 7248511036) (lf 11409866915))) (node (node (lf 253969) (lf 12819226795) (lf 6241869851) (lf 3178833)) (node (lf 1253401) (lf 1515577) (lf 61029808136231) (lf 117660227125306)) (node (lf 14966841503) (lf 69823216705583) (lf 62129856716849) (lf 14966841503)) (node (lf 127004935774371) (lf 7047094281) (lf 141303419248833) (lf 127004935774371))) (node (node (lf 9731940489) (lf 62125695639569) (lf 6510321693) (lf 3252619)) (node (lf 101715631349897) (lf 12953526425) (lf 7584161833) (lf 1884262)) (node (lf 53330676293657) (lf 105015911309487) (lf 974899) (lf 53330676293657)) (node (lf 3837174995301750325256) (lf 7315628109) (lf 3326221) (lf 3837174995301750325256))) (node (node (lf 84672462880915) (lf 106114751733905) (lf 53332690001951) (lf 105563585773596)) (node (lf 981886983952621714) (lf 1548349) (lf 7584194667) (lf 981886983952621714)) (node (lf 123708011454621) (lf 35738221944865) (lf 7986798647) (lf 123708011454621)) (node (lf 1053937981860438178) (lf 123709085556881) (lf 3178785) (lf 1053937981860438178))))) (node (node (node (node (lf 1335443) (lf 59926672416805) (lf 745555) (lf 3309861)) (node (lf 1946361877) (lf 8855234388183685070992) (lf 12913153249393756520478) (lf 131951865233436)) (node (lf 3394345040695296950284) (lf 4362575917) (lf 13429734148749316948012) (lf 3394345040695296950284)) (node (lf 1335331) (lf 292766964886405152) (lf 1007675) (lf 1335331))) (node (node (lf 10201727113) (lf 7449485359) (lf 531472590289027094) (lf 3309887)) (node (lf 10256777031044749778962) (lf 4353710855362368127014) (lf 123709890961617) (lf 126455380754476)) (node (lf 4228112407) (lf 35738356244527) (lf 13503584176538450182190) (lf 4228112407)) (node (lf 25841275035683) (lf 565253) (lf 572024230804963390) (lf 25841275035683))) (node (node (lf 1433759) (lf 35737416622125) (lf 14832853147) (lf 3228003)) (node (lf 144128933447761928) (lf 3825655833) (lf 15973802182) (lf 123158187999296)) (node (lf 35736342749209) (lf 96114251527134608588390430) (lf 508966138500743216) (lf 35736342749209)) (node (lf 127005875364007) (lf 745549) (lf 3162371) (lf 127005875364007))) (node (node (lf 11879587985) (lf 106114751783085) (lf 6241755165) (lf 94568200896536)) (node (lf 1269787) (lf 33539064487979) (lf 7315742763) (lf 1269787)) (node (lf 88521357631641) (lf 140200551833775) (lf 811059) (lf 88521357631641)) (node (lf 101166412513416) (lf 14832738445) (lf 3293455) (lf 101166412513416)))) (node (node (node (lf 1409392645) (lf 2213825486369090469900) (lf 6241804357) (lf 3227943)) (node (lf 10268876947) (lf 3691405347) (lf 123710025162911) (lf 102265856147496)) (node (lf 8117414157133615939732) (lf 12953559227) (lf 130307833036972) (lf 8117414157133615939732)) (node (lf 6644080675) (lf 141300197744825) (lf 8255266875) (lf 6644080675))) (node (node (lf 9887797112474236461060) (lf 7449468967) (lf 122060220711062) (lf 3342663)) (node (lf 100615985504407) (lf 105015777091751) (lf 9445746396616225063072) (lf 105565330604086)) (node (lf 10805829787) (lf 35738356211743) (lf 132507192058031) (lf 10805829787)) (node (lf 56628540137507) (lf 1753287) (lf 140754603065534) (lf 56628540137507))) (node (node (lf 2214731785) (lf 35737416605737) (lf 6510321755) (lf 3244397)) (node (lf 252219172996677640) (lf 3825541145) (lf 7584161895) (lf 139650862661696)) (node (lf 35736342732825) (lf 106115691405471) (lf 1153054011731837104) (lf 35736342732825)) (node (lf 1384489) (lf 1925325) (lf 3227907) (lf 1384489))) (node (node (lf 1543675923) (lf 132504104607919) (lf 123160135155868) (lf 1245208)) (node (lf 10404369013426501148690) (lf 4501275802401721630746) (lf 7181459499) (lf 10404369013426501148690)) (node (lf 123705863954585) (lf 9371806279240076607646) (lf 974951) (lf 123705863954585)) (node (lf 32438747488291) (lf 6510223437) (lf 3227927) (lf 32438747488291)))) (node (node (node (lf 4630814725) (lf 1062952877965025450) (lf 6174687300) (lf 3178801)) (node (lf 1237015) (lf 11289668611578869858322) (lf 1843297) (lf 126455112319016)) (node (lf 1302559) (lf 12685107357) (lf 62129856929839) (lf 1302559)) (node (lf 6644129827) (lf 141300197728433) (lf 8188166204) (lf 6644129827))) (node (node (lf 112711552966797) (lf 12819243183) (lf 1794139) (lf 3260747)) (node (lf 118209782145171) (lf 104465954168982) (lf 1594332549051342882) (lf 126456051843126)) (node (lf 12819095707) (lf 34638576148527) (lf 1974385) (lf 12819095707)) (node (lf 10847144912193109418018) (lf 5436399625) (lf 141304358904033) (lf 10847144912193109418018))) (node (node (lf 5436088337) (lf 62126769446957) (lf 6241869853) (lf 3285391)) (node (lf 119309428007063) (lf 106115288719513) (lf 7047274537) (lf 1835104)) (node (lf 53330676293661) (lf 140200686117047) (lf 1007735) (lf 53330676293661)) (node (lf 2066251531580122365960) (lf 6241787981) (lf 3326211) (lf 2066251531580122365960))) (node (node (lf 10134659219) (lf 106114751766673) (lf 53332690034775) (lf 94568469331996)) (node (lf 102815008776339) (lf 104466222637210) (lf 16040943787) (lf 102815008776339)) (node (lf 123705863938201) (lf 35738356260897) (lf 8523800663) (lf 123705863938201)) (node (lf 102815948431523) (lf 6510223377) (lf 3244315) (lf 102815948431523)))) (node (node (node (lf 1677795333) (lf 1433647) (lf 1761367) (lf 3195197)) (node (lf 47832447000599) (lf 1499191) (lf 53332622934048) (lf 102266124582956)) (node (lf 6375612447) (lf 106115557073053) (lf 69826438324271) (lf 6375612447)) (node (lf 24741763391523) (lf 9445602264933595480224) (lf 2089087) (lf 24741763391523))) (node (node (lf 385041) (lf 16040452267) (lf 6376087579) (lf 3211615)) (node (lf 18143619768341) (lf 35737953558569) (lf 4353927054535982596166) (lf 123157785346106)) (node (lf 1318945) (lf 69823216705567) (lf 62129722499121) (lf 1318945)) (node (lf 100617059377319) (lf 43985163288584) (lf 141304291786976) (lf 100617059377319))) (node (node (lf 10805715085) (lf 62126769446929) (lf 6510321741) (lf 3187075)) (node (lf 6789122479188201341064) (lf 12416524441) (lf 860201) (lf 1966192)) (node (lf 53330676293649) (lf 105015911309471) (lf 1007715) (lf 53330676293649)) (node (lf 3837174995301750308872) (lf 7315496973) (lf 3162383) (lf 3837174995301750308872))) (node (node (lf 1220629) (lf 132504104607913) (lf 69825498701855) (lf 117658213859356)) (node (lf 1286173) (lf 4362575931) (lf 7315742765) (lf 1286173)) (node (lf 106113677861009) (lf 292768064666533936) (lf 7986667575) (lf 106113677861009)) (node (lf 1417261) (lf 132505178579089) (lf 3211553) (lf 1417261))))) (node (node (node (node (lf 1327250) (lf 59927477755949) (lf 679955) (lf 3326245)) (node (lf 1677893637) (lf 8855301943827497287824) (lf 12913288357932669026334) (lf 139648446742556)) (node (lf 121506572230805) (lf 4362575901) (lf 132507057873069) (lf 121506572230805)) (node (lf 2617548835) (lf 106115691421881) (lf 8523833451) (lf 2617548835))) (node (node (lf 11275468937) (lf 4228243499) (lf 999917878962077846) (lf 3350935)) (node (lf 10256777044239291965458) (lf 4353710855362368126998) (lf 123709890896033) (lf 131952938975276)) (node (lf 6375596055) (lf 35738356244511) (lf 132507192090855) (lf 6375596055)) (node (lf 30239321546787) (lf 1630279) (lf 572024230268092478) (lf 30239321546787))) (node (node (lf 11678236816) (lf 35737416622121) (lf 14967070875) (lf 3309923)) (node (lf 252219172996694036) (lf 35737953443865) (lf 15973802150) (lf 1572928)) (node (lf 53328528793625) (lf 96114251522628260181950494) (lf 141303419363565) (lf 53328528793625)) (node (lf 819750800968704162) (lf 876635) (lf 3187075) (lf 819750800968704162))) (node (node (lf 14027071633) (lf 132503030849709) (lf 123709890977949) (lf 100065759117336)) (node (lf 32437539397651) (lf 4501284810151336230954) (lf 7449960547) (lf 32437539397651)) (node (lf 106113677910173) (lf 140200551833759) (lf 679987) (lf 106113677910173)) (node (lf 828759099802173576) (lf 15906480269) (lf 3326223) (lf 828759099802173576)))) (node (node (node (lf 2483134469) (lf 3984766962290204688420) (lf 6241804309) (lf 3309863)) (node (lf 10537312403) (lf 3691405331) (lf 140202833862815) (lf 105564391079976)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 1957999) (lf 8117414157133615939724)) (node (lf 2886000675) (lf 141300197744817) (lf 8255135803) (lf 2886000675))) (node (node (lf 95118293082253) (lf 7449600047) (lf 123709622509721) (lf 3162443)) (node (lf 118208171548823) (lf 105015642742935) (lf 7181492323) (lf 117659958689846)) (node (lf 10805829783) (lf 69823350956087) (lf 140203907735727) (lf 10805829783)) (node (lf 56628540203047) (lf 1884359) (lf 140754602934462) (lf 56628540203047))) (node (node (lf 3288473609) (lf 26941055115281) (lf 53332555816989) (lf 3309933)) (node (lf 84122774184073) (lf 12953526455) (lf 7584161895) (lf 123159664394326)) (node (lf 53328528777241) (lf 140200686117051) (lf 9445818464107209818288) (lf 53328528777241)) (node (lf 22542605918217) (lf 1925339) (lf 3252619) (lf 22542605918217))) (node (node (lf 5570207763) (lf 106114751766697) (lf 121510666272924) (lf 131951596797976)) (node (lf 102815008792731) (lf 4501284809600976371738) (lf 4501501009324950700074) (lf 102815008792731)) (node (lf 123708011454623) (lf 1581121) (lf 974935) (lf 123708011454623)) (node (lf 58827831861283) (lf 62128917192781) (lf 3277079) (lf 58827831861283)))) (node (node (node (lf 1122313) (lf 8707709976289488486540) (lf 6174687252) (lf 3211569)) (node (lf 30238247673875) (lf 1548473) (lf 53332690051153) (lf 131952670539816)) (node (lf 2214846491) (lf 103916399599773) (lf 69826572574823) (lf 2214846491)) (node (lf 3615787041520735256611) (lf 7121298999747529801888) (lf 8188035132) (lf 3615787041520735256611))) (node (node (lf 112161729937549) (lf 16040468655) (lf 6376104027) (lf 3293515)) (node (lf 118209782210711) (lf 101167352037526) (lf 1892455) (lf 131953610063926)) (node (lf 14966579355) (lf 34638576148511) (lf 62129856946257) (lf 14966579355)) (node (lf 96218610196643) (lf 5436383241) (lf 141304358904001) (lf 96218610196643))) (node (node (lf 5436219409) (lf 35737416572945) (lf 6510321741) (lf 3309935)) (node (lf 88520954912905) (lf 101717107875993) (lf 7047274537) (lf 126458870415456)) (node (lf 35736342700049) (lf 140200686117039) (lf 974947) (lf 35736342700049)) (node (lf 3837174995301750325284) (lf 7315529805) (lf 3350935) (lf 3837174995301750325284))) (node (node (lf 10403094675) (lf 132504104607917) (lf 69825498701915) (lf 100066027552796)) (node (lf 120409073868947) (lf 855787295844155546) (lf 130857723322538) (lf 120409073868947)) (node (lf 106113677893777) (lf 35738356228129) (lf 8523800631) (lf 106113677893777)) (node (lf 129205167038635) (lf 62128917192721) (lf 3277083) (lf 129205167038635)))) (node (node (node (lf 22541666230281) (lf 3288719403) (lf 52232641372183) (lf 3162431)) (node (lf 47832446984211) (lf 34638307680279) (lf 53332622835744) (lf 117659287601196)) (node (lf 2080595991) (lf 12684992669) (lf 69826438291503) (lf 2080595991)) (node (lf 24741763391493) (lf 9445602264933327044768) (lf 69826438225983) (lf 24741763391493))) (node (node (lf 148437157003280) (lf 12819226791) (lf 6107586587) (lf 3277151)) (node (lf 13745439023113) (lf 4362543159) (lf 4353927054535982596134) (lf 1523770)) (node (lf 18144022470681) (lf 69823216672815) (lf 508967238281003088) (lf 18144022470681)) (node (lf 127005875314855) (lf 57179302821896) (lf 141304291786944) (lf 127005875314855))) (node (node (lf 14026940557) (lf 91882494582086001678942224) (lf 6510321693) (lf 3219847)) (node (lf 7969822190145161576596) (lf 864792845495894168) (lf 1925227) (lf 2080894)) (node (lf 87045020344130017658339344) (lf 140200551866551) (lf 1007699) (lf 87045020344130017658339344)) (node (lf 101716168335497) (lf 14832771277) (lf 3211535) (lf 101716168335497))) (node (node (lf 15944596496403) (lf 132503030800529) (lf 69825364451415) (lf 123155772080156)) (node (lf 51129505521691) (lf 4094124077) (lf 7584194637) (lf 51129505521691)) (node (lf 123708011454617) (lf 292768064666533920) (lf 1040507) (lf 123708011454617)) (node (lf 59926672416811) (lf 132506252353681) (lf 3277089) (lf 59926672416811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb42118567054d 0x11a050c0a108f6 0x18520b4c17902d2 0xfc12f85dd0cba) (w 0x1752372c0530c2b 0x1652373c0030bae 0x196c31946e98b0a 0x1bae00183c90b9a)) (q (w 0xc2e6c5cf0b99 0x172432f85de8b9f 0xe62376c003007e 0xffc25546ef85b2) (w 0x1bce0ad837e8de3 0x127237ac2410aa5 0x175c2f346f788be 0x179e31685d7807e))) (q (q (w 0xaa237cc02f0435 0x1bee2bd84bf0aca 0x165a37ec463082d 0x6ac25f46ff88c6) (w 0x13260df84c88e03 0xe0a381c14d0709 0x55424e4705858e 0x4e405c470788b6)) (q (w 0x18c2384c2b3056e 0xfc1e485df0cbe 0x1c3619c85a48e17 0x1a3e16d82dd0d1d) (w 0x1c3e13782d903c1 0x106a2f9c65f0be5 0x100c20c471188b6 0x9a613480468e27)))) (q (q (q (w 0x8d438ac131008d 0x1c5e0dc82b0846b 0xada1a6c34d008d 0x157c2cb47198372) (w 0x1c7629780468e37 0x11a38fc1bf03c9 0x7d410a47218476 0x1c960de80468e47)) (q (w 0x1282393c3490569 0xd64023472988b2 0x98c023472b86ae 0xbe4098872084c7) (w 0x1cb6096872185ea 0xd32397c4790b49 0x7d417c434d8696 0x1cce19c86cc8e63))) (q (q (w 0x11a39ac48b0b5d 0xbba39bc36106c6 0xafc1c244ed89da 0x1cee18286a08e73) (w 0xbd239ec35b05e5 0x18c41e4473f8626 0x1cf60f9873c8e83 0x11c077835d05e9)) (q (w 0x165a39ec73d0e87 0xce415347458ac2 0xbc39e47478aee 0x156c2b085a48e93) (w 0x16a42aa85a68e97 0x16a620184228b4f 0x4de09b84470925 0x111e027804d0705))))) (q (q (q (q (w 0xf22249c57f0b29 0x11a2e3c5c70c5e 0x11a11bc065046e 0x11a317c28104da) (w 0xcbc1be426b84d6 0x2be05784288e9b 0x13142d5848b0759 0x194023474f8a56)) (q (w 0x178c32a86228ea3 0x1d5601f83470ea7 0x1d5e03b844501f1 0x1d660d584d703b1) (w 0xa923adc5010dd1 0xf023aec57b0356 0x3223afc4db07e6 0x4cc07d47618042))) (q (q (w 0x6a419a82a48ec7 0x172c2ef803f0ecb 0x26c2b880030b92 0x86a2e5c28b012e) (w 0x174431a4767806a 0x67c0ee45d18792 0x1da60dc82b28c6b 0x1b822a9c27d0aa5)) (q (w 0x84066476b8ada 0x1dbe05882b48edb 0x31a3b1c0790ec5 0x100c20a477182b6) (w 0x1dd60a6837e8ee7 0x1ae2319c6330791 0xfcc25047778ae2 0x1dee19082b48ef3)))) (q (q (q (w 0x105a3bec2c90709 0x5541c2477f8806 0x1e0e0df82b28f03 0x11a2efc5df007d) (w 0xa9a3c2c27504ca 0x76a3c3c09d0afa 0x11cc21647898346 0x1e361f983c28f17)) (q (w 0x1e3e04d80970dd9 0x105a3c8c55f082d 0x12c4375479388b2 0xc6c14d4795895e) (w 0xad411f87148f2f 0x77c15c4715856e 0xf220efc6b9056a 0x5b401246398c72))) (q (q (w 0x36c14d416d80c2 0x18401282fb01ae 0x36e16c829a81af 0x165a3ccc16b0049) (w 0x1e762c2879b88be 0x923ccc0610f31 0xafc0ef402580c2 0xfb41fa870a83bf)) (q (w 0x128411185830b02 0x117c1c2837f0b2e 0x594343802703be 0x35c3cc86cd004a) (w 0x18409e816d0db2 0x96098812f022a 0x32206bc52b0989 0x17140014131812e)))))) (q (q (q (q (q (w 0x5c408941658cba 0x16920b6c73d0e92 0x7d40cd41df8afe 0x17160fa821287db) (w 0x165a3a4c4f503f5 0xf2c23647998afe 0x14ac263446d88e2 0x1512238c1a30dae)) (q (w 0xf3c23546d787e6 0x1e8628086dc8f3f 0x10523d1c4030849 0x1e9e2cb87a58abe) (w 0x9a23d4c02300d5 0x134c34a426984f6 0x16e43a7469589ba 0xd4c1a880468e9f))) (q (q (w 0x1dae2b5876a8f57 0xad415980ad0e49 0x1eb604a82a88e4b 0x1cac02382650739) (w 0x11be07e846e8f5f 0x1b023d8c3210739 0x1ece19081df069a 0x1aea3dac5090a9d)) (q (w 0x1af635e86c108f2 0x150a360c56b0eed 0x13023bbc3f704b6 0x19542f1441f883e) (w 0x178e3a9803e8983 0x17ea32ac09501bd 0x57c2fdc5dd0cba 0xec4210415f807e)))) (q (q (q (w 0x17ec01f47538936 0x120c23f870a8bf7 0xf7c1f1854e8f6f 0x1ee62bf859287bf) (w 0xbca3ddc5290b59 0x1efe18b87bd83ee 0xad23e0c0b1084d 0x197c32840b7816e)) (q (w 0x18c61e485210c62 0x3ac00185cd0be9 0x1f0e0fa82f28b9b 0x12d42ea86270c91) (w 0x3ac17645d58006 0x9e413380468f8b 0x1f1e05a82b484cf 0x164a11ac0650469))) (q (q (w 0x96c38547c988b2 0x14fe29f85450a26 0x7623e5c4d90db9 0x172400147cd8356) (w 0xd0e2f183428b93 0x108a260c4c1007d 0x165a2f1c403013a 0x41c3ab47cf8f22)) (q (w 0x1d2611e8748820f 0x1d1a3abc35f0b65 0xc143ad47478516 0x1d8616687608eb7) (w 0x1c92050c57d0141 0xc5c0b6472585ae 0x172e16285ca82db 0xfa001c5d30005))))) (q (q (q (q (w 0x177401f45d38bc2 0xfe2f2803e8bbb 0xf2214ac61b0529 0x192425a43c98c6e) (w 0x179632284b48bc3 0x182225ac6470969 0x197430f46098cba 0x177632e85dc8c37)) (q (w 0x18722f4c65f0bd1 0x197c325461d8cbe 0x172632f85c88c3f 0xa5231bc65f0e81) (w 0x196c31542958cbe 0x17b632d85ec8c57 0x1792306c65b0c19 0x190400145e58cb6))) (q (q (w 0xfe320803e8007 0x176a1e4c6410791 0x189c2f845db8c4e 0x17e631385f88be3) (w 0x181a300c6270c01 0x15f42f146078c4e 0x178e18b873c8afb 0xbda313c50707a1)) (q (w 0x9d41a6804701de 0xbca320c30f04ca 0xd7417b464586be 0x70c00342f781de) (w 0xe3c10b435d8ed6 0xf42323c30f05e2 0x16ec1ce46498f7a 0x175c321464b84ee)))) (q (q (q (w 0x47421b848500a6 0x77c1bf837d0b2e 0xc5c37c465b8afe 0x197e27d870a8cbb) (w 0x16d4256473d8496 0xbc109474187fe 0x15dc152476b862e 0xa1602082848f7b)) (q (w 0x7622f3c5e70755 0x76a3e8c1a7033a 0x1f4e3c781a90486 0x106a3eac2510a89) (w 0x69c3c747d7874a 0x843af47d98352 0x1d1c3ec82a48ebf 0xce42bb828b0582))) (q (q (w 0x43c04780fa8fb7 0x184c0f840fb8226 0x1f7e27587dd8006 0x14823f0c3ef0e15) (w 0xa6a3f1c03f0cae 0x101c20b47e580fa 0x101c04b80728fcf 0x31c00f878e80e7)) (q (w 0x7723f4c2c1019a 0x3323f5c02109b6 0x1c2a3f6c01f02b2 0xbba3f7c47708fa) (w 0x1fce0f887f181d6 0x1fd62b985170b45 0x18da397c5750e5d 0xfac25547f78a26))))))) (q (q (q (q (q (q (w 0x1fee194837c8ff3 0x1ff622584570c71 0x1ffe0ad814d0cfd 0x200619883330ba5) (w 0xe841cd83530f09 0xcf619e85a49007 0x2016202844b082d 0x168a26dc4db0dad)) (q (w 0xd4c31746d78642 0x201e28c85a286a7 0x1fda404c58b0676 0x1fde2a2854107de) (w 0x7c12d83f700b1 0x203603885cc9017 0x1692407c5fb02c5 0xcf2408c11b023a))) (q (q (w 0x203219ec58b024e 0x11dc220443d887a 0x202a406c4050896 0x10dc20b480b82b2) (w 0x49c0634813880a 0xcf40634815828a 0xdf219ec58b1022 0xdfa40bc247064a)) (q (w 0x121240cc145064e 0x1e1c2d2881b9026 0x110240ec58b0672 0x101407484531026) (w 0x1106081841681d3 0x182c31e881d0369 0xfbc22b849a88a7 0x6940c681d687df)))) (q (q (q (w 0x6c00a81dc834b 0x76c116854288af 0x207e124802107e6 0x15a2410c3d90835) (w 0x9641c144ed89da 0x6240c781d69047 0xc9c0a288228313 0x112c24e418f859a)) (q (w 0x177c28a8632904b 0x1a413c5c90b9e 0x2c0ed4829811e 0xfdc2ef400b83ae) (w 0x3323fbc5450fee 0x31a415c01f02ae 0x2fc0ed482d824a 0x20be0d3828d0552))) (q (q (w 0x20c61a0833f0bbd 0x16a2419c0950569 0x52c06645a98ade 0x93c0ee4835803e) (w 0x20e6017872a906f 0xa9a41dc07105d9 0x14542a0483d866e 0x172c0d482a8907f)) (q (w 0xa2c2b882cd0ba6 0xcf62b5833c8b97 0x61e0ee818703b5 0xbc07d48418b9e) (w 0x3ee2478489008e 0x83c10683dd0059 0x174a106c19d03d6 0xb3c1cd43dd82ae))))) (q (q (q (q (w 0x180c0d0484386aa 0xa943ec82a6908b 0x6740d381d6908f 0x18d600d86349093) (w 0x173a425c8490b9e 0xe742e98241105e 0xa2c4238321066a 0xe841a9839a909b)) (q (w 0x1bc2427c2cf06a7 0xc843d585a508e6 0x214e228870a90a3 0x16542cb84ff09f6) (w 0x63c1c28157102e 0xbf412c82cd0b0a 0x17f428a8636831f 0x1d8228ac163101e))) (q (q (w 0x15428a88558232 0x14fa28ac5450a82 0x2024408880f00aa 0x1b542dc86df0ad6) (w 0x164c22c845108c2 0x47c177453f8b0a 0xb343b64857824a 0x216e2dc86b890b3)) (q (w 0x96c2ef81f110ad 0x180c0d087eb0492 0x173c0b285c90c22 0x201440f870a90af) (w 0xaac42d86b0903f 0x46c08c80c903a2 0xb34124880f067a 0x1b042dc86b090b7)))) (q (q (q (w 0x216c28a485d8ae2 0x96c02a854490b7 0x164c228885b10bf 0x58a42dc85d0b0a) (w 0x115c42b485d90aa 0x7c12d80c9030e 0x18e4300885d10af 0x159c2028407059a)) (q (w 0x13ec2c8841b082e 0x161418082ff10b6 0x218627f859290b7 0x51c40f486388c2) (w 0x172a40fc7ed0eda 0xa2c42383370b9e 0x1ca22e5c2cd0ae2 0x20bc154853d017a))) (q (q (w 0x15c414585cb034e 0x202c3cb82cf0d66 0x20404381130056 0x13ec340881f00fa) (w 0x125422c85c30b26 0x161416688630a6a 0x1b1c29f8858905f 0x29c00f80c88a7f)) (q (w 0x202440885f10bae 0x101c36f829d0c72 0x16e442d8559080a 0x1b543b6877f082e) (w 0x1b1c29f84fb0b22 0xc042c282cd10c6 0x17c616786b28a7f 0xbba42dc3390f2e)))))) (q (q (q (q (q (w 0x1b9c1488569032a 0x216c2d185130c72 0x16e407286df0ad6 0x1b1c34086d5021a) (w 0x656417858510c6 0x16142c98451081e 0x2196043808100fa 0x1b9c2b3818905dd)) (q (w 0xb344318639032a 0x841e041898b0a 0x10b4433c3a7032b 0x10d423f87630da2) (w 0x14dc29c818908e6 0x15ac42d85a50b46 0x4342dc80e50dbe 0x13ec36386810daa))) (q (q (w 0x1f4040808710ca 0xbec180882f0a7e 0x159c22941898b0a 0x150c22b85170832) (w 0x7740ed80550342 0x7c12d80cd030e 0x15ac404833d0e16 0x18dc2dc86070dbe)) (q (w 0xb3436386d50c72 0x114e414867e886b 0x211c19b83350e15 0xba223fc01f0036) (w 0xc6433a453f823e 0x216c17445438636 0x16e407282910dbe 0x150c31c810d0dce)))) (q (q (q (w 0x21c36386810daa 0x114421a807d0102 0x140427d846308b2 0x218c0c485950b2e) (w 0x2dc3c241898b0a 0x144c2d140b7872e 0xefe01083be886b 0x181e0a3809b0195)) (q (w 0x6223b1c2cf0f2d 0xca42d14189831e 0x16d436f48098ad6 0x216e36e882f8daa) (w 0x18ec01083f90781 0xb9c19385dd0bce 0x20ac2ad856f0ada 0xc7c35043f9859a))) (q (q (w 0xc7c353463b8cfe 0xc7c34348658d0a 0x202442d48698d52 0xe12404c58509c2) (w 0x21b612b886b82ae 0x114440488190e16 0x16542cb845907b6 0xb342c282fd102e)) (q (w 0x21be407876c9013 0x14742d14871859a 0x15ac438833b8676 0x1db228ec2cd067a) (w 0x1804166833d02c6 0xa4c41d433d8c72 0x202640486c69077 0x1fc627585f30fe1))))) (q (q (q (q (w 0x21c636a85bb0db9 0x16142c9887388b2 0x9dc2f8839690eb 0xc8419c85f18d46) (w 0x16dc36f856b0b46 0x16ec36a48778dba 0x161427088768b77 0x21de43a82ff05f6)) (q (w 0x193e1e4864f0a09 0x105c20d840507b2 0x1b043b1868690f3 0xb8c0ef487b8ad6) (w 0xb8e2c28477101a 0x203601f861904c1 0x1f6c2f8838d0535 0x193c1eb84a102b2))) (q (q (w 0x16dc36f887b05c6 0x21e4043807d0dba 0xbfc180859110ee 0xbba3edc87505f6) (w 0x1f6c43848758672 0x21c619c85a28fb7 0x20243ed88730b2d 0xa2c3ae47db8b0a)) (q (w 0x6260c487da9013 0x1f6e00f825b030d 0x172430c8261030d 0x21d2439c5df007e) (w 0x62433648758516 0xb7c14d41898d7e 0x91c198837c90ef 0x21f622c87b890f3)))) (q (q (q (w 0x18dc41888070e15 0x21fe15081da900f 0x1b1a440c4590f31 0x16142ca888385fa) (w 0x63e0c786c6910b 0x1f162b384070f89 0x332443c4590da9 0x6c22b82eb06f2)) (q (w 0xa4414985cf01d6 0x17dc3e284190ad2 0xb341fc85d30982 0x3ac14882ec87f3) (w 0xfe404080870b9e 0x130427184e50bee 0x16442c2870b0ba6 0x1184228845908c6))) (q (q (w 0xb3443688171032 0x22143638591031e 0x21c10685ce831f 0x58c12188590102) (w 0x18042ed86330bae 0xa4c373420d8c72 0xbac174801b03d6 0x46408d81170192)) (q (w 0xbae31c82cd10b2 0x7ac176812105cd 0x20404385cf0522 0x165a090c63305d6) (w 0x63e2c2818f1106 0x14541248855101d 0xc041b7885910be 0x118422884590b2a)))))))) (q (q (q (q (q (q (q (w 0xd120f5c5850b26 0x15a4177856b0ae2 0x3ac14884b303de 0xfc2f985c90c4a) (w 0x92441f41ef8bbe 0xa2c19c884685d7 0x1ebc35986df10f6 0x44c01782cd0ec6)) (q (w 0x145619b884687f3 0xfe6340811507f1 0xdbc0f786018d46 0x7740b288448c4b) (w 0x96c40cc1870f5f 0xbac312883f803e 0x1f40408087081e 0xc0417f82fb03d6))) (q (q (w 0x16142c984510b2a 0x17f442e41eb859a 0x216431b885f05d7 0x114422c85950602) (w 0x21162c2859308c2 0xbba300c07d0c01 0x9240f68541045e 0x17dc300870b01d6)) (q (w 0x18e437382910ba2 0x21c31c86e70fb6 0xdbc0f588450102 0x165418082ff05f6) (w 0x16142c9846108a2 0x9dc37141eb859a 0xb3c42183a10d52 0xb341b7886e83db)))) (q (q (q (w 0x1ac43a786b48fb7 0x15c42b686c10d6e 0x1d3e14585148d6b 0xb343b081190ed9) (w 0xa2c04d883c8edb 0xa2c19a8846907b 0x192c378872a908b 0x19dc34d86b101f6)) (q (w 0x3ee0f686b90d6e 0x3ec325c28b0ec9 0x1ad43b687db043a 0xb341b7851d03da) (w 0x15ac0f686b48a3b 0x1c41a284ec8d6b 0x5941498407012e 0xd160d086030c36))) (q (q (w 0xdbc1a284570785 0x1ad416681dd030e 0xa4c2578568868b 0x180c3048165036a) (w 0xf0c20684570342 0xb340ed81dd030e 0x18f43f885a2881b 0xa2c40e82a1012e)) (q (w 0x76c35a8345081a 0x324066805500a6 0x147401e803b003e 0x3ea28ec2fb059a) (w 0x182610e833b108a 0x186e35a82cd0c4a 0x1b7407d83570be1 0x9043d846258dbe))))) (q (q (q (q (w 0x68407581dd09da 0x5942e786030bea 0x762259c5690966 0x183c28d81a1036a) (w 0x59400184ef0c06 0xa2c14882e50c4a 0xec00f84b30aca 0x103c35a861b007a)) (q (w 0x147403e8081010e 0x1c2a0dac2fb059a 0x1c2a172c0fb043a 0x1db4172828b0eca) (w 0xdbc19e86b5059a 0x29c15082ee85cb 0x3ac20c87130ace 0x7c40d0800108ae))) (q (q (w 0x14c0c381dd03b6 0x17ac30986050bee 0xf242e880c9019a 0xf401d801f0c6e) (w 0x1c2a172c2cd05ca 0xcf6422828b0a2a 0x1892259c2250c61 0x90423f839d0dae)) (q (w 0x6340eb81d90966 0xa442b487950326 0x103c35a86330b9e 0x6d41728081010e) (w 0x1164228846103d6 0x164c17d82ff0602 0x6d616685850b2a 0x7ae31b82eb10b1)))) (q (q (q (w 0x106208bc11705d1 0x7c40d087c508ae 0x7c12d818703ba 0x18142fb803d0076) (w 0xf242e881eb0c26 0x1644231845908a2 0x140427d836f0b0a 0x7aa0f8c2cd09fe)) (q (w 0x159c202840710ae 0x207c20b841b0602 0xb342c281f10b2e 0x13fc28084fb06de) (w 0x15b41d583be83e3 0x9240d242e58ade 0x1804148870b0ad2 0x150c31982cd0b9e))) (q (q (w 0x18dc31482e5034b 0x7c12d884085cb 0x104c207863305ca 0x20427f84fb08a2) (w 0x7c42808085010e 0x2132172c585059a 0x150c03e82cd07f2 0x1acc015880b0ae2)) (q (w 0x1a8c34087630226 0x2142a180870102 0x1aca015c07d0a02 0xbae2b8887b1086) (w 0x6921dfc54300fa 0x20404383bf0822 0x8406541a5810a 0x58c20cc0a70823)))))) (q (q (q (q (q (w 0x17ac1b78601067a 0x150c1df86370bfa 0x2040d28773059a 0xbaa0d2c085010e) (w 0xfe434d42eb8a86 0x9241d085df059e 0x180c0d087eb0482 0x150c16681650b92)) (q (w 0x63401081d882cb 0xa4614885690326 0xb3414885cb02c9 0x2040d2840505d6) (w 0x20fc03e8085010e 0x20404382e50056 0x13ec28084ff03e2 0x1bfa015c2cd0b0a))) (q (q (w 0x44a0b2c5850602 0x101c2b441a59072 0x1f12148c29303e3 0x18240f785df0be6) (w 0x7be2a1836f059a 0x3ec075828b05d9 0x17f410e833b0be6 0x6c0668163101e)) (q (w 0x150c166836f03de 0xd14438840c81f7 0x324066805500a6 0xa4407d803d003e) (w 0x193c27084e309ca 0xb342a186b50eda 0x67c41d85ce81f7 0x61c0ee80c90402)))) (q (q (q (w 0x21640f58053003e 0x3ec27e82cd0c66 0x164422c845108c2 0x5940da836f0b0a) (w 0x2114010887281f7 0x1b5c1cd41878e9e 0x20320f5c2cf03da 0x3240ec809b0442)) (q (w 0x61c00d8457002a 0xd1415085a2830f 0x33402a805303b6 0xec00f87ed0192) (w 0x7ac3598187007a 0x101c1ec864f09c2 0xbec17f8559080a 0x3ec2cb84170836))) (q (q (w 0xb340da836f0b0a 0x15a414586b281f7 0x61e27084e303d6 0x7be2a186b50c9e) (w 0x2102090c1210419 0x18cc090801f049e 0x103c0f784fd059a 0x164422c845108c2)) (q (w 0x2040b2836f0b0a 0x69434d4121810e 0x21320d2c6770be2 0x168c36f41ef8e9e) (w 0x8362f881a50642 0xa9417781a70b99 0x2064120839d0642 0x8340f7803b003e))))) (q (q (q (q (w 0x13940c381eb0ace 0x1f436e83c709c2 0x8940f5820c830f 0xdbc439884d1032) (w 0x564061807d0dba 0x2041eb84a1028e 0x6340ec41eb810e 0x15a42e7819303df)) (q (w 0x1b7c0d280210516 0x193420282e303da 0x1b740f585050c9e 0xbec17f818700fa) (w 0x59404080870b2e 0x214436a41938b0a 0x1b7414e81ed0be2 0x7ae28a884c834b))) (q (q (w 0x173c2fa86110fe5 0xe7419082a5034e 0xec00f88190482 0x10542b381eb007a) (w 0x21c040864f07b2 0x173c0d381ee8077 0x7ac282801f0c9a 0xa2c1e284050ad2)) (q (w 0x64c0d286b30076 0xbfc0438081030e 0x5942c2859705f6 0x4842cb82ff05d6) (w 0xac0b280fb00fa 0x16140c4818f036a 0x45c1bf402b859a 0x49c24e403b864e)))) (q (q (q (w 0xac336403d8232 0xe8413a872a8057 0xac35f40fb8736 0x45e01081da8057) (w 0x1f3a090c2750df1 0x1374015418788c6 0x62622c85968057 0x18e20c7c2ff0f31)) (q (w 0x175c28184fd08a2 0x69623187988327 0x6d619b83350ba5 0x7ae14583390eb9) (w 0x1e4c21180bd0939 0x1164201857508f2 0x7be273856883db 0x8361fb81590e51))) (q (q (w 0x3ea149c2590e05 0x11442cb40fb8632 0x3ac2fc863885c7 0xb9617382e909ca) (w 0xe82175c2e900e2 0xe7219ac2770632 0x1eea19dc277063a 0x1ed219ec5b506be)) (q (w 0x17221a2c27907fa 0xada1dfc28d051e 0x15842d143c585a6 0x6c04180cc87f3) (w 0x9ae13f826a87fb 0xbd213fc19903f5 0x8e413f440d81e2 0xcb40a4837e84ff))))))) (q (q (q (q (q (q (w 0x11fe0ad870488af 0x12f21fbc3f70fc1 0x25421344e78ac6 0x13b62c4870a884f) (w 0x1082277c74b0549 0x161c27645158806 0x14760df82b689db 0x14ec1fb85870b45)) (q (w 0x1fd42ae84bc8a87 0x15d61f9849e8ab3 0x1d522c8c30506f9 0x164a2e5c47908f6) (w 0x1b405145cd8aba 0x17c60d184c28147 0x1c2a2fac14f0ded 0x16522fbc5190a26))) (q (q (w 0x1cf438585fd8b02 0x13ec2fe46018496 0x8ac0a287548bfb 0x76c436838506fa) (w 0x95c0ae83848c0b 0x18460ae870a8c13 0xdf41c284570656 0x186e22686328c27)) (q (w 0x1134312c5830b2d 0xb0443f80ca8c9b 0x20404385c88d6b 0x1b5e1df85de8d73) (w 0x56c37cc4590939 0x1c160e780c88e07 0x1bb60d481a70dd9 0x1c4e22c871b0f25)))) (q (q (q (w 0x1c6e2c084fd0b29 0x12fa39ec2730a99 0x12fe3ae81ab0aca 0x1d3e24585b50b55) (w 0x43408583e5006d 0xf960b38046806f 0x1d9a3b1c2dd0535 0x5dc1f2476584e6)) (q (w 0x15c09485d287cb 0x1d9e11184a1093a 0x38c070812f04d5 0x79e16b81bf03ce) (w 0x1db6071812f01c1 0x1d4a38fc2d70e3d 0x1154312447588ea 0x113c23b849c88ab))) (q (q (w 0x18963c88592889f 0x66a382c7050551 0x1d423c8c23b047e 0xcbc2d2412d825a) (w 0x34c38f47958ad6 0x1c7e2bf879a81a7 0x18e0f1806303c9 0x132a3dac1c3056d)) (q (w 0x12242d744cb8a4e 0x2e609980b88f77 0x2ce02380b30569 0x2ca3e2c31f0535) (w 0x11f42d240b38f56 0x1f3e2bb88310bbe 0x1f6e003808f0d01 0x168a37ec0850df9))))) (q (q (q (q (w 0x1f862b983310a3e 0x124a03cc0790171 0x117c25040b98a02 0x1fc61f987eb829e) (w 0x10b23f9c4f90a99 0x4e415948198276 0x3c4088481d856e 0x574250481f862e)) (q (w 0x2d4216483987ea 0x6f41ad82b2816b 0x20fe1a482b29077 0x133c1d484e70849) (w 0xa4e1638292899f 0x139e2eb8643090d 0x60a404c3231011 0x7dc17c4025804a))) (q (q (w 0x21060f982f28307 0x1b5e00f801b0dad 0x1cb2421c1990391 0xd74360472d8082) (w 0x48618e812086bb 0x20aa039c28f00e5 0xb1c43646c1858e 0xb8e2c182e29057)) (q (w 0x1e723b2c5090ec9 0x184012479d8602 0x189e2848626804b 0x3a2411c2c91045) (w 0x15ec25f40e98b1e 0x10262048474897f 0x212a23ac2c1108d 0xb04382458f8582)))) (q (q (q (w 0xb1e16386048e0b 0xa22300c25d0c01 0x1ca021c2830086 0x15dc40340738102) (w 0xa2601180dc8507 0x7dc283852709ed 0x149e3a5875c89ef 0xad20b0c5fb02c1)) (q (w 0x8ec1b445fb85aa 0x8ee40e82b30336 0x1b7c302c32f0d65 0x13042f780a6900f) (w 0x211e07982f4908b 0xe841cd82810e55 0x213601f86569097 0x564428c01f0195))) (q (q (w 0x169411785a090ab 0x215e2c28188845f 0x77a42ec4590835 0xa4035485f8642) (w 0x15441f0854c8053 0x168429b849a80d7 0x1fba1f0c58908ee 0x1464250849b02b2)) (q (w 0x2043f3454d8a6e 0xc5c07987308fcf 0xf361e6879e8e63 0x1b723cfc3390f79) (w 0x134634986db09a2 0x4d42f1879106d5 0xbc1a6873705f2 0x1cba39bc1f5062e)))))) (q (q (q (q (q (w 0x9c4131472f8afe 0x6ec1f642638b8a 0xc5c39b87c287db 0x1cdc32082128e6f) (w 0xa923dec31703ea 0x43a2abc5650aae 0x70c0cd410f87c6 0x15c4152456583ea)) (q (w 0xc840cd81a3057a 0x209a436c1f505e6 0x218c2a0811908a2 0xaac1c1800b0b26) (w 0x156c2b0828f0f96 0x614179832110da 0x13e41098241057a 0x66c0d183170432))) (q (q (w 0xa1c02486dd03ea 0x8640cd86270466 0x7d439b86b30426 0x1ef41f683170e62) (w 0x8cc14345658aca 0x1892143c2130336 0x11641e6811300fa 0x156c15143cd892a)) (q (w 0xf3436c42a38556 0xf5421b870a8557 0x1ee42d285191022 0xaae26f82ab0afe) (w 0x12ac23981df0dbd 0xe0c2a285410556 0x96400282c906ba 0xab42df829b020e)))) (q (q (q (w 0x1a402481cb0c8a 0x66c143879100ca 0xbe407783210426 0xdbc27c81f5062e) (w 0x98c3e1850709a2 0x1cdc0fa82f901de 0x159439883d1062e 0xa1e048829a820f)) (q (w 0x3bc13181070d25 0xc5c39b81f505f2 0x1cc41e885070dba 0xaae3de86c6820f) (w 0x84c32081070d8d 0x86439b81f5062e 0x41e18b81f50e6e 0x84c0cd82330395))) (q (q (w 0x72e18b81f50e6e 0x43a109c3170f85 0x72c131821901de 0x1cdc10985c5046a) (w 0x43e083831703ea 0x72e2bf87f50db5 0x1b7a109c4590c49 0x43c32286dd0396)) (q (w 0x85a0e5c31703ea 0x1f0a10bc2670a12 0xbdc10b81cb0642 0x7d439b8107021e) (w 0x15941554107862e 0x41c1f68693020e 0x43e22c859a820f 0x41c02380ef006d))))) (q (q (q (q (w 0x207441d8046806f 0x85e145879e8397 0x86614780970551 0x18dc12282530bbd) (w 0xaae129870a84c7 0x1e62156c1ab0545 0x110217bc45f0612 0xc1c14941018202)) (q (w 0xd7628085948527 0xa6a1e6c6ed0551 0xb6c3cb43d585b6 0x11942cd43ed8122) (w 0xdf2268c4ff0883 0x160c38544df84b2 0x171627f859a8ab7 0x12f2313c3a90841))) (q (q (w 0xb143c343b38766 0xafc191837c8c83 0xac619082b08c8b 0xe12398c1250195) (w 0x70c384473784b2 0x1e1e295874e8e13 0x7923cbc4e10965 0xc32b479f8372)) (q (w 0xcac125837c8007 0x5f40b580468f7b 0x209e2f383c0903b 0x1ea436c0ef008d) (w 0x14384486f81e2 0xb440df823a8e13 0xbae29f82ea8477 0xae229fc1710e29)))) (q (q (q (w 0xd6e3a181c506b6 0x14fa3a1c0a910dd 0xbec14d453f81a2 0x15fc183818890e7) (w 0x6fc06983c490f7 0xda4020802681a7 0x1060a4849c804f 0x9a1d2c3a50829)) (q (w 0xadc15a80dd038a 0x71623c8514804f 0x1a42bc2fd10ad 0x9e01380910e86) (w 0x77c35e82fd0311 0xc5414d46bd8afe 0x2c43da80268e87 0x10c4169853f0122))) (q (q (w 0x21fe0468006804f 0x21fc441c8731101 0xc1c0d2488585a6 0x2214444c67f034b) (w 0x2c416987b5004e 0x554183837e910b 0x1b6434c86870592 0x2c415a8321110a)) (q (w 0xe12442c02705a6 0x10c2445c2c9049a 0x11e42d44885910a 0x223644083070cfa) (w 0x1ed4447c87f0535 0xd0a448c2d30162 0x1bdc117814302a6 0x224436184790e5e))))))))) (q (q (q (q (q (q (q (q (w 0x117c3ce879905f6 0x9c33d829d0afe 0x34c44286c50d9a 0xbcc11c81c8804f) (w 0x9341be40d38572 0xae40cc82f28287 0x582069c0d302a7 0x184444541c9809a)) (q (w 0xdd424e43438e36 0x582442c1df0c23 0x22461be837f04ae 0x126c408805502bd) (w 0x2256117849d1127 0xbcc15982391085 0x220422c88848473 0x4ec17c8368912f))) (q (q (w 0x8fc421842d026e 0x2c41e282b5075e 0xa1c33e413785a6 0xb4c0138137060e) (w 0x1cba1b4c88105f6 0xb4c2d480950ef6 0x1e621b4c36908f2 0x1cbe013813705f6)) (q (w 0xbec19088790cb5 0x1b3c0588137056a 0x1a44164802705a6 0x1074218436986d2) (w 0x22521b4c3690d9f 0x100c080c49d0202 0x1cbc2cb86c308f2 0x1b1405d857f08b2)))) (q (q (q (w 0x934434436986d2 0xc841bf837d02aa 0x2c409b82b505f6 0x1b3436c82c905a6) (w 0x10c401383690d32 0xda612385ca826f 0x3740118819008d 0xad415b853f047e)) (q (w 0xade04880b105ae 0xad41d7878b10bd 0x10c409b82d7004e 0x14fc05884308a7f) (w 0x14c12281608a7f 0x225a2e5c37f06fa 0x2d4003472f88f2 0xadc343870708e6))) (q (q (w 0xb5c0588719075e 0x194429140b58db2 0x1b3405a8430856f 0x9e29f8027026e) (w 0x2d605883af0855 0x1aea09bc4771049 0x15c24f442b8652 0x37c03087148863)) (q (w 0x37e058806181c2 0x10ae397842b0d79 0x2d229fc2d31105 0x21ec33e4651896e) (w 0x9c32880910e5e 0x9c05a453f8a7e 0x1c7c33e4651896e 0x16a404a80608d7b))))) (q (q (q (q (w 0x1b0c23c80df0d86 0x14fc169802701be 0x19ec22d877e8ef7 0x1944361807d0122) (w 0x14fe36a853f0ef6 0x1cbc16987430cf9 0x1af2328c2d301be 0x1bda35ec0fd060e)) (q (w 0x19440aa86bd08f2 0x194601382d301be 0x10aa35ec2c90c11 0x194401382d301be) (w 0x100c3a987728857 0x2c43da80068ca3 0x1a0e43d86828def 0x2543a9c7b510fd))) (q (q (w 0x24434186f7111a 0x10ac29f82d3011a 0x2c43a980de8857 0x404440468385a6) (w 0x2ec201857f08b2 0x1b2434186c308f2 0x1b5429f80270856 0x10ae12c87fa8203)) (q (w 0x14fe04680a901c1 0x1a364c3ad0991 0xea421246f78152 0x1f123a9c0e1012a) (w 0x156a3bdc09105a6 0x165c38d81490a06 0x8ac44586bd0b36 0x9342c8830503b6)))) (q (q (q (w 0x1d4c00b877b0d52 0x2d436984590806 0xb4c36c82c90122 0x2d634c86e109aa) (w 0xdfa2adc0b10851 0xc1c35e878106d2 0x156c36983698f3a 0x1a1c0aa870708e6)) (q (w 0x1a64164829d016a 0xec425040b58db2 0x38c04a813d084a 0x8ac1a140e181c2) (w 0x9342c8830503b6 0x10243bd847b0d52 0x1dcc26e86510746 0x1c1a1d1c2c908b2))) (q (q (w 0xe8c343815506d2 0x1dcc03e80e1002e 0x1b4c20184590f26 0xb2416980b50d06) (w 0x1b34013829d0d32 0xaca05ac1010db2 0x11c0de81e1046a 0xb5c071876d02e2)) (q (w 0x17a42f540e18122 0x1b400980a30112 0x108420b8415024e 0x28e20183a9084a) (w 0xf14071c23b0ded 0x6f637081bf0396 0x116407080230146 0x3f404880df0da6)))))) (q (q (q (q (q (w 0x38616b829d0176 0xb5c29f879f000d 0x19520f0c0b5004e 0xea420b87a300fa) (w 0x11cc2ad86d30806 0x8c01281bd093a 0x1a1c0aa845b03c2 0x9c05a82d701c2)) (q (w 0x9608086cd0db2 0x9e26082570015 0x2942f585ef077e 0xa3c3a5851f08fa) (w 0x6ac3ae82ad097e 0x2ec26b86b3016b 0x1a4c0128807004a 0xca435540e18d8e))) (q (q (w 0xaec0704101865e 0x135419780b481c3 0x1b3c07086da816b 0xa9c036841681c3) (w 0x6f62e483bf080e 0x21bc0f0c2fd0d7d 0xc143514235800e 0xbf42b286be85af)) (q (w 0x35406c82d7046a 0x169c2c387e281ab 0x35444040d98f2a 0x9342c840d581c2) (w 0x8d6083800681c3 0x220206ac0d50d25 0x14c218436985f6 0x35606a86c68747)))) (q (q (q (w 0x17ac2f780270b91 0xa3c093851f014a 0x149c15684bf051a 0x9e19781ab0eba) (w 0x49e17d81430c75 0x149c1568557083d 0x5820a1c1ab09aa 0x35436a43b180aa)) (q (w 0x17b400080a481ab 0xf42ef85d3037a 0x218c2fb40019072 0x244441403d8afe) (w 0xf16055886e837b 0x1d0a0dec0d50379 0xb0c356441f8122 0x49c14d44318592))) (q (q (w 0xcbc06a80fd0122 0x943588691057a 0x168a06ac1bd0d8a 0x21ec34041278f4a) (w 0x22220dec6c701aa 0x3560de86c501aa 0x1282045c08b0789 0x22c11a41bd80a2)) (q (w 0xc14355869b0117 0x19dc357888105fa 0xe921e2c72f004a 0x177c15383bf0ace) (w 0x209a000c8390002 0x125c1c1825703a2 0x6a40d380010932 0xe9619781de8003))))) (q (q (q (q (w 0x415180950851 0x11f4239832f083a 0xe9420e80b509ba 0x10c41e280d50176) (w 0x22c3444001804a 0x220417e83050d1a 0x11e436840018002 0x1a0400083c5074a)) (q (w 0x186412f4001834a 0x22e02b803f0a86 0x89405ac3f90549 0x436340d58442) (w 0x1bec1d384268003 0xe960d584d50986 0x60e078818307a1 0xf163fa85610eb9))) (q (q (w 0x2921fcc13501f1 0x13b2213c403080e 0x169c2d2851907de 0x17dc27685a287df) (w 0x11ee17e869c8863 0x18c432c83f10bad 0x8b425d83f70a42 0x28421085a7093e)) (q (w 0x157c2c38589054a 0xafc19787950ac2 0xfe417c43f188f2 0x50c01343f785e6) (w 0x9e15e832f09aa 0xf12000c0010da9 0xdfa0a1c2bd065e 0x49a15ec1550606)))) (q (q (q (w 0x1304044822d0026 0x2942f585ef0bd2 0x8b4260401380da 0x157c21385a30bde) (w 0x1d8a009c013082e 0x15c25040898122 0x362052c15d0706 0x5741d4822d07de)) (q (w 0xfc405081c50b4e 0x22a050c32f08f2 0x89404540d98442 0x102045c3830942) (w 0x4c153404188fa 0x2842774013854a 0x1282050c32f08f2 0x554227838301b2))) (q (q (w 0x29402082a50026 0x29400982bd065e 0x4e19780a10082 0xa6c050c0910d01) (w 0xc1444040d985ba 0xb743f28416824f 0x2ec15f80130ace 0x19da009c45b039a)) (q (w 0x226356808910f6 0x4e044801301b1 0xbe43c8813506d5 0x1b1a044c1f50f86) (w 0xda400080250026 0x36628b85588027 0x14c112881102c1 0x244439874d06fe))))))) (q (q (q (q (q (q (w 0x69433f85a305ba 0xafc2bf832f0176 0x1b1401286b10002 0xf641a140018026) (w 0x115c2cd832b0b06 0xc1407081890f4e 0x1b7a009c2bf08b2 0x98c30940018002)) (q (w 0x57604887c4804b 0x1692012c4570049 0x7162c484770c22 0x8b62c484770b49) (w 0x332045c08b0b45 0x9e432e42638036 0x1c6c15542798bc6 0x12841db80cc857b))) (q (q (w 0x13fc2fb43438836 0xdae0ad877886d3 0xef41e184d30755 0xf160838828877b) (w 0x22a1f7c7c3000d 0xf5c250408b8082 0x56c3e484e10fde 0x168c23f824704ae)) (q (w 0xfc62bf84590b4a 0x22e2d284770115 0xfc41fcc57f08b2 0xc1437943f182b6) (w 0x433683f10837 0x20042f6841887e3 0x1aca20cc333065e 0x75404a81a30572)))) (q (q (q (w 0x1f9c20c801f10aa 0xc84440837303da 0x1a4c22c815b065e 0x8426e81dc83db) (w 0xfc40f6866c8573 0x1cf433741ed8002 0x714020850f06d2 0x1f2427c85a3014a)) (q (w 0x19942bf84591102 0x1040ad83f88083 0xa6a020c127039a 0xb441898661078a) (w 0x19943338669034a 0x159c0d98196838b 0xed435c8415097a 0x32c3b883b70776))) (q (q (w 0x177c2f6860d014e 0xcc4199832f1002 0x139441c87e702b6 0xf5c09b864f09c6) (w 0xdac2cf815b0942 0x22043e488850e5e 0x29e22c857f039a 0xda615a80950ee1)) (q (w 0xca419780a70389 0x17040f68041024e 0x433640418002 0x10602082cb014f) (w 0x1f6a093c08704c5 0x71634086a3020e 0x1062ce836f0081 0x29e1b7859d014d))))) (q (q (q (q (w 0x22434d41ed8596 0x20cc0634263800e 0x98a1dac3210202 0xed417a807706d2) (w 0xbec182829b00fa 0xdbc190832f0f32 0x1de0ad84590b3a 0x33404581d308fd)) (q (w 0x106c17d829b00fa 0x29c0ad80770de6 0x11642bf804103da 0x1dc43f388448083) (w 0xcbc22c872f0fda 0x40203bc3330662 0x1a020f6c68d05a2 0x215404a80d306b6))) (q (q (w 0x20439784190092 0x734190815b00ee 0xaec0e682df0d7e 0x220417d83070652) (w 0x16740008041014e 0x103411a407786de 0xb44339868904c7 0x1adc3b283d086b7)) (q (w 0x19dc1b581f701e6 0xbd41ad82df0d36 0xc8422c836f05e6 0xc1c03b81ed065e) (w 0xca444082fb060a 0x1041b7859d0002 0xf5c3f74001814e 0x29425084e1048e)))) (q (q (q (w 0x16943dc85a308fe 0xaec22c857f02b6 0x56c000841b0116 0x15fc02082bb014e) (w 0x1034003400188b2 0x600086d48083 0x1a03bc1570bbd 0xad43b4808b80ea)) (q (w 0x199c16486630536 0x29e15d8321065e 0x1a0f6c0a90569 0xacc1adc2f30332) (w 0x6e4346436983da 0xda400382b30592 0x223a1b5c2bb03da 0xdac080869b0112))) (q (q (w 0xaec2ce836f014e 0x22619783290642 0xc4c18a86ff0ce9 0x19e2053c57f06e2) (w 0x29c34e831f0dfe 0x2242bf83710652 0x20a41e780f88113 0x1d409981b904fe)) (q (w 0xacc17a82f30cc6 0xaec14d82c9056a 0xcbc33381fd0642 0x3b203ac3290cd2) (w 0x1982053c43f080e 0x22403a83150dfe 0xdc42bf83290cd2 0x15fc1b886fe80eb)))))) (q (q (q (q (q (w 0x1c5c06781e48113 0xc8404680070372 0x22434040cf8576 0x22619486bf062a) (w 0x19ca076c5010d09 0x1a3207cc68d062a 0xb2414d8369019e 0xc8419480750112)) (q (w 0x1f9203ac6050576 0x100c313408985f6 0x4ce18386fe819f 0x1a8a05cc3050171) (w 0x1f020dcc68102ba 0xb24349436b885e 0x1541828380876b 0xf043db81b904a6))) (q (q (w 0x25423080dd002e 0x100c1d484250146 0x1a040ba80910da2 0x4cc239851b06d6) (w 0x134c0ef85a30fc2 0xa7403a82bb0002 0x12dc1d7857f0cda 0x37c38c887e80ab)) (q (w 0x1b6a03ac42f0162 0x403a83ad0992 0x19b402a82bb076a 0x15415f86b280ab) (w 0x28e2bf85a280ab 0x152058c42f0d91 0x474448436b8596 0x60a1c0c87906fe)))) (q (q (q (w 0x1c820c1c46708d2 0x60c08643bb805e 0x1e2426343c581e2 0xf760a283dc87af) (w 0x7621f8c11d02c1 0x177c14a818b0322 0x6c214ac82b10f2 0x1da0d8c2a3051a)) (q (w 0x6c41534077828a 0x17dc31b809b0c16 0x118c34041b18a26 0x2442bf828d8b2e) (w 0x1a04224816c87f3 0x1afc1fc81a50f32 0x2e435186930856 0xfe636e836b0cda))) (q (q (w 0x1afc11c83210fe9 0x15fc17e82fb096e 0xfe436e866d05a6 0x1a4c01386b287f3) (w 0x55c385402787f2 0xcc4199845107f3 0x1e6439b84fb09fe 0xdac349859509be)) (q (w 0x25420844078afe 0x1fd4190837501a6 0xbec17e86930d7e 0x15fc25b836b080e) (w 0x50c35940d38dba 0x9c06986dd0d26 0x1afc048816c804f 0xca433686810d46))))) (q (q (q (q (w 0x1e641be86b30892 0xda2069c0b90e9a 0xc8417d814385a6 0x167433686bf100e) (w 0x11243fc416d85fa 0xf5a1b4c7b90a8a 0x204436d8161088e 0x168c1c1850f0a32)) (q (w 0x1f2c000849502da 0x15fc1b5813304b2 0x9c1b5813301a6 0x34e34982590afe) (w 0x20ac3cc85fd10a5 0xccc198857f10c6 0x1afc2b2804082c3 0xbec36d86810d46))) (q (q (w 0xa4c190832902c2 0x30c1e041618172 0x1c2c3db88130bce 0x146423983690a6e) (w 0x4f40a281570a26 0x441185a30b4a 0x15fc431825909b2 0x16741b785bf02c2)) (q (w 0x9e34980d3004e 0x1b72069c3810b49 0x20443004027804e 0x218c228837d06fe) (w 0xb740dc41618f32 0xa4e0d280b902db 0x11ec33c82dd02b9 0x15fc0b0415d85fa)))) (q (q (q (w 0x9c149866c82c3 0x1c2c300886a8527 0x1da43ed43698bfa 0xe0618982d10536) (w 0xcc43cc845106d1 0x15fc1b588630666 0x2543f280c68783 0xf5e17d82d1056a)) (q (w 0xf5c34d82630ced 0xc841e082fb06ea 0xdac05c81a5065e 0x20a21e0c0270526) (w 0xc7c1ebc29b0ed2 0x40433c869d05a2 0xca40d280b90782 0xe0a05cc0270642))) (q (q (w 0x1c2a080c15704ba 0x1a8a1e0c8151026 0x2f415344078626 0x177c29c83bf0706) (w 0x6c422884810b26 0xf0404387f50d66 0x168c28985190202 0xdac2bf81df10c6)) (q (w 0x9c0e6829b05a2 0x146408083c100fa 0xbec0ef88630a26 0xa4c2bf85a302c2) (w 0x9e36e836b0172 0x120c11282bd0dc9 0x77c2d1837d06fe 0x1144230857f06d6)))))))) (q (q (q (q (q (q (q (w 0x89432d40b98f32 0x424a80b906fa 0x2e62bf85a306d6 0xe12080c3bf054d) (w 0xc6406d416182a2 0x6c6189872281b7 0x7b2067c579019d 0xc5c0c141ed85a6)) (q (w 0xa4e2db884a8307 0x133a18bc3170789 0x15cc06c43c18af2 0x1d6169807481b3) (w 0xe920aec30702b9 0x144c2a643a58586 0xaf618282bc878b 0x572208c2c90e6d))) (q (q (w 0x15ec1d2415d860a 0xaf612282bc874b 0xdfc1be805307e1 0x47c3a582a687e3) (w 0x6a405a411f8246 0x158415340b58a32 0x72a091c1191022 0x15ac013406380c6)) (q (w 0xb4428e44198a6a 0x108616887828837 0x34c18a83210471 0x12dc00084950d02) (w 0x15ac1b581a5039a 0x1afc19480d28473 0xdac00084950472 0x8e62bf81a50ad6)))) (q (q (q (w 0x8e418383050371 0x3e414386728373 0x107c340423985c2 0x107e3368287834a) (w 0x1a3419482fd0171 0x1afa212c56b0832 0x33c1f8842b8652 0x12541b587e10da2)) (q (w 0x57403a856b0002 0x42bf81a5084a 0x19b420f81b90ad6 0xca417e80d280eb) (w 0x12541b582870d7e 0x19b40d2857f0002 0x18c11d415d8ad6 0x2343398007037e))) (q (q (w 0x8c0e540638122 0x8e405881bf03ce 0x2c61b7859d00c6 0x106407c83290171) (w 0x106a07cc2fb0ad6 0x18c14d80f901c6 0xb92031c36f0b3a 0x142410d40e387b6)) (q (w 0x140c27e863881f3 0xf6c21b87968373 0x19d20e5c4930f32 0x193a0f3c3150626) (w 0x6b43c7423988c2 0x6be15282a7035e 0x19f211dc2d30edd 0x1b6a143c6bb062a))))) (q (q (q (q (w 0x1d40ae80b18162 0x9c359866d05a6 0xca435f81a50ad6 0xb4c0ae42e5865e) (w 0xc4e2b5800082bb 0x34c05c42e585ca 0x15fc2b580550832 0x9c16980b08173)) (q (w 0xb4c03a815d0ad6 0x2c60d2866d0626 0x1d416980630db5 0x19b405882d302ba) (w 0x125405c4063834a 0xdfc09185ca80eb 0x2c624a83050ad6 0x1afc0838317000d))) (q (q (w 0x2c4351807505fa 0x5d402a82e50122 0xc4c33681a50d02 0x1562b580630d66) (w 0xc5a031c0f1000d 0x1d6047881f0776 0xbec2b58001000e 0x18e0838063020e)) (q (w 0x15ac00081830469 0xc14351868100c6 0x23e0db819a80c7 0x18e183806303c1) (w 0x6c40f380410d01 0x124c27c86a30642 0xb2c0d283850482 0x178c344404180c6)))) (q (q (q (w 0x12441586730d16 0x26426e82948163 0xccc19782cb0182 0x100c2b486930ec2) (w 0x138431f85a11036 0x125438584c109c6 0x15fc05883310666 0x1e6423084510926)) (q (w 0x694197804100c6 0x62b5800105c2 0x15a40c8818b03a9 0x15ac28284e30b9e) (w 0xd41e840998596 0x1a2442387bf0226 0x187c04c40358ce6 0xde419883dd00ee))) (q (q (w 0x21c061840f006a 0x1064000807d0102 0x1124249857f03ce 0x4f4031879908c2) (w 0x60d283210082 0xd63cc81930925 0x18c165838504a6 0x1c2a020c3310666)) (q (w 0x18c01a407788c2 0x1040ab83310666 0x19da000c001006b 0x1cfc020c1f310da) (w 0x26614d821505a2 0x26434d82d10535 0x197416886768163 0x1f6c13980990536)))))) (q (q (q (q (q (w 0x13e435182730362 0x9c03181e70926 0x15ac000832f0642 0xaac1c24001834a) (w 0x2013c3f90e36 0x13843854001806a 0x168c2288461044a 0x14c2bf87990926)) (q (w 0xd61bf814506fa 0x18c2b582cb0002 0x15ac16580350856 0x104c1de400180c6) (w 0x166a01ac6370c52 0xd1c04e80350c9e 0xd617086370c42 0x103c2b4829f0161))) (q (q (w 0x16542cb84f909c6 0x1f40f383210b02 0x18c230803480c7 0xf6401a40998092) (w 0x18c04c87a70b36 0x15c06582e30092 0xe14120825d009e 0x108435240358002)) (q (w 0x10417940638d36 0x18c14d82d105ea 0xc8401a856d0ae2 0xd6024807d03ce) (w 0x19cc34485e310ed 0x95c1c2404183ce 0x2ec02480350082 0x171201ac07d06de)))) (q (q (q (w 0x1854300804188c2 0x21da04cc2e300c7 0x1d5414e8099039a 0x41b780bb070a) (w 0xd403e81e705c2 0x2661c086b2806b 0x1a7c058c5b50e69 0x2e635486a10d4e)) (q (w 0x1b5204cc0990d45 0x1b4436f885b0e6a 0x30c12c86928187 0xe142d486f90132) (w 0xcb409281290002 0x174201ac321006a 0x166c3d3858107b2 0x1baa04cc2e30b2e))) (q (q (w 0x34e1718745032e 0x334171804f00c5 0x13c06640638e72 0xd1c31184c1070a) (w 0xd4170800100c6 0x31c04e80c280c7 0x104401a83210002 0x1b043aa871300c6)) (q (w 0xd4170800100c6 0xe1201ac035105a 0xb2c01a80638446 0x4cc2af86fc806b) (w 0x1da01ac0350227 0xf6415e407784a6 0x1c6c03b87a70b36 0x1a4a03bc32d05c6))))) (q (q (q (q (w 0x48e14d86b305a2 0x1a1c34280b10cfd 0x2c61708315050e 0x31c22c807d0246) (w 0x1d5409281290b52 0xeca091c2e10642 0x195c0d985230772 0xf2400480d30c1e)) (q (w 0x49406580c70fce 0x8140ff87550f4e 0x166c2aa855d0a06 0xb8c38d81230b2e) (w 0x94c126807705c2 0xe1401a800104aa 0x140c2cd403580c6 0x1de31b863c80c7))) (q (q (w 0xcb42be80d3890e 0x44c01a41238002 0x44e27a827e806b 0xb201ac2cb0069) (w 0x3e108820f001e 0x104016c5c70bb2 0x57628082e30e36 0x62e35482630d0d)) (q (w 0x1c2c0c8c46100c5 0xcac171871b0327 0x65e01a8157028a 0x18e42ed87a1001d) (w 0xf441e982e30e36 0x1cd42d985b509ea 0x211c17981e90916 0x1a0cdc3210daa)))) (q (q (q (w 0x1abc03c81a582a6 0xbd405d840d0336 0x574342419b8642 0x1ffc33e87350b6a) (w 0x56c0ab814d0336 0x7a40cb803506f2 0x436f832105e6 0x1c6c0c8802c82bb)) (q (w 0x14043aa822705c6 0x40cb815d0162 0x5140a682e10642 0xd41bc815b02ae) (w 0x1e40d286b2805b 0xbd420680bb083a 0x3c19e80ec8163 0x18e40a985db03f6))) (q (q (w 0x53405887ff0cee 0x1c6c17181fd02ae 0xbd403c82f30322 0x436f80bb083a) (w 0x2c618a8680801f 0x1d5410e8227001e 0xb8c38d81910246 0xb841908001005a)) (q (w 0x56c0ab8145029a 0xda2007c03506f2 0x405c802d8082 0x17f406140ed85c6) (w 0xf42061c2e30e16 0x7dc42380c307a6 0x3b434081e705e6 0x5340ad8157028a))))))) (q (q (q (q (q (w 0x139c2be40c38002 0x419582e30186 0x56c0ab81450642 0x30e007803506ee) (w 0xfec01880430051 0x13d415983d105a2 0x122c2d980470226 0x2e434f869b0a6a)) (q (w 0xfbc014c0ef0d42 0xbcc17a8847081a 0x84163403183ce 0x14cc210867309b2) (w 0x1cd43ab85b50d0a 0x19dc33e81f70916 0x2ec01887ff0cea 0x79c17982e106de))) (q (q (w 0x4f40a6815b0002 0x10340d2869a8063 0x79c20683ef0087 0xc420e80790d02) (w 0x2ec0618755043a 0xde40ab814505c2 0x53400781e705ea 0x62c1908001006a)) (q (w 0xd40a6800f03ce 0x332007c3210002 0x177c2e786b9003a 0x61402380490ba6) (w 0x122c2d9823d0e92 0x1cc1f7873b0d3e 0x103407282f3060a 0x7617d82f501de)))) (q (q (q (w 0xdc2e780490ba5 0x21c003818503f2 0xbcc03980c700fa 0xbec20682f501ca) (w 0xcac196801d013a 0xc84007837106ea 0x16cc11e8168803b 0xc639d869f0916)) (q (w 0x5e400381f9008d 0x3bc20682f30e76 0x741f782fb05ea 0xc8400782fb081a) (w 0xc141f78674803b 0xc1c00e8680806b 0x8f43ab401d801e 0xc434f80290916))) (q (q (w 0x211c17982f506de 0x10a014c69b05f6 0xbd4014841d00f2 0x405d83ef05f6) (w 0xa617d840d060a 0x103401483ef0d41 0x7434082fb060a 0x62c190800f060e)) (q (w 0xc1c17d83210002 0x3a00ec00f060a 0x1974023402985ae 0x16bc2e185470a92) (w 0x7cc17a80ef0b66 0xdbc37c847305e6 0xa400e849506ea 0xa600782fb0642))))) (q (q (q (q (w 0xc8417d83070069 0x170c2a383e88063 0x11cc1f585b30b5e 0x11c01986f90942) (w 0xc407a80f70c92 0xbd422c837506de 0x7cc00e849508da 0xc1c18280290cea)) (q (w 0xc8400782fb05e6 0xbec19080010316 0x3e0078305060e 0x3e200ec56f0a29) (w 0x99c02383d1005e 0x1afa014c52f0a52 0xb8c0164031801e 0x1c6c013402d8596))) (q (q (w 0x123c01440278596 0x16d42d785ad0f76 0x1adc013869b063e 0x165c33b8461005a) (w 0xc9c191816505c6 0xc417e8585064a 0x215c35840278642 0x9e01380310646)) (q (w 0x16bc2d6848f0e39 0x16d437a40298b6a 0x10cc3a0402d87fe 0x13e40168385027a) (w 0x1cd42cb85950892 0xb2c05d85b50052 0xf5a014c58505fa 0x97432f402d85a2)))) (q (q (q (w 0x165c2ca84610dba 0xa42c282fd05c6 0xce17e82cb070a 0xac432802d0d2d) (w 0x165c2ca84490372 0xb634285d705c6 0xb8c2fe80410e15 0x161417e80bb005a)) (q (w 0x55c0a6813d0052 0x221c2cb40298066 0xc9c014858505fa 0xc840138031064a) (w 0x436f400f801e 0x1bc2007c00f004f 0x105a014c16908d2 0x14a41e8402d880a))) (w 0x5a437884670052 0x53 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523358233),(1,201762665545732),(5,3837174995301750325253),(7,4362592281),(9,436884901674197033),(14,6308945990),(18,2150175605558333567907064235614253),(19,17046183961),(20,5192928280801462361351309451567249),(21,990894183341555753),(22,6174760980),(29,36874635845224189064003615),(30,4685981962509054361616),(31,222654191878160),(32,7583932476),(42,8523358232),(48,7969822202789545296020),(49,50582702751789),(53,1153054011731583152),(57,30238314799123),(58,557139515535317968272617586835),(59,192971404951628),(68,12348530709),(69,10872873109),(71,96218677321891),(76,26911408188),(80,10268876828),(81,69826908110910),(82,3579082717203660210193),(83,1270060728543592475),(87,999917878961758361),(88,12685107228),(89,7121271975400315183248),(90,314472437459408636010303971369),(91,532372554574119449971230351520),(103,6912983127),(105,38085074460002242498494494),(106,38387748483619838665039919),(107,140203907670214),(108,4685981958661636407358),(109,106114483298452),(111,7969961814929762885780),(112,292768064398008361),(113,166075907675347480736135919729940592033810),(116,50031738724372),(125,9445881489759491432608),(128,118781315487992678782779396),(131,102815948365981),(135,7248551996),(139,3837174995301750325273),(143,38387748483619838664892443),(144,1062955626542637201),(147,252224121268805637),(150,97318457319579),(152,2066283047980212838408),(153,8187813917),(155,69825498669088),(161,855787295844262041),(175,19344510362924130330935312),(176,2398346976349430980625),(178,483357),(182,92919000563740),(193,8302030231502895423635),(195,4026769428),(196,8188076092),(199,69825162862637),(200,5167874093),(201,32039854903962210278817808),(202,468418346409599001),(215,2393579367619406385450881522991108),(216,1062952328209211555),(218,1783460091014864912),(220,224307687669805),(222,436899743537438729),(226,102814336778268),(228,29015916919841163728584713),(229,38387527343392627343458353),(239,69826907979838),(240,12482781245),(243,103916398542876),(245,4685936897923196837929),(246,104465886814355),(247,4501537039771236974642),(248,549504032302317587),(262,62128916733969),(265,7248551956),(267,571989592027619366),(268,4353683833213707034643),(278,572022030372397118),(279,572024230804963375),(282,102815948316818),(283,131403519107230),(284,4132561623150681079852),(285,118210252169369),(305,855787295844180125),(308,106114751733918),(309,132503030800542),(316,8892393595856682852509),(321,2576168111189413295851028506460176),(322,8855234388183685071007),(324,55616823422429918951276689),(326,10469982268),(328,549504032302391315),(329,9408924951217557668000),(337,279253966913847318),(342,3800308533151081504790),(344,828762947891413055),(347,14462814868921438257198),(348,252227970163572761),(350,3320756242576816054302),(363,11543257149),(369,745532),(373,20272937941218944043466908912402530327),(379,69825498292253),(410,9445818439364708245664),(413,77380144655278988483362973),(417,3579082712253844365332),(418,9445818464105129156753),(422,106115691405456),(425,77380144655277889710121120),(429,855787295844130962),(430,67077793087533),(465,53332622581777),(466,67103352950386161659338793),(472,29017208250474767954706456),(474,11274821689),(479,216057726263300),(480,508967237945319446),(482,314470926228558833153955430425),(484,222658218901580),(486,19607248888953831025780042417634934788),(490,106115489800340),(495,9445818464106203160752),(496,38387748713332559537995867),(498,106114550341789),(502,12953297049),(504,1947346550205356818200798085480472),(507,8043627195683057139858),(510,2066220001434324377605),(515,12685107244),(516,4353868501142951616581),(525,127005875314838),(531,1252046328155013143),(536,2576158207668508653940378639253520),(538,4686022498755535527998),(542,28713242729567838944813060),(544,59378795773981),(553,1008895386972848156),(554,6107398173),(566,15034196124),(567,121510666272797),(568,9408924968254215815207),(570,292172589650920822259486687236),(585,8523710524),(601,33854018603831622046941233),(602,1819512530419867682),(607,33249297426074484129325097),(608,220455168622608),(613,1085496718316322982),(616,62127574843421),(621,508966138030719017),(635,1085496718316232877),(650,64877494984774),(681,9445818463005819019433),(698,62128917299232),(702,51682885427225),(711,982955825293259964260374749202),(712,292768064398032941),(724,6308945942),(733,141303418986592),(740,216056316706820),(741,1947272272896231525676590521614360),(742,7248568412),(743,218255339962372),(745,217706389553168),(746,3911169165216524156932),(747,224853215133712),(750,213858098855952),(751,215507366297616),(752,1837526928929349666),(754,1787987333028274210),(755,3763523139640452431888),(758,3252503),(760,6161744005855139651654),(761,3219739),(762,53332622417945),(763,38387564236874176417480720),(764,3350811),(765,869299193969320086),(766,7584178236),(768,34155475160355851739734046),(771,3578920582117436104712),(772,3578961117264539361297),(777,2150175605558333567907064235614256),(778,33851730937318615227285520),(781,1783483733065310284),(782,3219773),(786,7248510996),(787,531481387187494994),(789,3252551),(791,132504104607902),(792,33854018603831622046941230),(793,217710416576588),(794,31434137561514137889218565),(795,216061149134924),(796,224307486343244),(800,391847256133091353),(802,292766965087789104),(803,636372513937346227216120504460),(805,4353697344563485990953),(806,6510305340),(807,4132561623150479638572),(808,531478088652652631),(814,8707705472689861009553),(839,101715093749800),(842,15436415081),(858,257510570782376071020819980296),(860,216056316764181),(875,16624611794784794387357705),(883,224852409729028),(884,7248248891),(885,3911115109376611991556),(886,16624242828372074685399044),(887,9445602264933595480233),(889,3578961118364319547417),(891,100616186830999),(892,6510329888),(893,33249297426071185527193622),(894,5503164441),(896,35667370430758769427669033),(897,53332622712857),(898,292170473846228521325665894420),(900,8523359633541422145688),(901,3911115109377417396240),(902,4686022498754260066359),(903,869289847181066376),(904,53330877587476),(906,828762947555868816),(909,7181140013),(911,69825498415133),(914,855784545856987280),(915,869297544769233046),(916,6510215200),(917,140200686117008),(918,103366643687583),(920,2324541972460802875400),(921,9371810715761507786807),(922,1153061707440644286),(927,104466155413658),(931,571989592027619350),(934,4685765761687112572976),(935,1148550412104376535),(936,97318457319582),(938,38083487868852574695440400),(939,1148548761762881719),(940,3800281511002621902856),(941,62126769528877),(942,3800308533151081578537),(943,508960088904769561),(944,22541666271252),(947,14610258206123582955552),(948,855785096552456355),(949,6899875012220955107473),(954,2398355985748245848089),(955,4169459613798483959825),(958,292766964349476896),(959,6174728212),(962,106114751766686),(963,1148550411634614487),(966,508963939007627272),(967,16624427273292065200537604),(969,6510231572),(972,8523579452),(973,67076719345693),(974,6510043165),(976,16107020333),(979,6174572604),(980,62870636635070971071570060),(981,106115691372688),(982,5571448165806331281446),(983,2109509262572907020201617000562692),(984,9445602263833278414911),(985,76773910849008106065346618),(988,8523710556),(990,4169256927623245127727),(993,855787295844180131),(995,968378385838825619),(996,8188166241),(997,16106987561),(998,31435871591491361164263432),(999,118479416344720865891827728),(1000,31434137593039335280893960),(1001,141566770350724850408995863132474712326148),(1002,4169450606598088400937),(1003,6174179333),(1004,16624242828369326241873924),(1005,10872856604),(1006,32038231518424479794610180),(1007,33549388792942766262992900),(1010,12617973781),(1011,6174220307),(1012,136187308481103552499790544900),(1013,53331682893849),(1014,3578920574420452016145),(1015,38387305919409498479771664),(1016,62128916766745),(1017,1153054011731345517),(1018,572024230469492798),(1019,2576145826757475129044392518991902),(1022,224307486400605),(1025,77378373745326616365867168),(1026,6510305300),(1028,3800322045599298281513),(1029,4169401032363879833612),(1030,33852284353152725176008720),(1031,29016581061176261829951504),(1032,572024230804463647),(1035,2398346977999235440681),(1037,12913153249393487626260),(1038,106114550341785),(1040,59929558360084),(1044,10872922261),(1047,141303418437728),(1048,1765480877145907216),(1050,2066219999784788459537),(1051,31434137548001139648241672),(1053,842274297670394025),(1054,4353697344563485859865),(1055,869297544769233062),(1056,855787295844196525),(1060,31434137593040984816820259),(1062,201763470950416),(1063,9445818439364976763040),(1064,2066220001434055917585),(1066,3578920574420452032529),(1067,6510092347),(1068,22542136057876),(1070,6510116884),(1072,67077793349709),(1073,8188207181),(1075,896273505820418073),(1080,4686022498755333808183),(1082,4686022466316049661978),(1083,7084396501101247135892),(1086,8523710561),(1088,8523620412),(1093,292766964148150304),(1096,15952054459565928658347139200140410904),(1097,172883715516336981418125807541128905588760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2051553,get4 s2051553 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2051553 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a2018c00f0de5 0x60c03a40338866 0x8e42ca403581e2 0xb8c2ae84af0b2e) (w 0x10e20186fc806f 0x53403ac00f06fd 0x11c014868080f3 0x16d41d7842d0272)) (q (w 0x1d3c39a852f0916 0xc436a40298b6a 0x1e1c03c80288173 0x92c38540298172) (w 0x55c36e85fd0082 0xdfc1be82e3028a 0xa60148041801e 0x11cc06740798da2))) (q (q (w 0x2ec3bf84490066 0x16d40148075027a 0x18fc22480988173 0xb8c23984870066) (w 0x16a405e80b88067 0x4f40a285b50066 0x2ec00080290062 0x1b6a04cc07900ea)) (q (w 0x741d3809901ae 0x405d85b50066 0x1d40a2813d0062 0xc436a802900f2) (w 0x5c062401d8082 0x9c165801c802f 0x44402e810c803b 0xa622c8342804f)))) (q (q (q (w 0x185c3e4853d04bd 0xa9c08082210ac2 0x72018c5710546 0xd411a403385ae) (w 0xd6019801d05f6 0x10600e82fb04c5 0x1f4229815b0051 0x6bc23882a480bb)) (q (w 0x164c28580870ac2 0x9c22483e30c4a 0x1dac27c84f305e2 0x11c02482710cba) (w 0x1a013c36306c2 0x11c3b582f100f6 0xa40438031012a 0xe0c05284a10482))) (q (q (w 0x174013815b08b2 0x7417d800f0ae2 0x73408381fd01fa 0x104359836306c2) (w 0x21da007c033006a 0xbec1b780bb1052 0xcc0078107003a 0x9e3b48006801f)) (q (w 0x16bc2e1854704f1 0x1b52014c35f0eae 0xcc01484730e06 0x3e01a800f06de) (w 0x3e00781e10039 0x3c00e83070d01 0x761458640801f 0x436f82cb001d))))) (q (q (q (q (w 0xcac12285908003 0xa60378568801f 0x1cc2018c84d0a45 0xb3c15940338236) (w 0x87c0ff8614806b 0x1654173803b06fa 0x161435f40418b0a 0xf3c286405d8b2e)) (q (w 0x504300406f8796 0x1d622a837d06fe 0x166a03cc34b1081 0x1c2a04cc5010612) (w 0x45a052c25b0492 0x21c3eb40b989ae 0x3162c285688187 0x76a06bc58b10e1))) (q (q (w 0x18040b040ed84b6 0x17f422a84d10e16 0x3d4196807481eb 0x173a03ac7bd09a2) (w 0xd32006c00d00da 0x3d61d0839902fa 0x130207bc45f0131 0x1baa07cc24904b6)) (q (w 0x18ca080c19d033e 0x44638d819105c6 0x44e10382090571 0x77408d822b0391) (w 0x1f4a08bc37d03ae 0x3fc071411b8fa2 0x16542cb80710876 0xa9c174803b06fe)))) (q (q (q (w 0xc8c14582bf0ae2 0x168a01dc58505fa 0x1c62bf81df0396 0xe62071c00100a9) (w 0xedc3f540ff84da 0xb1404280cd0e22 0x51611085e68247 0x53623183010f31)) (q (w 0x54e04d813f018d 0x1ee20abc14b10a1 0x586224815d89f2 0xd72039c0e700e5) (w 0x162c38640e785fe 0x2d619f80b482d3 0x1f220bcc5010fa9 0x164a0c1c58109f6))) (q (q (w 0x1d20c5c583089a 0xa041a64197860e 0x6961cd83a10337 0x5dc1f2834d01fd) (w 0xd3207fc311034a 0x6be1d0839b04ea 0x39a0d9c34905e5 0x5140ec40e78b0a)) (q (w 0x8416282b90eb2 0x6de01087cc828b 0x13e0eb804f03b1 0x16b2016c4510059) (w 0x12dc1d741c9869e 0x75629586da8397 0x1b6a0f0c4c50db5 0x6fc36d41e9898e)))))) (q (q (q (q (q (w 0x7ee29886da837f 0x1b6a0ffc52d0db5 0x6ec36d41c38386 0x7060e086da8377) (w 0x1b6a102c4b70d29 0x13dc36d420f8996 0x87e38486da8423 0x362110c41b0db5)) (q (w 0x145c1e080950562 0x127206cc3a909a6 0x322113c47d1022 0x46e41a80210236) (w 0x140fa810707ed 0x76410181da820f 0x23e0fc808e8407 0xe6c119812f0ea1))) (q (q (w 0x7e604e8746825f 0x13341d485f101b1 0xb541a940d98a2e 0xe641a8881c8467) (w 0xd3417a42358466 0x3240a5878e8473 0x7542d5423d819a 0x5ae0b5862e848b)) (q (w 0x7542d64235846a 0x80610082ec8497 0xb8c12ac19105d5 0xce40a687470926) (w 0x95e2bf828b05fe 0x1caa031c46500c5 0x976149839902fa 0x174a062c28b0189)))) (q (q (q (w 0x97e2c781db003e 0x98e13783190ddd 0x99e2c283010b2d 0x9dc16d85b704b9) (w 0x1d9c22e861a84bb 0x65626e819484e3 0x1b520bdc17b0da9 0x5d436a42738b72)) (q (w 0x9e62da86d482eb 0x1b5213fc4690da9 0x122436a42878916 0xa5624786d48527) (w 0x1b52152c48d0da9 0xffc36a42ab8946 0xace25286d48563 0x1b52163c4a70da9))) (q (q (w 0x5fc36a42cb885e 0xb4623386d482ff 0x1b520b7c16f0da9 0x12b436a41818302) (w 0xb9625486d485af 0x11b2173c4ab0da9 0x125420042f1892a 0xc4e24a846a85fb)) (q (w 0x5a218ac4950b79 0x15dc06b41698aee 0xc5e2bc862681af 0x47a11ac2d50469) (w 0x15dc05a411f8aee 0x6de26b81b6816b 0x36216ac72b0f65 0x53c09140d98ae6))))) (q (q (q (q (w 0x166c04486248247 0xbec22c805c8113 0x1f943c9414f861a 0xc9e000866c864b) (w 0x8ca194c6c70122 0x1141424233846a 0x7ae16181ea808b 0x203a11ac1810f55)) (q (w 0x14043dc4285809a 0x604140839c8663 0x1bac25a80288667 0x9ac2a840298792) (w 0xcf6158854e84d7 0xc441a1c17b0739 0x90c127878e8623 0x6dc05c87d1033e))) (q (q (w 0x11a1a3c1ab0042 0x77a1a8c16f0302 0xc1c3ba43538ad6 0xf2c1e7850a86bb) (w 0xdae1d681e086d3 0xe641cd816f04d1 0xbfc374437185b2 0xe6c396826886eb)) (q (w 0x163a134c2d90732 0x1fb4127885500da 0x912036c70b0c66 0xd3417943778526) (w 0x96c00c81dc86f3 0xade31b82b68033 0x3b21c0c5bb0669 0x4fc37640ed803e)))) (q (q (q (w 0x8f43ec807f0196 0xa14064413f834e 0x5fc1cf423d818e 0x80c13042858b76) (w 0xa7c211420383b6 0x1f442e4429f8ace 0x74e0e98261033e 0x1a3c33582d90cc5)) (q (w 0x15c422c865084c3 0x27c211438388f2 0x161c0f7409f8816 0xebe40780ca874f) (w 0x148400588490005 0x13741d386650482 0xa7c150833b0622 0x16a406782d504c2))) (q (q (w 0x8bc04f85a50b42 0xb5c23982b10afa 0xaec16d843305ca 0x14d420e857101fe) (w 0x100c2bf817b06de 0xb92001c3830b76 0x19a4219857d08e6 0x4d4317409f883a)) (q (w 0x2441cd83a1021a 0xc04f409185b6 0xe1c185bb02f6 0xac33282610669) (w 0x15f400182e105fe 0x24421982e508e6 0x5ec1b782fb083a 0xb92001c3830b76))))))) (q (q (q (q (q (q (w 0x14d418a409f8866 0x43628781e881ff 0x37a030c2d300c1 0x224a06fc2d30596) (w 0x11dc2c48137045e 0x4de13c824a826b 0xe620b7c16f0c5d 0x5bc1cc412f825e)) (q (w 0x20820b7c5bb0736 0xd04242422f88c2 0x7c2130c5a10b46 0x135438041f1851e) (w 0x16ec048428f8ae2 0x18bc3d8409182ea 0x2400881d882eb 0xa7e20785688013))) (q (q (w 0xaa44078083027d 0x324145883d0c96 0x11f409540838196 0x7ba064c09b023e) (w 0xff43f440cb89d2 0x7be1758746827f 0x3260a383410191 0x10520a3c47305cd)) (q (w 0xc3c03c42d58896 0xb5e18786a280f3 0x1dfa13bc2770d45 0x1dc40d42e58d72) (w 0x11744304077805a 0x11341f0818a85d7 0x13f43268024874f 0x96182810f0a06)))) (q (q (q (w 0x204428184370579 0xd4c3a6879906fe 0x15c4197857f0926 0x110431c432f860a) (w 0x172c2eb84550372 0x164412983050e36 0x5fc139839e8373 0xece280854086a7)) (q (w 0xb6c1cb80791039 0x19340f7430f861e 0xa2c2c282c506ea 0x63a0f7c2ff0672) (w 0x2420c7c1ef08ba 0x112423186810636 0x10612980408123 0x7be13c82870b61))) (q (q (w 0xe62129c3450d45 0x8ac3aa43458f56 0x1ad4111878e8457 0x2f605f80bd0012) (w 0x2961ed82e30149 0x2e40528347006d 0x12bc04d85970b2a 0xb0c14786fb0aba)) (q (w 0x1fa201bc1ab09aa 0x5ec34083fd010a 0x1b742dd839d027a 0x2e411182410642) (w 0x12fc0d5828f0962 0x29636382c309aa 0x9c42e7800910b1 0xfc30c820284e3))))) (q (q (q (q (w 0x29413881590182 0x26c05c83730446 0x12fc37d84b1095e 0xb0c2b88219051e) (w 0xdc17d81ab09aa 0x40c2e640a58cda 0x1e341e181630a7a 0x240ec8859002a)) (q (w 0x3e43c785ff0036 0x26c05c83730492 0x12fc37d80ed0962 0xb0c01b80a5051e) (w 0x2633681ab09aa 0x165c30483db0e15 0x177200ac5950c9a 0x68402386030092))) (q (q (w 0x75c00581f301de 0xbd417986810d46 0xbec183830506e6 0xec19586bf002a) (w 0x15740d586fb024a 0xc8414784af0962 0x2e16184d5097e 0x2417d82db0649)) (q (w 0x2c363828f0ac6 0x6e1f68680802b 0x2c36380150f36 0x2e147855d0012) (w 0xcea00ac3a90985 0xe0435140378b76 0x1b42052c17f05b6 0x6ac26a8571002a)))) (q (q (q (w 0x3e618c86a2802b 0x1cca07dc2db01f5 0xa1c1d241038646 0x2400580150596) (w 0x5416583a4824b 0x1b7a004c0090016 0x15c4147855d0b42 0x260048473024a)) (q (w 0x40c00ac3ed0d0d 0xb0c3ae81ab042e 0x15a2092c1650516 0x11cc20185150972) (w 0x9e40f785b10d86 0x202436341638a1e 0x39c34241a18586 0xd4c14a86a30c5e))) (q (q (w 0xb6c1f685b101f6 0x4940d0817f04e6 0x1d7419080090a1e 0x3ee0b2828b0586) (w 0x64438d82e3056d 0x27433e412585fe 0xc741a1417f8cc2 0xa1c14a878502fe)) (q (w 0x1b2a0bfc2730b62 0x143c2b8817f02c6 0x1b8c0bd803682c7 0x1a8c0b181030d0e) (w 0x1614190828b024a 0x12c405e403782ca 0x1c2c202802d0ad2 0xb0c2b8867101da)))))) (q (q (q (q (q (w 0x2428881ab09aa 0xc7c194829a817b 0x2f40bf82df0cf6 0xdc43180e70d46) (w 0x143c0e6816501f6 0x85c32588090012 0xcdc19081ab0552 0x161414582c30eba)) (q (w 0x1e7401bc571053a 0x126c224802a817b 0x76430c81d30a76 0x30401f85df03b6) (w 0x1354161813d02b2 0x1ad207dc0090356 0x1be2092c01f0746 0x192c40482e101f6))) (q (q (w 0xa2c3ae83370552 0xb0c2b881ab0432 0x11cc2d940fb806e 0xc84004850f01f6) (w 0x3ee161828b0eba 0x3ac010820305d9 0x17cc1e3858d09d6 0xfc2ef80310c32)) (q (w 0xcdc14581250aea 0x14c0ed40eb8356 0xe8a029c15f009a 0x19bc2db85b108e6) (w 0x14ec250412584b6 0x109c06580310ffa 0x4940da85d70bda 0x85c004850f03b6)))) (q (q (q (w 0x19ac01b83210552 0xcdc05e80fb00a6 0x15c4325828b0eba 0xb0c26a81ab1012) (w 0x14dc02880308197 0x11643e484a109c2 0xb0c10b864b0b0a 0x3ec02980cb0ae2)) (q (w 0xcdc32588090012 0xdc14582c30eba 0x2f42b884d50356 0x74c07f839c80a3) (w 0x76430c831b0482 0x30401f85df03b6 0x1354161813d02b2 0x15c35a403f8356))) (q (q (w 0x164c2708031003e 0x3ac394849707e6 0x1a1c10c8585007e 0x2f402886710206) (w 0x85c32588090012 0x1d7419b83210552 0x6ac01b828b0586 0x5201fc57109aa)) (q (w 0x6ac01b82170f3a 0xb0c3ae8103007e 0x97434240158516 0xbfc25085370d46) (w 0x62422c87c905f6 0x14c0d083ed0b0a 0xfc05d8015017a 0x192c3ae8337006e))))) (q (q (q (q (w 0x135416185711012 0x5614580090356 0x11cc15281750b49 0x161c21a40378b76) (w 0x14628b8008807f 0x34a029c1f30d45 0x1a8a02bc3f10252 0x48435140bd842a)) (q (w 0x32e0d886a28183 0x4c2012c2bf0049 0xcc2e940eb8102 0xab412782430b9e) (w 0xd1c05c87d1033e 0x8640d58021036e 0xb342b881ab09aa 0x3ee00f88368067))) (q (q (w 0x20fc393830d025d 0xc7c35140ff8692 0x48613a86a28207 0x1a8a092c5070d45) (w 0x9bc35141298436 0x57e0fa86a28263 0x1a8a0b1c1fd0a19 0x7f401c417583ee)) (q (w 0x5fe13286a28073 0x1a8a017c02f0d45 0x191c35141a18e1e 0x6d63c286a28363) (w 0x1a8a05bc0b70d45 0x1cfc35141b7866a 0x7be3e186a283a7 0x1ba06dc0db0d45)))) (q (q (q (w 0x1e4351406f83fa 0x6be0d786a280f3 0x1a8a0f9c2110d45 0x200c35141f584c6) (w 0x41e08386a283ef 0x1a8a022c1fd0089 0xc9c36341fd861e 0x84627c81288407)) (q (w 0x5ae1cd816b01e9 0xc340b5819b01e9 0xd340c081a481eb 0x66e1a6831082d7) (w 0x1544035804905f9 0x2e43038225101a 0x6ac16085350042 0x16dc1b7800b0a1e))) (q (q (w 0x92a005c2770dbe 0x110c122406b8b6e 0x30409283d10056 0x16dc12981c902ee) (w 0x11cc12240b983aa 0x1cac05c86810bea 0x2c2db80bb00d6 0xb1412b400b8dbe)) (q (w 0x2e60a381de80d7 0x21242c785e503e1 0x11442bf88630c66 0xde409080bc8183) (w 0x16ec0b5816e817b 0x5ae0bd8680828f 0x726128850109b5 0x1dda0f8c7ab072d)))))))) (q (q (q (q (q (q (q (w 0x85632985d30a4a 0x1b7a10dc231008d 0x5040dc422386ee 0xc1c007837f06ba) (w 0x89631782848373 0x1bac21681ad0f59 0x1d6c0208644835b 0xaf2020c28b0646)) (q (w 0xcb41c2845500c6 0x2d43fb40638372 0x3a604280e88373 0x2be16582a5015d) (w 0x1b1a118c4dd0d25 0x7e435940e381c6 0x720fcc6bf0da2 0xa042a7401d8672))) (q (q (w 0xc340a342458562 0x213c11a816e8493 0x3d211ac2cf0b76 0xda406540f585b6) (w 0x1afc17f85968497 0x16ec07a80a50122 0xa32052c57f01c6 0x38c2bf82fb0636)) (q (w 0x974440823484bb 0xb34349426381c6 0xd43e3835a84cb 0xcca137c349059e) (w 0x13e412242718b76 0x168c224850f0f72 0xccc01b832105ce 0x15ac2dd82b10302)))) (q (q (q (w 0x44c3dc42458afe 0x6f213ac6df0f32 0x6a409a870b009a 0x8240eb81dd04ea) (w 0x62411384fd0a06 0x15fc2b884590f92 0x4d626e82c30dbe 0xeca0dec2c30571)) (q (w 0xfac0ca41dd8a26 0x1b441d5803705ce 0x77436e85bb0006 0x112422884610c72) (w 0x44431682090b26 0xc6c2b885cf0dce 0x5ec26e86df0afe 0x73c10c40378066))) (q (q (w 0x18d40de803701d6 0x137416188490ae2 0xde1b780fd026a 0xb8c38d81910c61) (w 0x35c0f5864b01ce 0xb0c36f857105fe 0x93c41880708223 0x244340866d006e)) (q (w 0x15c4440879908c6 0x1b7436f832f0d8e 0x20c42d140718586 0x4d631b824f0966) (w 0x5ee01b83ed0cd9 0x1c41848681026a 0xcbc363857f0ae2 0x1c631b86df0586))))) (q (q (q (q (w 0x6243e78209009d 0x19b416d81470f92 0x240d580330a3e 0xc342bf863700e2) (w 0xcbc36381110d7e 0xb0c36e84dd0dbe 0x118428185928067 0x5ea027c6df0afe)) (q (w 0x1a042288593040e 0xcbc363857f0612 0x1c617182c30dbe 0xdc12282410335) (w 0x1f242dd80910cda 0x1a0422480030da2 0xbfc18485930d7e 0xcc38d84fd05f6))) (q (q (w 0xcbc363857f0dba 0x1c402782c30dbe 0xc240bd86808007 0xc28082510926) (w 0xb0c36f832f0d8e 0xc402681da8007 0x4dc00481ab040a 0x167416181cd0dba)) (q (w 0x1d400083b08063 0xcb401884d902f2 0xdf4007871b0642 0xc12682c31116) (w 0x1b7a001c013060a 0x9343274013850e 0x11643d383d904b2 0xd409782b48063)))) (q (q (q (w 0xa4c36f4033859e 0x13611487de806f 0x9a2027c2d7035d 0xb3c07f4071861a) (w 0x3fe1a0811e80eb 0xb52070c2c901c1 0xb340894111880a 0x35619f80d48227)) (q (w 0x982048c4590121 0x13740a2411f8aee 0x46e160811a825f 0x1b7a09bc2c104bd) (w 0xd7c36f41458b6e 0x5e60ea86de828f 0x1b7a0bdc3550dbd 0x124436f4195869e))) (q (q (w 0x6be1b386de8337 0x1b7a0dec3650dbd 0xd6436f41cf86ae 0x8161b186de83ab) (w 0x1b7a103c3610dbd 0x9cc36f41fb83f6 0x89e14a86de8413 0x1b7a114c5b10dbd)) (q (w 0x16bc36f42598b5a 0x9862d586de84bf 0xc52134c59d06d9 0x3c434042738b3a) (w 0x3be077868081e3 0x1a02079c0f30d01 0x5cc34042758636 0x5c60b8868082e7)))))) (q (q (q (q (q (w 0x1a020bbc1770d01 0xbc34041098212 0x59e0b38680805f 0x1a0213cc2d10d01) (w 0x40c340427f84fe 0x42e08586808207 0xbc201cc0fd0071 0x3f4049428781fa)) (q (w 0x1c940de80468127 0x3c6078800681fb 0x57c08380f305f1 0x10f42d240f383ce) (w 0x4da0dec58b05de 0xeb209bc2190c96 0x75411481e10336 0x66e0bc81450c5e))) (q (q (w 0x110c146c3130555 0x66c1ef855104c2 0x19b20cdc14502f2 0x10a2035c6bf00d6) (w 0x11bc13a839d0272 0xac415983ad008e 0x7841468313058e 0xe720e0c5510382)) (q (w 0x11bc1898275058e 0x15440e081c7047e 0x42c14c83a08383 0x9d417e805f00ce) (w 0x7042228551050e 0x4e4214836a80bf 0x19e1a6823f04d2 0x19c1ce8297073d)))) (q (q (q (w 0x17c16382b10566 0x15440cd81c10886 0x19e0bd825e80bf 0x98209cc06f08dd) (w 0x4ec135419b905e 0x4ee13082590556 0x7060ea81cf008d 0x71e0b582750741)) (q (w 0x5e434980090d65 0x2220f0c50f0f72 0x166a044c4f90892 0x8fe27c8449060e) (w 0x8fc33580850c49 0x13e422483d104f2 0x78211fc4f107c6 0xb4c0f0c44909f2))) (q (q (w 0x8fe11f808905ba 0x8fc16c82cf03c1 0xb6c14240898112 0xf3c0b181b683c3) (w 0x71c2a8846f058e 0x2241f182d904fa 0x4e40db41638b76 0xf8c2a582c7038e)) (q (w 0x1ee40e041398b76 0x1bc237827502de 0x4e42a882770502 0x2241f184f90892) (w 0x58412c406f8b76 0x1bc2dd80890712 0xf8c02f81e88273 0x4e403782cf02c6))))) (q (q (q (q (w 0x98202fc0890b76 0x17c363406f8026 0xf44190812501c2 0x4ec11182590d26) (w 0x66a02fc82f07c6 0x1b4402f80cf08e6 0x17e044882f00de 0x22635980030d8d)) (q (w 0xbca02fc16100bd 0x51412c405380a6 0xec35940cf82f2 0x3440b887148077) (w 0x33e0e080ce81a3 0xf44092c253008d 0x79c07782f48273 0x165c2c080308277))) (q (q (w 0x1a4c1bd864d0b36 0x56c336815502da 0x284101415b88b2 0x42e078810a82c3) (w 0x14a0b1c407005e 0x81409d4053840e 0x11c0b881628277 0x101c02981610276)) (q (w 0x3cc1b7820301c6 0x1a0b1c2bf032e 0x1acc0a381ef03da 0x38c101840702c6) (w 0x58414d416386de 0xb4c0b281978206 0x58c35f836f0406 0x58e0b186bf0076)))) (q (q (q (w 0x9641e882050249 0x20bc0bc81f30446 0x15840998890824b 0x494156875d0232) (w 0xdf41bf824702b6 0x1acc15f86dd0002 0xec35f840700a6 0x61b780e302c6)) (q (w 0x16041ec80310c25 0x11640c4810f0f4e 0x4e2018c2e3057e 0x143c1148227006e) (w 0xc441781250012 0x419082f302ea 0x101c02986b30dba 0x38c0b1803b0d7e))) (q (q (w 0x1f40c3400186de 0x1a4c16e816d0536 0x1afc20382030002 0x42a000c36f0076) (w 0x4ec023802f02e2 0x4183816101e6 0xec35f840700a6 0x61b780e30406)) (q (w 0x80c00082d3032d 0x51c0a1403186de 0x38c01881650d7e 0x61b782030002) (w 0x101c23182670d7d 0x8aa000c0010206 0x18240eb814910ae 0x2ec3be811701c2))))))) (q (q (q (q (q (q (w 0xc141da8003049a 0xe34984dd0002 0xf2418b84b50521 0x205c38d80570202) (w 0x1184368856f0806 0x6242cb80df08a2 0xa6c05886bf0b0a 0xed405d8003033a)) (q (w 0x4044830505a6 0x154349836f02c2 0x2c414d40038176 0x418280410d7e) (w 0xc16e81cd02c2 0x3f2018c2bf06de 0x1840d780d10512 0x79201bc2dd056a))) (q (q (w 0x3f40118027055e 0x1acc01b80ad0152 0xc16e80e30062 0xdbc101836f02c2) (w 0x8e0a382b48007 0x34a013c7690ded 0x16040aa81410322 0x16a42cb83850b06)) (q (w 0x8c11d80950da2 0x22416482d3028e 0x80c0008303049a 0xc231836f01c6) (w 0x51c01380228063 0xc434982dd01c6 0x64a011c36f0406 0x160c2c081510282)))) (q (q (q (w 0xc0c2cb8063001e 0x1acc15f802508c6 0x17400180010046 0x4001830308c6) (w 0x1d41ba86be8003 0x436382350f42 0x3e05d806a8007 0xe8422480690171)) (q (w 0xd3436e81810662 0x4363800f0492 0xc35983210ae2 0x8e3d083748007) (w 0x1afc0c083a10c5e 0xc0ca81c103aa 0x962001c0010d8e 0x8dc3d083090926))) (q (q (w 0xe6c0b7804502d6 0x1b1c00183710732 0x5fc1a840038002 0x5aa012c3990736) (w 0x1afc00086c7029a 0x1b1c1a881cf0696 0x218c03b40278002 0xfc018c29b00fa)) (q (w 0xa2c320803782d2 0x70408a85710b0a 0x4840da86b30d7e 0xe840fb804f0dba) (w 0x941908027036e 0xe00086c70006 0xf6427083c50c9d 0x1f4109885d08b2))))) (q (q (q (q (w 0xce406b822d0536 0x5dc02340258ad6 0x1b1c03c872d0246 0x9435f804f0002) (w 0x9e00180010d8e 0x59c0bb81b50689 0x1d435f879d03ee 0x436380270d66)) (q (w 0x5ec01940278006 0x1e7417a86be8067 0x5fc0da812d02ce 0x436383990736) (w 0x1e740bb83a08077 0x6540e086bf0242 0x436380270076 0x95415340278006))) (q (q (w 0xa2c3ce83750c9a 0x65435f82ff0b0a 0x15c400086c70642 0x59c31787a08077) (w 0xde2020c79d06ea 0x10435f872d0436 0xec1cc839b00ca 0x1b1c01986b3058a)) (q (w 0xce01380030002 0x1f2c10e83a70fed 0x18bc02386dd0f42 0xb1417b81670192) (w 0x1d403886b30d26 0xcc2b580270006 0xe641cd80650482 0x1afa022c0010d8e)))) (q (q (q (w 0xe641cd80450082 0x9c00180010d8e 0xcc44080028083 0x17da022c02705fe) (w 0x8b405186dd05d6 0xbdc0bb80c9034a 0xd343598049058a 0xc8402286bf0692)) (q (w 0xcc2bf856b0082 0x43638003004e 0x9e3ce86be8007 0xce000814f0d8d) (w 0x4363814f0005 0x18bc3d085948083 0x11600086c7044e 0x13e00080670d8d))) (q (q (w 0x11cc00985a90da1 0xad404a8041009e 0x13e00086c702f6 0x1acc027825d0005) (w 0x13f400981ac809f 0x3a42cc822f0da2 0x21402180c300e6 0x161405d806b08c6)) (q (w 0x72c35f828b0ae2 0x3e417d8055858a 0x1040018275061a 0x15e00086c7009e) (w 0x5e42a882b1019d 0x3e413e8057001e 0x43638003061a 0x1a4c011804f0082)))))) (q (q (q (q (q (w 0xc18686bf01f2 0xaa202bc0010d8e 0x1761628571013a 0x1afc2c284630b31) (w 0x840ab808280c3 0x27416285710002 0x1ba031c6bf0da2 0x18c02a800f02f2)) (q (w 0x10402780570046 0x3e418682750d7e 0x4363800305f6 0x3e441e80368007) (w 0x82436e80230672 0x15c400086c70b76 0xc20e8585058a 0x18ac1d5875e8047))) (q (q (w 0x9cc0c1841d042a 0x20f400a86dd0f96 0x15c400180230c96 0x63c0124037858a) (w 0x9d401b8025828a 0x436380230f3a 0x116417240238006 0x8240d388550bbe)) (q (w 0x20f40fc864b0552 0x1b1c01186d1013a 0x15c414e80030002 0x8e14582e1058a) (w 0x42401781c1072d 0x4c43e484f90252 0x1b7413980e701b6 0x1b1c13a86930b0a)))) (q (q (q (w 0x1e7413a80250002 0x8c00180010d8e 0x1f6c0dd81e2804b 0x1b1c34980db0262) (w 0x8c170800f0002 0x161410483390fea 0xc01285bb0dba 0x8240a680010d8e)) (q (w 0xc00086c7004a 0x29c0258104801f 0x18e40a585f9019a 0x54c01684170506) (w 0x2143dc84fb09fe 0x8e2bf82c508c6 0x8242dd86dd001e 0x9600086c70006))) (q (q (w 0x14412881dd0181 0x1e842c986dd0f96 0xde2b882c50afe 0x10611c80ef008d) (w 0x1fd405181bb0219 0x10413d83970642 0x71401b8693011e 0x15fc2dd86dd0fb6)) (q (w 0xc34012816b0412 0x3c35f80010d8e 0xc3414d80030ae2 0x4363800f0d7e) (w 0xa6c09187da804b 0x1b1c00786bf061a 0x1baa025c0250002 0x18941ec84fd0186))))) (q (q (q (q (w 0x116442e802d0fce 0xa6c03e809301e6 0x3c35f830d0176 0x1401280010d8e) (w 0xad2002c04b030a 0x4363817b0116 0x1a4a007c0050d66 0x1f400787690ec2)) (q (w 0x1b1c0bd82b5012a 0x3e00286b30002 0x3c14d87f104e9 0x436381450dba) (w 0x9bc368400f8006 0x1b1c180877f0d7e 0x98c14d807d0002 0x14359800304e6))) (q (q (w 0x96007803308b2 0x4a4084802f03e1 0x12e14d827702ba 0x1afc41f81990365) (w 0x943ed804b05fe 0xcc14d826308b2 0x4363800f04e6 0x3e00286b30006)) (q (w 0xc00787b90411 0x1afa012c0010d8e 0x1b1c1a4803381ce 0x145c1d9404b8002) (w 0x1f6c14d404f899a 0x13c01a81c300a3 0x1acc02583970482 0x16ec36e8209000a)))) (q (q (q (w 0x9d4007816b0006 0x1a01ac0010d8e 0x5fc05b821f0166 0x1b1c13a83970242) (w 0x2dc36880d90002 0x1b7400286b30176 0x5ac00182090b76 0x43638275001e)) (q (w 0x87c028404b806a 0x436382750176 0x112410887b8809f 0x5a028c0bb0056) (w 0x1f40d08095023a 0x36c0df82210062 0x77c01f80510d26 0xd2413a816b0ad6))) (q (q (w 0x1fd4027841d005e 0x16ec36e857f0642 0x12c1c787ab0412 0x3c01a80010d8e) (w 0x5e00180050d66 0x254063883b04c9 0x2dc393813d06a2 0x1afc1a480430da2)) (q (w 0x9428080f902ca 0x1b7400b8463010a 0x14359800f0b76 0xe00086c70006) (w 0x6f2002c1650045 0xfc03b8087009a 0x20f40b481a7012e 0x743a3833901ae))))))))) (q (q (q (q (q (q (q (w 0x218c1458257042e 0x3e2b880050afe 0x3b412d81a70f5d 0x63414f8596802f) (w 0x18741df81d90616 0x5c2ef878f0fb2 0x2d42bf8087017e 0x26c04b8571000a)) (q (w 0xf4321811e803b 0x1da011c57f0bae 0x3b415081df007e 0x26c00e802d0046) (w 0x15fc2b88863016a 0x2044063400f801e 0x69c375401d847a 0x4ac151803f0902))) (q (q (w 0x8e1a0881101fe 0x9600f86d70799 0x8c0128017075d 0x15c400e8081010e) (w 0x2740074017816a 0x142bf8863002e 0x1acc36e8037001f 0xb6434982bb059e)) (q (w 0x5e00086c70006 0x7600086c70412 0x6343af8409025d 0x201420286b9018a) (w 0x83438585df0222 0xbac2b884590306 0x15c42c2883d0c96 0x1a4c15d82cf0d66)))) (q (q (q (w 0x4363800305b2 0x7bc09180f08047 0x1acc01186bf05ea 0x43638003059e) (w 0x1b741c9801d0392 0x1b1c00182d90d26 0x3240dc401d8002 0x1504287818b04b2)) (q (w 0x7400b8258804b 0x9443d085410a1e 0x1b1c00182d90d26 0x94401286dd0002) (w 0xb3c35986dd0f42 0xc16c86930576 0x9600e80010d8e 0x1afa016c0230db9))) (q (q (w 0xb6012802d03a6 0x6d402381770739 0xbe13a80530276 0x1b7401780230d7d) (w 0x43638025003a 0x1fb400880188047 0x25c01f84310fba 0x1d1c19c8875034e)) (q (w 0xe9c05a80c9042e 0x462b8857f05d6 0xe740bb8079008d 0x4435f80ef036a) (w 0xaec01680e50046 0xb6434982cf0d66 0x9400e86dd0006 0x4600086c704ea))))) (q (q (q (q (w 0x9e413f81fb07a1 0x1afc0158229002a 0x6d4007802f044e 0x94008816b073a) (w 0x1acc15d80bb04ea 0xc16c8693059e 0x7436e80010d8e 0x14113825e801f)) (q (w 0x1acc36e839d036a 0x3c00e8003059e 0x4600086c701f2 0x140b280530d7d) (w 0x1acc36e801106a2 0x3e40078003059e 0x1b743f880010d8e 0x102002c025001e))) (q (q (w 0x5ac138839d04da 0x3e00086c7061a 0x124c184887d0b76 0x4600280010d8e) (w 0x66287800902f1 0x4363814504b2 0x9b41408040803b 0x7c10580588047)) (q (w 0x127c3f780fb049e 0x143c00481fe803f 0x87400f83eb0a9e 0x4f40bb8167008e) (w 0xbdc01184f9073a 0x4427e8503061a 0xb643498005003a 0x436382cf0d66)))) (q (q (q (w 0x46a004c0030576 0xc2422a86eb00fe 0x90431a8849001e 0x140c1868351073a) (w 0x1400e801109fa 0xb3c35982d90d26 0xc15d80010d8e 0x1fc09f400f8012)) (q (w 0xa8a00fc8490b1e 0x1c2c41881ab0136 0x18cc00f824f026a 0x5ac18484550c6e) (w 0x874136839d027a 0xc3429a8571001e 0x4427e85030afe 0xb643498005003a))) (q (q (w 0x436382cf0d66 0x2600480030576 0x90c0d482190b1d 0x3e2b8863300da) (w 0x32400781130c99 0x140c27e80090b76 0x1a4c15d801d0022 0xc16786b305b2)) (q (w 0x2600280010d8e 0x117427e883d001d 0x15c42cb864d06ea 0x1c12007c2ff0b0a) (w 0x4dc04b81ab0052 0x93c2c7819d033e 0xa2c385863301f6 0x7a2008c64b107a)))))) (q (q (q (q (q (w 0xaec04b87470032 0xb6434981ab0346 0x1b1c00182cf0d66 0x8042cc401d8002) (w 0x3ec2b48439087e 0x6ac00e86ed0baa 0x161431a8849026e 0xb6434982ff0516)) (q (w 0x1acc2b882bb107a 0x43638003059e 0xa8421f82e8803b 0x7442f080830ad2) (w 0x175c14581a70356 0x8a200fc64b107a 0x17400c86d10026 0x7a009c28b042e))) (q (q (w 0x1614008801d049e 0xb64349800f05fe 0x1b1c16786b30ae2 0x4600182bb0002) (w 0x5ac11480450739 0x124c030801904ea 0x3c2dd82ff0b0a 0xb6434980090d7e)) (q (w 0xc15d82cf0d66 0x7600086c7000a 0x3c2dd80110025 0xb6434980090d7e) (w 0xc15d82cf0d66 0x140c00086c7000a 0x2162004c01d09fa 0xc16c8693010a)))) (q (q (q (w 0x4363816b027a 0x9dc07c85bb073a 0x436380050012 0x76c06a880c801f) (w 0xfd425040118dda 0x30c075801102b2 0x14d42b8802108b2 0x1a4c004800b0192)) (q (w 0x3c15d800505b2 0x436382cf0d66 0x1fcc3e440058006 0x28c2878389071a) (w 0x15c42bf80050642 0x1b1c00182cf0d66 0x69c00640098002 0x1fb442a80ed1016))) (q (q (w 0xfc17585f70c66 0x28c11680090dba 0x1a4c15d857f0192 0x14190857105b2) (w 0x1b1c00182cf0d66 0x179c3af40098002 0x20f432586dd0c82 0x2c024828b002a)) (q (w 0x65401d81c10d7e 0xb6434982bb0012 0xc16786b30ae2 0x1419080010d8e) (w 0x59440781268013 0xaec41e864b08ea 0x242b882d90d26 0x1afc14581c10092))))) (q (q (q (q (w 0x1acc0028321032a 0x43638003059e 0xfac433820e8017 0x9fc0d1854f07a2) (w 0x85c0a6805f04f2 0xd3435f802b03d6 0xb6434980bb048a 0xe1c1c58389071a)) (q (w 0xaec051850f0012 0x1acc2b880050642 0x43638003059e 0x17c19e400d8016) (w 0x340fc809f069a 0xe2c1c4838d0176 0x11cc051850f0012 0x1419082bb0b4a))) (q (q (w 0x1acc2b8800b0afe 0x43638003059e 0x8c4004800b002e 0x4363800305b2) (w 0x1e7427c833c8007 0xe8417f82750b2a 0xb6c0be8281036e 0x5400c80cf0b0a)) (q (w 0x19b40a280f50d7e 0x1600086c70006 0x17ec056879d0449 0xb6c119817b04ea) (w 0x19b40a280f50d7e 0x2600086c70006 0xe6417f879b04e9 0x161416d81f5050a)))) (q (q (q (w 0x19b40a280f50d7e 0x14349827d0006 0x436380090d66 0x9d407a80268017) (w 0x2c0e0817d0742 0x514001866d05b6 0x1acc002869304fa 0x3600086c70012)) (q (w 0x1ea401c83e70aa5 0xe8413a800d0562 0x2c0e0817d036e 0x1acc002869304fa) (w 0x19b40a282db0012 0x1600086c70006 0xc3368009814a 0xe6c17d82750e3e))) (q (q (w 0x9b440e800505b6 0x436380030cda 0xbfc02086be8017 0x436381890612) (w 0xa0400585bb072a 0x4363827704da 0x12005c0050afe 0x7f435f400d85ee)) (q (w 0xe5c0b9800d0f3a 0x1b1c00581e105b6 0x36001866d0002 0x3417d871f04e9) (w 0x4363800b03c2 0x2e00280030cda 0xc33680910b2d 0x142bf80010d8e))))))) (q (q (q (w 0xc00d866c801b 0x32007c0010d8e 0x6c2006c00f0602 0x2ac06e807b00b6) (w 0xbdc0658007011a 0xe0c36887c909f2 0xd34359838f0722 0x3435f834901ea)) (q (w 0xc33682db001e 0x142bf80010d8e 0xc33680090016 0x41ea86c6800b) (w 0x2e001866d0013 0x1436e830d0065 0x4363800b01f2 0x41c0da824a801b))) (q (q (w 0x1b4435f80f9015e 0x1b1c3bf81650132 0x1f400286dd0002 0x34231808d000e) (w 0x3600780030cda 0x1b7407b80a10011 0x14001866d001a 0x57c27c80bc8013)) (q (w 0x1e7400386bf0c4a 0x2c03e80a1011a 0xc3368009001a 0x3422c80010d8e) (w 0x3e407b82748007 0x1436e800d0006 0x10d8e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h50 h58 h62 h64 h66 h82 h90 h100 h113 h116 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u36 := (R (R (R Z4108 u50 50) u100 100) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u60 := (R (R (R Z4155 u50 50) u114 114) u124 124)
  have u98 := (R (R (R (R (R Z1762 u66 66) u97 97) u100 100) u106 106) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2051553 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1083,(R (R Z2059 u100 100) u103 103),Z3475⟩,⟨(R u42 Z444 42),Z1228,Z2398,(R (R Z3974 u50 50) u114 114)⟩,⟨Z664,(R u62 Z1510 62),(R u62 Z2768 62),Z664⟩,⟨Z804,(R (R Z1630 u64 64) u160 160),(R u62 (R u57 Z3110 57) 62),Z804⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1135 7),(R (R Z2191 u44 44) u171 171),Z3608⟩,⟨Z512,Z1358,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4010⟩,⟨(R u7 Z719 7),Z1553,(R Z2829 u39 39),(R u7 Z719 7)⟩,⟨(R (R Z889 u26 26) u50 50),Z1658,(R (R Z3232 u64 64) u191 191),(R (R Z889 u26 26) u50 50)⟩⟩,⟨⟨(R u71 Z320 71),Z1182,(R Z2299 u173 173),Z3756⟩,⟨Z551,Z1402,(R Z2618 u179 179),Z4064⟩,⟨Z761,Z1572,(R (R Z2881 u64 64) u184 184),Z761⟩,⟨Z956,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z3313 u124 124) u126 126),Z956⟩⟩,⟨⟨(R u71 Z365 71),Z1206,(R u62 (R u42 Z2346 42) 62),Z3939⟩,⟨Z596,Z1447,(R u37 Z2703 37),Z4161⟩,⟨Z780,Z1594,(R u57 Z2925 57),Z780⟩,⟨(R Z1017 u82 82),(R u101 Z1934 101),Z3385,(R Z1017 u82 82)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1094,(R u57 Z2076 57),Z3498⟩,⟨(R Z461 u26 26),Z1234,Z2411,Z3980⟩,⟨Z689,(R u62 Z1520 62),Z2795,Z689⟩,⟨(R u1 Z817 1),Z1637,(R u57 Z3117 57),(R u1 Z817 1)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3644⟩,⟨Z522,(R Z1365 u155 155),Z2484,Z4016⟩,⟨(R u7 Z725 7),Z1557,Z2834,(R u7 Z725 7)⟩,⟨Z922,(R u36 Z1773 36),(R (R Z3236 u64 64) u191 191),Z922⟩⟩,⟨⟨Z334,Z1189,Z2329,Z3774⟩,⟨(R (R Z570 u44 44) u140 140),(R u60 Z1412 60),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4074⟩,⟨Z768,Z1580,Z2894,Z768⟩,⟨(R Z966 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3319,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z370 71),Z1213,Z2370,Z3944⟩,⟨Z609,(R Z1470 u157 157),(R u37 Z2714 37),Z609⟩,⟨Z788,Z1603,(R (R (R u57 Z2929 57) u58 58) u185 185),Z788⟩,⟨Z1023,(R Z1957 u98 98),Z3413,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1100 u150 150),(R u42 Z2126 42),Z3521⟩,⟨(R u90 Z478 90),(R u57 Z1253 57),Z2427,Z3992⟩,⟨Z703,Z1529,Z2807,Z703⟩,⟨(R u1 Z825 1),Z1642,(R u62 Z3178 62),(R u1 Z825 1)⟩⟩,⟨⟨Z288,(R u71 Z1158 71),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3663⟩,⟨Z529,(R Z1388 u89 89),(R u57 Z2503 57),Z4043⟩,⟨(R u71 Z739 71),Z1562,Z2843,(R u71 Z739 71)⟩,⟨(R Z940 u3 3),(R u36 Z1819 36),(R Z3262 u123 123),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z341 7),Z1195,(R u62 (R u42 Z2335 42) 62),Z3820⟩,⟨Z579,(R u90 Z1422 90),Z2654,(R (R Z4141 u50 50) u114 114)⟩,⟨Z772,Z1584,(R Z2910 u116 116),Z772⟩,⟨Z976,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3324,Z976⟩⟩,⟨⟨(R u1 Z398 1),Z1220,(R (R Z2381 u106 106) u126 126),Z3959⟩,⟨Z631,Z1487,(R u101 Z2729 101),Z631⟩,⟨Z795,Z1607,(R u60 (R u57 Z3003 57) 60),Z795⟩,⟨(R Z1046 u5 5),Z2026,Z3430,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨Z153,(R Z1127 u82 82),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3550⟩,⟨Z497,(R u122 (R u90 Z1330 90) 122),Z2439,Z3998⟩,⟨(R u7 Z710 7),(R u90 Z1537 90),Z2815,(R u7 Z710 7)⟩,⟨(R u65 Z849 65),Z1654,(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u65 Z849 65)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u71 Z1167 71),(R u37 Z2281 37),Z3670⟩,⟨(R Z541 u67 67),(R (R Z1393 u89 89) u123 123),Z2606,Z4049⟩,⟨(R u71 Z748 71),Z1566,Z2863,(R u71 Z748 71)⟩,⟨Z945,(R u36 Z1834 36),Z3300,Z945⟩⟩,⟨⟨(R Z360 u136 136),Z1200,(R u62 (R u42 Z2341 42) 62),Z3825⟩,⟨Z588,(R u90 Z1431 90),(R u60 Z2665 60),Z4152⟩,⟨Z776,Z1589,(R u57 Z2921 57),Z776⟩,⟨(R Z994 u148 148),(R u37 Z1911 37),Z3372,(R Z994 u148 148)⟩⟩,⟨⟨(R u65 Z424 65),Z1224,Z2388,Z3964⟩,⟨(R Z647 u69 69),(R (R Z1498 u89 89) u125 125),Z2753,(R Z647 u69 69)⟩,⟨Z799,Z1614,(R u57 Z3013 57),Z799⟩,⟨Z1060,(R Z2035 u39 39),Z3449,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1087,(R u57 (R u42 Z2067 42) 57),Z3488⟩,⟨Z451,Z1230,Z2401,Z3975⟩,⟨Z668,Z1514,(R u62 Z2773 62),Z668⟩,⟨Z808,(R (R Z1631 u64 64) u160 160),(R u62 (R u57 Z3111 57) 62),Z808⟩⟩,⟨⟨Z184,(R u7 Z1137 7),(R (R Z2193 u44 44) u171 171),Z3610⟩,⟨(R Z514 u3 3),(R Z1362 u155 155),Z2463,(R (R Z4011 u50 50) u114 114)⟩,⟨(R u7 Z720 7),Z1554,(R Z2830 u39 39),(R u7 Z720 7)⟩,⟨Z917,(R u42 (R u36 Z1723 36) 42),(R (R Z3233 u64 64) u191 191),Z917⟩⟩,⟨⟨(R u71 Z321 71),Z1183,(R u101 Z2304 101),Z3757⟩,⟨Z557,(R u60 Z1403 60),(R Z2619 u179 179),Z4071⟩,⟨Z762,Z1574,(R (R Z2884 u64 64) u184 184),Z762⟩,⟨Z958,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z3316 u124 124) u126 126),Z958⟩⟩,⟨⟨(R u71 Z366 71),Z1209,(R u62 (R u42 Z2348 42) 62),Z3940⟩,⟨Z598,Z1450,(R u37 Z2706 37),Z4164⟩,⟨Z782,Z1595,(R u57 Z2926 57),Z782⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 Z1939 101),Z3386,(R (R Z1018 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1095,(R u57 Z2080 57),Z3500⟩,⟨Z467,(R u57 Z1248 57),Z2414,Z3982⟩,⟨Z699,(R Z1521 u26 26),(R (R Z2800 u114 114) u126 126),Z699⟩,⟨(R u1 Z819 1),Z1638,(R u57 Z3118 57),(R u1 Z819 1)⟩⟩,⟨⟨Z247,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3645⟩,⟨Z523,(R Z1366 u155 155),Z2485,Z4034⟩,⟨(R Z728 u143 143),Z1558,Z2837,(R Z728 u143 143)⟩,⟨Z926,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z3258 u123 123) u125 125),Z926⟩⟩,⟨⟨(R u7 Z335 7),Z1191,(R u42 Z2330 42),Z3811⟩,⟨(R (R Z571 u44 44) u140 140),(R u60 Z1413 60),(R (R Z2646 u113 113) u123 123),Z4075⟩,⟨Z769,Z1581,Z2901,Z769⟩,⟨(R Z968 u67 67),(R u101 Z1891 101),Z3320,(R Z968 u67 67)⟩⟩,⟨⟨Z386,Z1215,(R (R Z2376 u106 106) u126 126),Z3945⟩,⟨(R Z621 u5 5),(R Z1471 u157 157),(R u37 Z2716 37),(R Z621 u5 5)⟩,⟨Z790,Z1604,(R u60 (R u57 Z3000 57) 60),Z790⟩,⟨Z1028,Z2011,Z3424,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1123 u82 82),(R u42 Z2135 42),Z3524⟩,⟨(R (R Z488 u66 66) u106 106),(R u57 Z1254 57),(R Z2432 u103 103),(R (R Z3993 u50 50) u114 114)⟩,⟨Z704,(R u90 Z1531 90),Z2808,Z704⟩,⟨(R u1 Z827 1),Z1645,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u1 Z827 1)⟩⟩,⟨⟨Z289,(R u71 Z1161 71),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3665⟩,⟨Z531,(R (R Z1389 u89 89) u123 123),(R u57 Z2506 57),(R (R Z4044 u50 50) u114 114)⟩,⟨(R u71 Z742 71),Z1563,(R Z2855 u103 103),(R u71 Z742 71)⟩,⟨(R Z942 u3 3),(R u36 Z1822 36),(R (R Z3263 u123 123) u125 125),(R Z942 u3 3)⟩⟩,⟨⟨(R u7 Z342 7),Z1196,(R u42 Z2336 42),Z3821⟩,⟨Z581,(R u90 Z1423 90),(R u60 (R u36 Z2655 36) 60),Z4146⟩,⟨Z773,Z1585,(R Z2911 u116 116),Z773⟩,⟨Z982,Z1905,Z3325,Z982⟩⟩,⟨⟨(R Z410 u137 137),Z1221,Z2382,Z3960⟩,⟨Z635,(R (R Z1495 u89 89) u125 125),(R u101 Z2736 101),Z635⟩,⟨Z796,Z1608,(R u57 Z3010 57),Z796⟩,⟨Z1051,(R u36 Z2028 36),Z3443,Z1051⟩⟩⟩,⟨⟨⟨Z155,(R Z1128 u82 82),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3555⟩,⟨Z499,(R u90 (R (R Z1335 u82 82) u89 89) 90),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4000⟩,⟨(R u7 Z713 7),(R u90 Z1538 90),Z2817,(R u7 Z713 7)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1655,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R (R Z859 u82 82) u89 89) u113 113)⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1169 71),(R u37 Z2285 37),Z3689⟩,⟨Z546,Z1394,Z2613,Z4057⟩,⟨(R u71 Z751 71),Z1568,Z2869,(R u71 Z751 71)⟩,⟨Z947,(R u36 Z1837 36),Z3310,Z947⟩⟩,⟨⟨(R u71 Z361 71),Z1201,(R u42 Z2342 42),Z3854⟩,⟨Z589,(R u90 Z1432 90),(R u36 Z2666 36),(R (R Z4153 u50 50) u114 114)⟩,⟨Z777,Z1590,(R u57 Z2922 57),Z777⟩,⟨(R Z995 u148 148),(R u37 Z1913 37),Z3380,(R Z995 u148 148)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1225,Z2389,Z3965⟩,⟨(R Z651 u69 69),Z1500,(R u62 Z2755 62),(R Z651 u69 69)⟩,⟨Z800,Z1620,(R u57 Z3014 57),Z800⟩,⟨(R Z1072 u69 69),Z2052,Z3469,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1089,(R u57 (R u42 Z2070 42) 57),Z3495⟩,⟨(R u42 Z453 42),Z1231,(R Z2404 u39 39),Z3976⟩,⟨(R Z674 u142 142),(R u62 Z1515 62),(R Z2776 u50 50),(R Z674 u142 142)⟩,⟨Z811,(R (R Z1632 u64 64) u160 160),(R u62 (R u57 Z3112 57) 62),Z811⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u7 Z1139 7),(R (R Z2194 u44 44) u171 171),Z3611⟩,⟨(R Z515 u3 3),(R Z1363 u155 155),Z2472,Z4012⟩,⟨(R u7 Z722 7),Z1555,(R Z2832 u39 39),(R u7 Z722 7)⟩,⟨Z918,(R u42 (R u36 Z1727 36) 42),(R (R Z3234 u64 64) u191 191),Z918⟩⟩,⟨⟨(R u71 Z330 71),Z1184,(R u101 Z2311 101),Z3769⟩,⟨(R (R Z568 u44 44) u140 140),(R u60 Z1404 60),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4072⟩,⟨Z764,Z1578,(R (R Z2885 u64 64) u184 184),Z764⟩,⟨Z961,(R u37 Z1875 37),Z3317,Z961⟩⟩,⟨⟨(R u71 Z368 71),Z1210,(R u62 Z2349 62),Z3941⟩,⟨Z599,Z1452,(R u37 Z2710 37),Z599⟩,⟨Z785,Z1597,(R u57 Z2927 57),Z785⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 Z1940 101),Z3388,(R (R Z1020 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1097 u150 150),(R u42 Z2122 42),Z3501⟩,⟨(R u90 Z469 90),(R u57 Z1250 57),Z2415,Z3983⟩,⟨Z701,(R u90 Z1527 90),(R (R Z2804 u114 114) u126 126),Z701⟩,⟨(R u1 Z821 1),Z1639,(R u57 Z3123 57),(R u1 Z821 1)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3651⟩,⟨Z525,Z1372,Z2487,Z4035⟩,⟨(R u71 Z733 71),Z1559,Z2839,(R u71 Z733 71)⟩,⟨Z932,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z3259 u123 123) u125 125),Z932⟩⟩,⟨⟨(R u7 Z339 7),Z1193,(R u62 Z2332 62),Z3813⟩,⟨(R (R Z572 u44 44) u140 140),(R u60 Z1414 60),(R u60 Z2652 60),Z4078⟩,⟨Z770,Z1582,(R Z2907 u116 116),Z770⟩,⟨Z970,(R u101 Z1892 101),Z3321,Z970⟩⟩,⟨⟨(R u1 Z389 1),Z1217,(R (R Z2378 u106 106) u126 126),(R (R Z3954 u50 50) u114 114)⟩,⟨(R Z625 u5 5),(R Z1472 u157 157),(R u37 Z2719 37),(R Z625 u5 5)⟩,⟨Z791,Z1605,(R u60 (R u57 Z3001 57) 60),Z791⟩,⟨Z1034,(R u36 Z2022 36),Z3425,Z1034⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1124 u82 82),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3545⟩,⟨Z493,(R Z1256 u26 26),Z2435,Z3994⟩,⟨Z705,(R u90 Z1532 90),Z2810,Z705⟩,⟨(R u1 Z830 1),Z1647,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u1 Z830 1)⟩⟩,⟨⟨Z293,(R u71 Z1163 71),Z2276,Z3666⟩,⟨Z535,(R (R Z1390 u89 89) u123 123),(R (R Z2511 u33 33) u50 50),Z4045⟩,⟨(R u71 Z745 71),Z1564,Z2859,(R u71 Z745 71)⟩,⟨(R Z943 u3 3),(R u36 Z1825 36),Z3298,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z343 7),Z1197,(R u62 Z2339 62),Z3823⟩,⟨Z582,Z1426,(R u60 Z2656 60),(R (R Z4147 u50 50) u114 114)⟩,⟨Z774,Z1586,(R u57 Z2919 57),Z774⟩,⟨(R Z991 u148 148),(R u37 Z1907 37),Z3327,(R Z991 u148 148)⟩⟩,⟨⟨(R u65 Z415 65),Z1222,Z2383,Z3961⟩,⟨Z637,(R (R Z1496 u89 89) u125 125),(R u101 Z2742 101),Z637⟩,⟨Z797,Z1609,(R u57 Z3011 57),Z797⟩,⟨Z1054,(R u36 Z2029 36),Z3445,Z1054⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1129,Z2170,Z3599⟩,⟨Z503,Z1341,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4001⟩,⟨(R u7 Z714 7),Z1540,Z2821,(R u7 Z714 7)⟩,⟨Z865,Z1656,Z3211,Z865⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1171 71),(R u37 Z2291 37),Z3752⟩,⟨Z547,Z1399,(R Z2615 u179 179),Z4058⟩,⟨Z758,Z1569,Z2875,Z758⟩,⟨Z948,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z3311 u124 124) u126 126),Z948⟩⟩,⟨⟨(R u71 Z362 71),Z1202,(R u62 Z2343 62),Z3866⟩,⟨Z593,(R u90 Z1434 90),(R u60 (R u36 Z2667 36) 60),(R (R Z4154 u50 50) u114 114)⟩,⟨Z778,Z1591,(R u57 Z2923 57),Z778⟩,⟨(R Z996 u148 148),(R u37 Z1915 37),Z3382,(R Z996 u148 148)⟩⟩,⟨⟨Z440,Z1226,Z2392,Z3972⟩,⟨Z652,(R u62 Z1504 62),(R u62 Z2762 62),Z652⟩,⟨Z801,(R (R Z1628 u64 64) u160 160),(R u57 Z3015 57),Z801⟩,⟨Z1076,Z2053,Z3470,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1091,(R u57 (R u42 Z2074 42) 57),Z3496⟩,⟨(R u42 Z455 42),Z1233,(R Z2406 u39 39),Z3979⟩,⟨Z685,(R u62 Z1516 62),Z2783,Z685⟩,⟨(R u1 Z814 1),Z1633,(R u57 Z3116 57),(R u1 Z814 1)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u7 Z1143 7),(R Z2218 u105 105),Z3613⟩,⟨(R Z519 u3 3),(R Z1364 u155 155),Z2476,Z4013⟩,⟨(R u7 Z723 7),Z1556,Z2833,(R u7 Z723 7)⟩,⟨Z919,Z1765,(R (R Z3235 u64 64) u191 191),Z919⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1187,(R u101 Z2317 101),Z3773⟩,⟨(R (R Z569 u44 44) u140 140),Z1411,(R (R (R Z2642 u113 113) u116 116) u123 123),(R (R Z4073 u50 50) u114 114)⟩,⟨Z765,Z1579,Z2887,Z765⟩,⟨(R Z964 u67 67),(R u37 Z1885 37),Z3318,(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z369 71),Z1212,Z2359,Z3943⟩,⟨Z605,(R Z1469 u157 157),(R u37 Z2712 37),Z605⟩,⟨Z787,Z1598,(R u57 Z2928 57),Z787⟩,⟨(R Z1021 u116 116),(R u101 Z1941 101),Z3390,(R Z1021 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1098 u150 150),(R u42 Z2124 42),Z3505⟩,⟨(R u90 Z472 90),(R u57 Z1251 57),Z2418,Z3984⟩,⟨Z702,Z1528,Z2806,Z702⟩,⟨(R u1 Z823 1),Z1641,(R u57 Z3124 57),(R u1 Z823 1)⟩⟩,⟨⟨Z287,(R u7 Z1149 7),Z2256,Z3661⟩,⟨Z526,Z1384,(R u57 Z2499 57),Z4042⟩,⟨(R u71 Z736 71),Z1560,Z2841,(R u71 Z736 71)⟩,⟨Z935,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R Z3260 u123 123) u125 125),Z935⟩⟩,⟨⟨(R u7 Z340 7),Z1194,Z2333,Z3816⟩,⟨Z574,(R u90 Z1421 90),(R u36 Z2653 36),Z4140⟩,⟨Z771,Z1583,Z2909,Z771⟩,⟨Z973,(R u101 Z1901 101),Z3322,Z973⟩⟩,⟨⟨(R u1 Z396 1),Z1219,(R (R Z2380 u106 106) u126 126),Z3956⟩,⟨Z628,(R Z1473 u157 157),(R Z2722 u181 181),Z628⟩,⟨Z794,Z1606,(R u60 (R u57 Z3002 57) 60),Z794⟩,⟨Z1041,Z2025,Z3427,Z1041⟩⟩⟩,⟨⟨⟨Z141,Z1126,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3546⟩,⟨Z496,(R u122 (R u90 Z1327 90) 122),Z2437,Z3995⟩,⟨(R u7 Z707 7),Z1534,Z2811,(R u7 Z707 7)⟩,⟨(R Z833 u145 145),Z1653,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R Z833 u145 145)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u71 Z1165 71),(R u37 Z2278 37),Z3668⟩,⟨Z538,(R (R Z1391 u89 89) u123 123),Z2594,Z4046⟩,⟨(R u71 Z746 71),Z1565,Z2862,(R u71 Z746 71)⟩,⟨Z944,(R u36 Z1831 36),Z3299,Z944⟩⟩,⟨⟨(R u7 Z344 7),Z1199,(R u42 Z2340 42),Z3824⟩,⟨Z583,Z1428,(R u36 Z2657 36),Z4148⟩,⟨Z775,Z1588,(R u57 Z2920 57),Z775⟩,⟨(R Z992 u148 148),(R u37 Z1908 37),Z3328,(R Z992 u148 148)⟩⟩,⟨⟨(R u65 Z418 65),Z1223,Z2385,Z3963⟩,⟨Z644,(R Z1497 u125 125),(R (R Z2748 u113 113) u125 125),Z644⟩,⟨Z798,Z1612,(R u57 Z3012 57),Z798⟩,⟨Z1058,Z2031,Z3446,Z1058⟩⟩⟩,⟨⟨⟨Z158,(R u7 Z1132 7),Z2188,Z3606⟩,⟨Z509,Z1353,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4009⟩,⟨(R u7 Z716 7),(R u90 Z1543 90),Z2824,(R u7 Z716 7)⟩,⟨Z876,Z1657,Z3231,Z876⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1172 71),(R u37 Z2294 37),Z3754⟩,⟨Z548,(R u60 Z1401 60),(R Z2616 u179 179),(R (R Z4059 u50 50) u114 114)⟩,⟨Z759,Z1571,(R (R Z2880 u64 64) u184 184),Z759⟩,⟨Z952,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z3312 u124 124) u126 126),Z952⟩⟩,⟨⟨(R u71 Z364 71),Z1205,(R u62 Z2345 62),Z3868⟩,⟨Z595,(R Z1445 u124 124),Z2700,(R (R Z4157 u50 50) u114 114)⟩,⟨Z779,Z1592,(R u57 Z2924 57),Z779⟩,⟨Z1004,(R u101 Z1933 101),Z3384,Z1004⟩⟩,⟨⟨Z441,Z1227,Z2394,Z3973⟩,⟨Z656,(R u62 Z1509 62),(R u62 Z2767 62),Z656⟩,⟨Z803,(R (R Z1629 u64 64) u160 160),(R u62 (R u57 Z3106 57) 62),Z803⟩,⟨Z1080,Z2057,Z3472,Z1080⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
