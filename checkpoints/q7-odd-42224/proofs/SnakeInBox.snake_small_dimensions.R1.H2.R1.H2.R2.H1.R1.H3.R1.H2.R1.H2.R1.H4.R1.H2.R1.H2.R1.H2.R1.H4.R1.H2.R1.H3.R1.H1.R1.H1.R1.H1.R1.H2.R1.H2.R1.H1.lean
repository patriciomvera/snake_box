import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2046170 : Store4 := (node (node (node (node (node (lf 155653) (lf 140750441922720) (lf 1753174) (lf 155653)) (node (lf 6375596059) (lf 140202833862875) (lf 6375596059) (lf 6375596059)) (node (lf 1433647) (lf 508966138500743216) (lf 1433647) (lf 1433647)) (node (lf 466985) (lf 3178789) (lf 466985) (lf 466985))) (node (node (lf 253969) (lf 7315529805) (lf 253969) (lf 253969)) (node (lf 6510092321) (lf 495453140528185382) (lf 6510092321) (lf 6510092321)) (node (lf 35737416622121) (lf 8523833435) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356244535) (lf 3293509) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1812127763) (lf 6241804357) (lf 1812127763) (lf 1812127763)) (node (lf 56628540203047) (lf 7315742763) (lf 56628540203047) (lf 56628540203047)) (node (lf 132504104607919) (lf 141304358904033) (lf 132504104607919) (lf 132504104607919)) (node (lf 96114251527134608588390430) (lf 3342687) (lf 96114251527134608588390430) (lf 96114251527134608588390430))) (node (node (lf 1269787) (lf 6510321755) (lf 1269787) (lf 1269787)) (node (lf 1400875) (lf 69826572574823) (lf 1400875) (lf 1400875)) (node (lf 34638307581975) (lf 3162383) (lf 34638307581975) (lf 34638307581975)) (node (lf 140200551833775) (lf 123156845821996) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 2483134469) (lf 1459208065542299652) (lf 1966192) (lf 2483134469)) (node (lf 10805829787) (lf 53332622934096) (lf 10805829787) (lf 10805829787)) (node (lf 7449468971) (lf 9445818464106941382832) (lf 7449468971) (lf 7449468971)) (node (lf 4501284810151336230938) (lf 3211559) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 1302673) (lf 15906611405) (lf 1302673) (lf 1302673)) (node (lf 123708011454623) (lf 62129454243913) (lf 123708011454623) (lf 123708011454623)) (node (lf 62125695672361) (lf 8188166204) (lf 62125695672361) (lf 62125695672361)) (node (lf 35738356211759) (lf 3195211) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 3691175955) (lf 753732) (lf 3691175955) (lf 3691175955)) (node (lf 15503532199) (lf 1941613) (lf 15503532199) (lf 15503532199)) (node (lf 106114751766673) (lf 141304291786976) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115691405471) (lf 3252619) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 119859250970779) (lf 6510321741) (lf 119859250970779) (lf 119859250970779)) (node (lf 12550791339) (lf 69826438291503) (lf 12550791339) (lf 12550791339)) (node (lf 104465886920854) (lf 3293455) (lf 104465886920854) (lf 104465886920854)) (node (lf 1581121) (lf 109963377180726) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4899020805) (lf 127008023060679) (lf 4899020805) (lf 4899020805)) (node (lf 12819095707) (lf 9445746397716005191840) (lf 12819095707) (lf 12819095707)) (node (lf 11879702699) (lf 811091) (lf 11879702699) (lf 11879702699)) (node (lf 12752216234) (lf 3178801) (lf 12752216234) (lf 12752216234))) (node (node (lf 3288473609) (lf 12396644407632368042000) (lf 3288473609) (lf 3288473609)) (node (lf 123708011454609) (lf 7584161833) (lf 123708011454609) (lf 123708011454609)) (node (lf 62125695639569) (lf 69827176546398) (lf 62125695639569) (lf 62125695639569)) (node (lf 69823350956063) (lf 3342667) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 10256777044239291965458) (lf 51682885648406) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1384489) (lf 7584194605) (lf 1384489) (lf 1384489)) (node (lf 132503030800529) (lf 3187075) (lf 132503030800529) (lf 132503030800529)) (node (lf 140200686117047) (lf 102265856147496) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1319053) (lf 1826911) (lf 1319053) (lf 1319053)) (node (lf 59927477755949) (lf 140203907735783) (lf 59927477755949) (lf 59927477755949)) (node (lf 104465886920854) (lf 3277079) (lf 104465886920854) (lf 104465886920854)) (node (lf 35738356162593) (lf 131953610063926) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 13422952585) (lf 181426532859980) (lf 13422952585) (lf 13422952585)) (node (lf 6509830175) (lf 7181492323) (lf 6509830175) (lf 6509830175)) (node (lf 16040452267) (lf 1007723) (lf 16040452267) (lf 16040452267)) (node (lf 4362575931) (lf 3277119) (lf 4362575931) (lf 4362575931))) (node (node (lf 5436219409) (lf 132506252353681) (lf 5436219409) (lf 5436219409)) (node (lf 160531650748420) (lf 128108608430249) (lf 160531650748420) (lf 160531650748420)) (node (lf 97318524526761) (lf 140754603065566) (lf 97318524526761) (lf 97318524526761)) (node (lf 69823216705583) (lf 3342673) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 3758358550) (lf 14564376776) (lf 3758358550) (lf 3758358550)) (node (lf 3837174995301750325256) (lf 132507057627309) (lf 3837174995301750325256) (lf 3837174995301750325256)) (node (lf 3691405331) (lf 3285391) (lf 3691405331) (lf 3691405331)) (node (lf 105015911309471) (lf 131952670539816) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 2214846487) (lf 69825364451415) (lf 2214846487) (lf 2214846487)) (node (lf 129754184655018) (lf 62129856716849) (lf 129754184655018) (lf 129754184655018)) (node (lf 466999) (lf 3326235) (lf 466999) (lf 466999)) (node (lf 292766964886405152) (lf 123158187999296) (lf 292766964886405152) (lf 292766964886405152))))) (node (node (node (node (lf 17314234372) (lf 1153027620231053472) (lf 1835104) (lf 17314234372)) (node (lf 4228112407) (lf 140202833862871) (lf 4228112407) (lf 4228112407)) (node (lf 3288719399) (lf 141303419363565) (lf 3288719399) (lf 3288719399)) (node (lf 1531963) (lf 3309861) (lf 1531963) (lf 1531963))) (node (node (lf 385041) (lf 6241755205) (lf 385041) (lf 385041)) (node (lf 10625756967207516225552) (lf 130857454854342) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 62125695688745) (lf 8523833403) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738356244527) (lf 3211591) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 369322658980085779) (lf 6174687300) (lf 369322658980085779) (lf 369322658980085779)) (node (lf 1324114369164197927) (lf 7449960491) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 106114751766697) (lf 141304358904001) (lf 106114751766697) (lf 106114751766697)) (node (lf 96114251522628260181950494) (lf 3309933) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 1270064574955216914) (lf 6510321755) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1342130966160048171) (lf 69826572574767) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 279253966913945638) (lf 3211535) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 140200551833759) (lf 1409068) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 4630814725) (lf 1630279) (lf 2080894) (lf 4630814725)) (node (lf 10805829783) (lf 53332622934048) (lf 10805829783) (lf 10805829783)) (node (lf 7449468967) (lf 1007715) (lf 7449468967) (lf 7449468967)) (node (lf 4501284810151336165402) (lf 3260711) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 11678236816) (lf 62128917192781) (lf 11678236816) (lf 11678236816)) (node (lf 12953329809) (lf 62129454243881) (lf 12953329809) (lf 12953329809)) (node (lf 35737416605713) (lf 8188035132) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356211743) (lf 3244363) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 5838659603) (lf 1761367) (lf 5838659603) (lf 5838659603)) (node (lf 127005875314855) (lf 7584194667) (lf 127005875314855) (lf 127005875314855)) (node (lf 132504104607917) (lf 141304291786944) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200686117051) (lf 3187075) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1319067) (lf 761933) (lf 1319067) (lf 1319067)) (node (lf 1417261) (lf 13503521126143666995246) (lf 1417261) (lf 1417261)) (node (lf 12752183462) (lf 3326223) (lf 12752183462) (lf 12752183462)) (node (lf 35738356260921) (lf 117659958689846) (lf 35738356260921) (lf 35738356260921)))) (node (node (node (lf 2751602697) (lf 15436677319) (lf 2751602697) (lf 2751602697)) (node (lf 12819095703) (lf 9445746397716005126304) (lf 12819095703) (lf 12819095703)) (node (lf 11879702695) (lf 679987) (lf 11879702695) (lf 11879702695)) (node (lf 12752216218) (lf 3309873) (lf 12752216218) (lf 12752216218))) (node (node (lf 5435957257) (lf 12396716465226405969936) (lf 5435957257) (lf 5435957257)) (node (lf 1400999) (lf 62129453998121) (lf 1400999) (lf 1400999)) (node (lf 62126769446929) (lf 69827176546366) (lf 62126769446929) (lf 62126769446929)) (node (lf 34638576148527) (lf 3178833) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 118209782210711) (lf 47834259308566) (lf 118209782210711) (lf 118209782210711)) (node (lf 26940786663433) (lf 7315497005) (lf 26940786663433) (lf 26940786663433)) (node (lf 132504104607889) (lf 3195139) (lf 132504104607889) (lf 132504104607889)) (node (lf 140200686117039) (lf 117659019165736) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 120957017735308) (lf 69825498701915) (lf 120957017735308) (lf 120957017735308)) (node (lf 3984766962290204688420) (lf 140203907735727) (lf 3984766962290204688420) (lf 3984766962290204688420)) (node (lf 35737953558569) (lf 3326231) (lf 35737953558569) (lf 35737953558569)) (node (lf 292768064666533936) (lf 139650191573046) (lf 292768064666533936) (lf 292768064666533936)))) (node (node (node (lf 1207006482650996740) (lf 15705260236) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 53330676293663) (lf 495453140528414790) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226791) (lf 1007707) (lf 12819226791) (lf 12819226791)) (node (lf 4094124077) (lf 3350935) (lf 4094124077) (lf 4094124077))) (node (node (lf 11879587985) (lf 712787) (lf 11879587985) (lf 11879587985)) (node (lf 1368103) (lf 1925227) (lf 1368103) (lf 1368103)) (node (lf 106114751783085) (lf 140754603065534) (lf 106114751783085) (lf 106114751783085)) (node (lf 69823216705567) (lf 3211615) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 3758276616) (lf 6376104027) (lf 3758276616) (lf 3758276616)) (node (lf 3837174995301750308872) (lf 1957999) (lf 3837174995301750308872) (lf 3837174995301750308872)) (node (lf 3959840787) (lf 3326211) (lf 3959840787) (lf 3959840787)) (node (lf 140200551866551) (lf 100067101294636) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 4228128799) (lf 69825364418591) (lf 4228128799) (lf 4228128799)) (node (lf 1062946280693907596) (lf 508967238281003088) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4362543145) (lf 3178785) (lf 4362543145) (lf 4362543145)) (node (lf 141300197744817) (lf 1572928) (lf 141300197744817) (lf 141300197744817))))) (node (node (node (node (lf 2483101701) (lf 140750441808032) (lf 139653010145376) (lf 2483101701)) (node (lf 6375596055) (lf 140202833862815) (lf 6375596055) (lf 6375596055)) (node (lf 4228259887) (lf 141303419363505) (lf 4228259887) (lf 4228259887)) (node (lf 34638710399003) (lf 3326245) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 385055) (lf 7315497029) (lf 385055) (lf 385055)) (node (lf 12953329823) (lf 1908841) (lf 12953329823) (lf 12953329823)) (node (lf 62126769446959) (lf 7315628093) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738356244511) (lf 3260743) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 1237015) (lf 753746) (lf 1237015) (lf 1237015)) (node (lf 11745435815) (lf 7181459499) (lf 11745435815) (lf 11745435815)) (node (lf 97318390276241) (lf 141304358772929) (lf 97318390276241) (lf 97318390276241)) (node (lf 106115691405495) (lf 3285391) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 12550660251) (lf 761947) (lf 12550660251) (lf 12550660251)) (node (lf 102816082665643) (lf 69826438324327) (lf 102816082665643) (lf 102816082665643)) (node (lf 279253966913945622) (lf 3244303) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 9371810785588483047582) (lf 131952938975276) (lf 9371810785588483047582) (lf 9371810785588483047582)))) (node (node (node (lf 1122313) (lf 56630687899719) (lf 139654083887216) (lf 1122313)) (node (lf 12819112095) (lf 53332488618016) (lf 12819112095) (lf 12819112095)) (node (lf 7449600047) (lf 1007699) (lf 7449600047) (lf 7449600047)) (node (lf 4501275802401721630746) (lf 3244331) (lf 4501275802401721630746) (lf 4501275802401721630746))) (node (node (lf 1187857) (lf 62128917192777) (lf 1187857) (lf 1187857)) (node (lf 15100813457) (lf 7047274569) (lf 15100813457) (lf 15100813457)) (node (lf 35737416572945) (lf 7248511036) (lf 35737416572945) (lf 35737416572945)) (node (lf 69823350956087) (lf 3260747) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 3691241495) (lf 52232641372183) (lf 3691241495) (lf 3691241495)) (node (lf 15503646887) (lf 7315742765) (lf 15503646887) (lf 15503646887)) (node (lf 132503030833297) (lf 141303352131776) (lf 132503030833297) (lf 132503030833297)) (node (lf 106115691372719) (lf 3219847) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1269901) (lf 15101305051) (lf 1269901) (lf 1269901)) (node (lf 59926403964965) (lf 13503584176538450182190) (lf 59926403964965) (lf 59926403964965)) (node (lf 12752183446) (lf 3211543) (lf 12752183446) (lf 12752183446)) (node (lf 35738356260897) (lf 123157516910646) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 4899282953) (lf 468418346611146760) (lf 4899282953) (lf 4899282953)) (node (lf 1318945) (lf 9445746397715736690848) (lf 1318945) (lf 1318945)) (node (lf 12819243183) (lf 67076786634802) (lf 12819243183) (lf 12819243183)) (node (lf 104466155389082) (lf 3195187) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 3288604689) (lf 123709085556881) (lf 3288604689) (lf 3288604689)) (node (lf 1392806) (lf 7047028777) (lf 1392806) (lf 1392806)) (node (lf 91882494582086001678942224) (lf 69827176415294) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 34638576148511) (lf 3211601) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 14362591383) (lf 122060220711062) (lf 14362591383) (lf 14362591383)) (node (lf 3837174995301750325284) (lf 13429734148749316948012) (lf 3837174995301750325284) (lf 3837174995301750325284)) (node (lf 8855301943827497287824) (lf 3227907) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 140200686117023) (lf 123156577386536) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1302559) (lf 69825498701911) (lf 1302559) (lf 1302559)) (node (lf 3984766962290204688396) (lf 1974385) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 4362543159) (lf 3195163) (lf 4362543159) (lf 4362543159)) (node (lf 292768064666533920) (lf 1523770) (lf 292768064666533920) (lf 292768064666533920)))) (node (node (node (lf 11611021453) (lf 1679437) (lf 11611021453) (lf 11611021453)) (node (lf 4362346513) (lf 495453140528414758) (lf 4362346513) (lf 4362346513)) (node (lf 1450033) (lf 1007675) (lf 1450033) (lf 1450033)) (node (lf 4362575917) (lf 3178821) (lf 4362575917) (lf 4362575917))) (node (node (lf 14027202705) (lf 745555) (lf 14027202705) (lf 14027202705)) (node (lf 30239724216359) (lf 7449976939) (lf 30239724216359) (lf 30239724216359)) (node (lf 132503030849709) (lf 140754602934462) (lf 132503030849709) (lf 132503030849709)) (node (lf 69823216672815) (lf 3277151) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 30788473241608) (lf 4501428942933745877018) (lf 30788473241608) (lf 30788473241608)) (node (lf 96768366002312) (lf 69826572574827) (lf 96768366002312) (lf 96768366002312)) (node (lf 1378133375436873746) (lf 3350935) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 140200551866543) (lf 109962706092076) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 6375612447) (lf 12913153249393756520478) (lf 6375612447) (lf 6375612447)) (node (lf 129753983303820) (lf 508967238281003056) (lf 129753983303820) (lf 129753983303820)) (node (lf 4362543145) (lf 3211553) (lf 4362543145) (lf 4362543145)) (node (lf 106115624206496) (lf 139650862661696) (lf 106115624206496) (lf 106115624206496))))) (node (node (node (node (lf 4630585349) (lf 4899512325) (lf 1884262) (lf 4630585349)) (node (lf 3468267126628559306774) (lf 1843297) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 7449485359) (lf 9445818464107210014928) (lf 7449485359) (lf 7449485359)) (node (lf 4501284810151336230954) (lf 3162407) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 148437157003280) (lf 7315628109) (lf 148437157003280) (lf 148437157003280)) (node (lf 15100813471) (lf 7584161895) (lf 15100813471) (lf 15100813471)) (node (lf 26941055115281) (lf 8188166236) (lf 26941055115281) (lf 26941055115281)) (node (lf 69823350956091) (lf 3162443) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 2080563219) (lf 671812) (lf 2080563219) (lf 2080563219)) (node (lf 12282306727) (lf 16040943787) (lf 12282306727) (lf 12282306727)) (node (lf 132503030833321) (lf 141303419248833) (lf 132503030833321) (lf 132503030833321)) (node (lf 106115691405487) (lf 3309935) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 14698373275) (lf 794717) (lf 14698373275) (lf 14698373275)) (node (lf 12550774955) (lf 69826438324271) (lf 12550774955) (lf 12550774955)) (node (lf 279253966913847318) (lf 3260687) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 9371806279240076607646) (lf 139649520484396) (lf 9371806279240076607646) (lf 9371806279240076607646)))) (node (node (node (lf 2751537157) (lf 179226167279687) (lf 2751537157) (lf 2751537157)) (node (lf 10671579287) (lf 8302034753247350751392) (lf 10671579287) (lf 10671579287)) (node (lf 4058562945784431853606) (lf 1007667) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 4501284809600976371738) (lf 3309867) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 2214731785) (lf 62128917192721) (lf 2214731785) (lf 2214731785)) (node (lf 15101075617) (lf 7047274537) (lf 15101075617) (lf 15101075617)) (node (lf 62126769446953) (lf 2089087) (lf 62126769446953) (lf 62126769446953)) (node (lf 69823350956079) (lf 3293515) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 5838921751) (lf 51682885648454) (lf 5838921751) (lf 5838921751)) (node (lf 1035927981531660455) (lf 7584194637) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 106114751733905) (lf 3162371) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115691372703) (lf 94569274638376) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1810587) (lf 15101305037) (lf 1810587) (lf 1810587)) (node (lf 59927477723179) (lf 140203907735787) (lf 59927477723179) (lf 59927477723179)) (node (lf 12282282134) (lf 3227927) (lf 12282282134) (lf 12282282134)) (node (lf 35738356228129) (lf 1490998) (lf 35738356228129) (lf 35738356228129)))) (node (node (node (lf 110512261177481) (lf 876621) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362346527) (lf 9445746396616225063072) (lf 4362346527) (lf 4362346527)) (node (lf 12819226795) (lf 1040507) (lf 12819226795) (lf 12819226795)) (node (lf 12550750362) (lf 3162431) (lf 12550750362) (lf 12550750362))) (node (node (lf 5436088337) (lf 132506252353737) (lf 5436088337) (lf 5436088337)) (node (lf 24741763391493) (lf 132506789404873) (lf 24741763391493) (lf 24741763391493)) (node (lf 91882494649641645491191824) (lf 140203773386943) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69823216705591) (lf 3244369) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 2147663880) (lf 123709622509769) (lf 2147663880) (lf 2147663880)) (node (lf 3837174991453258285064) (lf 132507057873069) (lf 3837174991453258285064) (lf 3837174991453258285064)) (node (lf 3959873587) (lf 3252619) (lf 3959873587) (lf 3959873587)) (node (lf 105015911309487) (lf 1376296) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 2214846491) (lf 69825498701855) (lf 2214846491) (lf 2214846491)) (node (lf 96768634470540) (lf 62129856946257) (lf 96768634470540) (lf 96768634470540)) (node (lf 3825655849) (lf 3277083) (lf 3825655849) (lf 3825655849)) (node (lf 292768064398032928) (lf 109964048269376) (lf 292768064398032928) (lf 292768064398032928)))) (node (node (node (lf 13758505101) (lf 6241787981) (lf 13758505101) (lf 13758505101)) (node (lf 6509830161) (lf 468430992672604198) (lf 6509830161) (lf 6509830161)) (node (lf 35737416622125) (lf 8523833451) (lf 35737416622125) (lf 35737416622125)) (node (lf 1564735) (lf 3227973) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 679955) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 56628540153895) (lf 7315742819) (lf 56628540153895) (lf 56628540153895)) (node (lf 132503030849705) (lf 140203706269886) (lf 132503030849705) (lf 132503030849705)) (node (lf 69823216672799) (lf 3318163) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 3758358536) (lf 1810525) (lf 3758358536) (lf 3758358536)) (node (lf 127555161366694) (lf 62129856929839) (lf 127555161366694) (lf 127555161366694)) (node (lf 1499191) (lf 3326221) (lf 1499191) (lf 1499191)) (node (lf 140200551866527) (lf 117659287601196) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 2080595991) (lf 12913288357932669026334) (lf 2080595991) (lf 2080595991)) (node (lf 129754184654988) (lf 508967238012370992) (lf 129754184654988) (lf 129754184654988)) (node (lf 532537) (lf 3326241) (lf 532537) (lf 532537)) (node (lf 140750441922736) (lf 1638472) (lf 140750441922736) (lf 140750441922736))))))
set_option maxRecDepth 524288 in
private def p2046170 : Prog := (q (q (ReplayFast.packedGroup 6 0xc740c0838d07f60ecc165832508060bec2088245068a034c11e823f0816057c1d8847708f60dcc1ae80510026016a1d9c3fb0832011e18e832704ca0e3402342ed863a06041c68267064e0b2c085c46105da0264085438d84d60b7e167832681a70c740cd82df05960c941248245062608f411f818107620d441bf839d01a60ace009813100b6123c24682b281a7060406980a3091e01e421b42df863a0c9c13282df026200dc18042df81a6010a091c07b00ee063a069c18102460c340dd807b00f2016c069816705be0fb2085c24908da107c1a8812302160e7424742b386aa0d3c1a9838d070202e4159812302620d8c07183b285f709141b0823d06a20e72176c46d076d0b7e1a283f2808f060402f8013001e10ec16f804704320e541a883c707460ed41ce823104120bec18082470846048c0698311041e0a7c17643b3810601fc0c740478302017c009800f00b210ec023812308fa1274041807f069e0e741d982090462091c17d83130921123e246820888330c74193826704ca09ac2018345081611dc23d830d006e106221fc23d04890ede1a8839d06c310ec02f8249001e082216fc18108ee10ec02f81bb002610fc20c404383020c0417e803705be01e403b843700b608c400783b706aa056c11f804285bf028c186837d05be0e52023c30105fa08c41db83b507660d541ca804705be0d82084c199025e060418e848f03f20274241832906560b3c1658265083d02fe0ab81b702c602f4191833508fe10b402480bf02120d8a0e7c205039e0802252c355075b003c1d6445b82c6116c0b244a383a20802250c09d06c901a6142828100560074034449f836a059224ec04700b110fe21f8230893708dc1494499808a05b224bc1bf037a0d8a24ac08300b1112e0cf844a81ab004c04e805e800b035400280d889270d4c1aa836305be0eaa248c2c3031d0986130828a891f06040d28097025e07da0efc1df062908b611282488217048c00a822d01b2042c17f448d801e002c06d4223848a088c123438987120eec24580c282130dd403140bf836e02fc084448b864606dc2218335091311fc13e4487812e06940fa448586c20b6c1ce837104120004007805100b5120e09081a303e506ee191847b03760162240c097010a016223fc23d04b6091212ec23d04c209cc12e4003847608fc001805083770c8c04281ba88fb0d841b1839d06a608fc12282470446082223dc07b00fa0cd2186c30d014511e61918277037511de19181b905c60cca0e7c1cf028111d608e820488e7067c1994471833e07f2237c2e1066111b611e8261048906ee0dd833488d7081410081cf088111a60d781b106c9119e170833288cb018c0c7446384e609dc20f44618026027c02f42b3802a0acc06d445f82ee017c02c80130889117611f804900850bae11f824482130c8c199818f02120b0c01383c705d508ae115841e80d301a4039445b817a111222cc3bd04f9081e1038248879b04a418043cb803a03da1e4c23906820a5a1dfc125075f0b2c20f420386ba0f020ecc14b068e080a0cac06503b206521d4c1db03210e8609d8149011a00ac032819487370b5c10d438587360e121bfc39b06fd0de61cd837886e70e6c1b9435f87360d7a10cc3bf0431009e1df8026872f0efc1d0436f87920dba0aec3cd02b90e561e683a886a70f341a9436187960d821c3c3cb072d0da61e5838684330ebc10c415d872a0572013c369004d0d861b0802686cb0d940134437830210da216c157085910d6223832a84a308ec027825085b70b6c0134003800610d41b6435386a6000a22bc2b10811106617d830105ba04c420f414d84ce0c9a08ac03b022904f60a6813d00550f16031818c86f7039c0c8405380a605b21b3c317064d09ee13d8279083d0c36013836107960dea16dc3c506cd078e16d8418839b073c0e6802a83c307840f1802a84870cac186824288ab0b442044453862e0caa228c0e701ed113e07380b4889b0c5c19a434f87960d3c001439f87920e7a151c2f105450ec61d88218889702ec0b8444984ce0912223c30d04891116026804906ad110e02781648883052409d802a86c70d8c013443f804e0ecc1e5836087570eac10c443d8142016221dc01500bd031e063816a875b02dc06d435984320d641d64439817a06cc0b14437802a016a05fc0bf02c50e9e01381c306ce0f141cc413f827e00aa0a0c153028200aa1a8c351074e086221ac3cd06a510ce18b8328886308ec128442f861e0cd2216c1b702c9075e0eb802b00ca07640c941d781ca075a108c21104a90ea61d4821883af075c0c842c5833a0f820bac17503f1077e162818e83bb07740ef802a884b0a0c19e41c981ce065a046c1c7039102260448193032e02342124139827200aa215c1d303aa00aa214c2670519109e0e2816c81f3039c07c4425822e00aa1d2c3c5074907260e4802a822b0454046802a884708ec1234375879a0dd206ec14301b90e2e1e2838a884306dc19a441f804e08641b183cd075110760b5816f0126015220dc17b03ed1066138833086d7013c02c435d804e0d741b54417814207d220ac23905250d5e001802706a60f341b1435580060d5c1aa4413800608641aa83c90755104611d8244881f0c74194435b80060d741ad4391804e04d41b083cb0721029e05680a70055) (q (ReplayFast.packedGroup 6 0x1a20b0c1770949056e16c839a80870c6c021415182f60e2206ac17b01a904fe0ac845c811300a404440e581ca064209bc35d078209fa098c08d0321049e154820d0147028c1294123838a05aa08dc0cb02dd023e168843280ab023c02a411785020cf2085c117023602d2084c10702060a72080c28306820ce2076c319059a0ca2075c2670515038e131831b0655036616580d881b704941df841f01b30c6419440d785c60b7420f40c381760a8205fc46706160a6a05cc2f901060c7c19940b78476093a051c3110535020e117822a80ef028420d4069847608fc14f83530746083a031c151027d011e187833280830624020818703120b0403183790761010e132832a804b08bc04f8428804308ec224400180020fd2005c35d05a60b3413283b08003000400582b1056a10240108003004a0ffc20181cf046e126c1f7829704e2095c1288400804b099c18e83e303360caa010c2b108120d0c1a380210806099c1f1840b0047066c2294021868e100c133814b01d60d0c205845306ce061401082bd045a0b0a010c31d08e20cca005c00108320c74010802306560ac4204841904ce0994135846505920c7415a82a5001600941fb83fd07f208dc24d81e3060d00960c0831d0712120c2438025059a107a012c41f02120f9a005c2c9055e0ad4005402380020ac41134021856a0abc1588419063a03ac195832904ce099413582c908120fec113800b05860424205400b854a0ffc2038403046e0bc4183400180020fd2001c14b0409000605f80ed000200940c0800103d20c74001832b048a09240cd823d047e089416182bd008e0fbc0058023004200b4009846100b6017c01a80d903820584199400b8086003c246800b00b6035c0268103026d011e09384730401010e02381b306ad000e00081e9063a0c94133826504d6000c1668181016d000e0c0807705860af415f82c1008601a4011802d0026016c02f8037006a070412e800280d306040f48083001e017c051830d06fa0404173837500d2018c0ab818c810706040da835680ef06040dd818a8087056c11f8314804b0b3c16882cb03d2060418e8043021609141248313047a08fc1a88025073a0aca012c181072a08641a8837d071e0e741b080a3004a038c091404383020b3c16882cb03d20c74192826704ca08641ac8043071e0e0c1bb80230042004c09880db01c602e41e2848d048d010e1ca808300860df412380a3062601ec03b818880870e541be81810106010c00780a300f2016a021c39506a2020c1be839d01460d6c1044001863a0ca4193819b04ce09941358043018606040dc80230042004c1ca821906b2016c02f836d071e0e0c1bb803501b6036407180b900021234031824708460c4c0288161031d06e60f481b90302062c0ef81570872107a0efc0690202107a0dac10105ce06cc03440c3830206d40118021005a004c02d805f006e00d406c81c10006055c245816100920eec13e83328007060406c80db00060854120848d01720e041b4834f0186056c14c8314800706040018001091a091c211831100a20dc41d2838b041e030c172829a800702e40018383048e0e5c10441c18302036c0f481c1091a108c2058403080210ac21241c181720e041c3834f02b608fc02480410382077a0dac18103d20edc0c581b5020201a40ecc157087101a609383f307e20f6c1f6806903b2105421541b382ae06cc22d418b83020d6c0c5837f82ae013424f435b830210dc03c843a808f055c02341b5830207a41d9418b824e0fc41ed83f307da0fa40ec81d300d2126a093c4a3040a0f9c0a5840c808f06d422d4043863a0c9c135826504ce07a40238475008503b618e818b08320caa05bc3b108da0dfc009812701b603b405b835b02b60634020805a88db0ec40c0808300f201ec03b805b0312003c0ad835a86ff0ec41bf80a30107060402f80590876020a084c2bd0211062e23283fb03020c941c48483090e09ac132841f04ca0c9418e82bf058206041b282db06ee0f14123831502b60d54031800f091a062c0f8805e878b0c4c11f83c488cb0c74194841983320fea1e3c26708a50f0e223832681a704840d781f2817f0fd406980be85ab07340fe40bf863a089c05f83c7065509760db8332817f10640cd8325017e0b5209bc027072604da0c2c31d04e609740c2844c85ab0914124823d044a0b0e10c83c305a902fe20c8325063a02fc1614217868e100a05fc21703020914124841108c208fc2048343081611e417380bf06ca12141b78051086d106618e8327078f099c161c403068e102213ec2c306ea1192113c22707f506e61ca83bb07620dfc0c081bb083e028c0dc805900be0cd4007827d0096104a1dbc18103760edc173c1b905ce0cca1dbc18107670c3417dc43b00be003c23e422783020c740cc848306520cac133822704ca0bec243841f071304b41b9c09d03f10bee18e82bd021210242018341081504260d3833281a7042406942ed85ba0cca029c1fd00a61102069c31d071a034c194832b05a20b2c133826505d9020e007818107620d441b9839d0412091c2118313047e0bec0288083070b01fc0c442fb8026003c22d81b50366107a176c18107f6100c1d88395068a0e1420584770376107c009813100be036c06c803701720bfc24682e1048e0c4c1c440d385da) (ReplayFast.packedGroup 6 0xcf419d811704e20bbc195825f04d601840fc809500020f2412c809504720154014821b07a6007c0084061808602b401682f5000203441c84055893210c2023c07b092900d61a0833d06760a1407b403182fe03b4023401b802e06841f7401780120fd2008c063002d0026004819d033e002c00d8009033e00c4008828703da07a4075827103260cfc19e834d06060c1403680fe8063067c0048191033a00d40cf800903260194030801103da07ac0d481ab0062099c015802d06c604fc0b98352806303a40c84011801206740cf800b0036067c0048011033a0152008c19f032601ac0cf800903d607b40d481ab06d6064c032817700c206440ce813f06f60b141ef8283067e0464163821b04de00ac016823506ca0a3c1aa825700be00441ee4009833e0024018805583220dec01ac3db016605aa018c009006207bc050809d012e067c00581a9008600d409b8250806b028404b837b0086002c01a80150135002601880a1033e002402180ed00ce01dc0c9824b00aa04f41f740098016102c03c803103e2028404e819f032600241f58055027900260cf840302ee06440708283084a0cfc1a082c70436087402180ed07620d7c22a800880f300c404e80970352010c076841f00cf09ac033401b86f60f9a004c0f501e6002400d403182fe00c203bc00b0356094413f83950775019e169832c8063019c0fc8031001604ac03b8183092a0e9a03bc1ab008603b403b8243065a08940684077825609ac20f403182fe00c4033c10503f100c624a8183001600c406a83a7006205d40968059026a1112018c183001600c40e1839905b605c40fc403182ea017c02180310722005406d404b80860cac1968243063208941ac403587ce0f841f283df0682109200ac26b00f1002e062817f002a002c0d383f4801703140bf800b002b07d404b81f3006a0c5c2298433066609941358107057a107a005c00b0029011e04780ed00ce07e200ac015008e031421982c907c6051c07c4015802a002e025809d035e06c4062800a809706bc0d880c502fe07e4095800b88a6002c2194015802a060c04080c508a609ac1328433062e03f40d781b1050e107c16d82bf057a0ef419884890476108c18a817d035e05fc03b839f009610dc02d80070411012e0d881ad02fe012c04140fd82a205f2040c0c502fe07e402f8031035e06c404082fb0721031607e803f83320fd200bc017007d02d606280b481fb067401940d3833a0f8a05ec26b0585020617a804680730b8c05e803880ff020403f842f02c9034608f819d02c501ce16e8188808f102418b817f008e1134199838d05ba0b8c068848100e5034604e813303ed011e023819f065e031c0b7409b81b2107c06d837280e711fc20f40478812011c039819900660fd2039c31702fe0f5c194807308a603f416582cf035e06c4132808f813a107a041c15101a605741b14077812e1282028c3170665011e0ce808e802b00542014033800a0f8a013c07101fd00560bf8015004e099c0a280a1051a00cc0b4402780ee03440508026802b011c04d81a7002a05f41e8401584ce0c5c05081af0362053401082eb02aa0a34110808308c206bc0d881ad08d20d741b783b900a2005411940838596020a023c04700ef067420b40478142011c013c31704ce0cd41398026808f0c5c1338335066601dc090812d0142053415e846304420a32013c047004d05f600283ce82e7017c003824882e300c402f416985d606c40d6846906de014421e416381da019a09ac00f00bd009e0138332817f0c84139833481730b8405f409b833a0f1a023c2770135009e0fb828d020e009a01cc04702c5009e01c802701720e4c09a415b862e0e3406b415584e609820a2c275078e099c22681ed051504f60b880b30321026e04d828a80830e14020413984ae0a52097c2f102010456066841c81fb04bc0fc40fb856e0a8a07bc2f30055039e022844a819f067c0b4409182f2110a03cc2cf065901ce09781f280df0b4419440678256107a002c067028a0f5c033800500dd019e073809100ce01cc0ca80cf00f2067c1bd40cf827a0b6407d407981ce01cc1d4840908160c5c233840680e7019c073809106f6114408a8079027203f4032807280f3039c04880f7016a044c067406781ce024407e809101ce03dc1d0806707f501be0c283fa80cf019c10d82d708120244073819700ca04e41eb800500ce086c04880e7032e019409c837b05ae062c0f482c901ce065c0cf80f7016a01e4085803b007a00b406783a9069601bc097817d03ee0c0417e8155052609c4226840a82ab0aec0aa831706ce0cd4171847b043e096c20f4155830e101203cc0f7016a044c0aa4005831a06140a2806701ce02441f780f701fa02d40ad811302aa00b420480e7016a02ec07e82c901ee04740b98191033e063c187815908ae059c0fb8005064e0e3417e807904ca124a0c7c0e70322067c05a80bb02e6058a0c6c0e7019a02d2039c22900e50246048837a828b0324227413988a2051409c409181ce007404681dd032e02440eb810b03c9062e1eb840705561022033c0670391062617b82e3051a0a2404f8462830f099c1e1418581ce0e841e5813082f7099c124410d866a0434198417780ce064a019c03300bd05be20581ad07dd005600a805c81b704cc06d40698622))) (q (q (ReplayFast.packedGroup 6 0xcc133817b007e111c17583c3086a104411280f1059a11540778401072a104c03c8059000e081c026827100b6017c1ff8045013e01ac20f849701820ba4087400b800605e400483f5000a0fec0478093042e102401f803300160f5c03d8019005a053c0fe819f00a211340ad80850021006604580650055002e0bc831708aa0c9c2048457003e04a405c8027075a00bc22f804f086200dc0534009800a0fec001800b042e102418e8093036e119c004818302be023c021800507f60f5c06181fd00c6042c06480df01ba012c00c400b8012000c00283fb001600141fd83d7063a102404e80170186053416480bd00e2007406c81fc8013060c0bc815f000600141fd80090802020c01080928013000c00283fb0012006c005c0790046002a00dc179001207641bf831d081202640698025007e107a004c00304960c740bc800507f6085c0498409036e0dfc00d4003800a0fec0018029062e00d40cf800907ea071404683ef005a05e4055804d006202fc02884090132035a004c0290012000c0118035001200141fd83ef039a02c405581cf08a900d60048005006a0fea014c009000600141fd804107de05e4014803583fe080401d803507ea02240248130806b02c4052814108a900a600283fb033e03541fa819b063a055c05880e300ce0592004c00507f6002401480d9016e02ac1024029800a0fec0ff8201014a032a004c00507f600241f780cd014a02ac06580b48013000c00283fb00160fd401a800507f6002404480ab0055002e0db800b017e061c0bd8267044a0af403982c2800700141fd8029007a067c03f8003040a033401a8409016e032c1f783f501b201d418e81570122006e00d809b01030e3404a407f800a023c1fd403d83fe080406280ae805300141fd80e1000a0fec01480d501b2036c1fa8097040a050422a80b0805302041f7819f000a0fec0218029011a102404b80a9040a097c01e807e810300141fd80ad08aa020405883f481c3023c100404181a2010206cc0db01b200aa021c04307e90276197809c81bb0cbc0f340938126102a06dc1d5081503660e9840a81ab072c20540d183a2102a03cc3430815016603c8058808301040b540b985ba011a050c0a1078e02b610b80ac81070fd4200808307dd0126088802a8053085c0688028805f099418b838d075600140b08159009200bc05c40d386320b2c0a6407f80fe1132021c1790085034604680970061033e16480bc819b11ac1f14035806a0f8a004c00907c5000e00183e280a7014c1f140cb88820f8a064c0dd07c5007600e83e2818b04ec1f140c382860f8a05ec0ff07c502de0a483e2810307140918081084d026e18f82ec808302040b64023808209a40114041833606dc0ab831d02f202c40718040808f0b4417e402f808e00ba04cc26905bd025601f80b680b3043402c8362810f052c1f1405d806e017203fc2710135013604c81bf00990106020842c809b013403f8277010d00a610b8201005207fa040c08103fd00a604a8140803300a400c4059851600dc144402f80b200bc02d40b9862e1134199816505ba021405bc35908b1028e17080a30172039c15040b5839a07fa058c19b081d02be04a8097005502b604781ce81530b441b3402f805e0c32053c23b044609ea050c00507f50276143834881370a4c20140978162100a04ac0a90805024e1a28402811f02bc2014043862e055c0cd81b7085a10cc021806780ce0102045c08d032501de17082a7041a030c03b4083809e10b2040c2010226022c01d802a80f703a405a407984ee11ec1454077841a0ab41708127008a033c05c406f8236101a036c115080d01ae108840680c703242034061819a101a02ac0cb080d012e15c8406807f099421f4017863a005a01cc1c5032100d6102820102920232018c201040a054c046402785a20f3200fc1bd0071006e1918420802f066c037401585920d9a008c07d00b1002e191825c8013071c0724005800a00fc0044005800a034c004c00b081605fc00a801b08060044031806b012e025400d802700160d0400b80b70416104412f8009080e03ec12c83c9006900260318009003d005e021827104fe00c41de825f0095002601381db068200240f9811d002201ac04b809505ea104400b825f00c200c4000833700aa04241528309047200d200fc34100c6009c00f833c804f006c004800b00d6025c04e81f30086018c01383ee80c71004008c011002b00240fa81f30086025c04e840901b20054092841e8023018c097801080c7006c20140118682040421282f30022029c031401185e60a0c1a0821304aa024c008802a806b078401a406b801207d2031c341046e0a0c09c406180860c2c14c832b017a0ca202ac00903ea07cc04b809d002e0e42018c49b04b20a42013c04f04a2059c13f81030405006e00484168023029c20a826d00220bbc10d401780ce010c0684011814e09bc20a40098012002c20540098012067c00d801703460694008831d033205fc021832b0652097c133826b059200c401381f9012a000406383d4804f0f8408e80c707aa009c000401f84e20152008c01f013a0254008831d0332018402180d9002a107a030c32b04be000406383d8803f06640bf81f900220c740cc804306560ca4135840902660eba008c31d033205fc1a08035084a) (ReplayFast.packedGroup 3 0x6000825f019e0d9a007c00b000a0fec004808f0006024c18b82170812001c1f781fd00a60474061840107ae060422b838d001e0b8423780a300ee0bf417f8279049a0b2c1ca83b50462004c02e400f800a0fec029806c801700141fd8009011e000c10b84090126001c1f7800b03fa0474007806102d5003e15382e1008d002e00283fb038a005c1fa4009800e0fbc001800507f6002404e80a104ce002c0cd83f5024602cc01c400b810e005405e8071003a0b52004c00707de00141fd80d102d602ec0b68045000601e420480c700c20f5c1538181086e016c00780690891001e001800b000a0fec00483f502f2)) (q (ReplayFast.packedGroup 1 0x1c1f78009001600141fd800f03f60734049821708120c5c0cf846700da092c00e81c5011e113404d800107ae015403780810192011403e800d00ad) (ReplayFast.packedGroup 0 0x6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2046170 : (runProg 5 (evenMask 217) (s2046170,get4 s2046170 0) p2046170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h44 h50 h58 h59 h64 h74 h90 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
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
  have u78 := (R (R (R Z3974 u14 14) u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u60 := (R (R (R Z4155 u50 50) u114 114) u124 124)
  have u62 := (R (R (R Z4156 u50 50) u114 114) u126 126)
  have u73 := (R u90 (R u78 (R u74 Z472 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z478 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z483 74) 78) 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R Z3954 u50 50) u76 76) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have good : Claims4 f s2046170 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1655 u92 92) u94 94),(R (R Z4141 u50 50) u114 114),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z2411,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1129,(R (R Z2885 u64 64) u184 184),Z1129,Z1129⟩,⟨(R u60 (R u12 Z1414 12) 60),Z3488,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1908 37),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u12 Z777 12),(R (R Z2619 u59 59) u179 179),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1187,(R u57 Z3117 57),Z1187,Z1187⟩,⟨Z1554,Z3639,Z1554,Z1554⟩⟩,⟨⟨(R u1 Z398 1),(R u42 Z2122 42),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z935,(R u37 Z2710 37),Z935,Z935⟩,⟨Z1217,Z3298,Z1217,Z1217⟩,⟨Z1578,Z3757,Z1578,Z1578⟩⟩,⟨⟨Z599,(R u42 Z2330 42),Z599,Z599⟩,⟨Z1023,Z2811,Z1023,Z1023⟩,⟨Z1358,Z3382,Z1358,Z1358⟩,⟨Z1597,Z4010,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1735 u33 33) u50 50),(R (R Z4154 u50 50) u114 114),(R u1 Z41 1)⟩,⟨(R u71 Z733 71),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1145 7),Z2910,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1470 u157 157),Z3500,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1939 101),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z794,Z2653,Z794,Z794⟩,⟨Z1195,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1195,Z1195⟩,⟨Z1558,Z3663,Z1558,Z1558⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u81 Z947 81),Z2753,(R u81 Z947 81),(R u81 Z947 81)⟩,⟨Z1222,(R (R Z3311 u124 124) u126 126),Z1222,Z1222⟩,⟨Z1582,Z3854,Z1582,Z1582⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R u62 Z2343 62),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u81 Z1060 81),Z2824,(R u81 Z1060 81),(R u81 Z1060 81)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3388,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z1606,Z4038,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z1799,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z745 71),Z2484,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1158 71),(R u57 Z2926 57),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3545,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z2033 u39 39),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z804,(R u60 Z2665 60),Z804,Z804⟩,⟨Z1201,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1201,Z1201⟩,⟨Z1563,Z3670,Z1563,Z1563⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z970,(R u62 Z2768 62),Z970,Z970⟩,⟨Z1227,Z3318,Z1227,Z1227⟩,⟨Z1586,Z3983,Z1586,Z1586⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z2382,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1091,Z2837,Z1091,Z1091⟩,⟨(R (R Z1393 u89 89) u123 123),Z3427,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1614,Z4046,Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R u12 Z765 12),(R u57 Z2499 57),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u71 Z1171 71),(R u62 (R u57 Z3110 57) 62),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z1504 62),Z3610,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨(R u7 Z344 7),Z2057,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z889 u17 17) u26 26) u50 50),Z2683,(R (R (R Z889 u17 17) u26 26) u50 50),(R (R (R Z889 u17 17) u26 26) u50 50)⟩,⟨Z1209,(R (R Z3258 u123 123) u125 125),Z1209,Z1209⟩,⟨Z1568,Z3696,Z1568,Z1568⟩⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140),(R (R (R Z2273 u76 76) u106 106) u124 124),(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140)⟩,⟨(R Z995 u148 148),Z2795,(R Z995 u148 148),(R Z995 u148 148)⟩,⟨(R u57 Z1251 57),Z3324,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1591,Z3995,Z1591,Z1591⟩⟩,⟨⟨(R u7 Z710 7),Z2394,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2869,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z3449,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨(R (R Z1632 u64 64) u160 160),Z4072,(R (R Z1632 u64 64) u160 160),(R (R Z1632 u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R Z1656 u94 94),(R (R Z4147 u50 50) u114 114),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u7 Z722 7),Z2414,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1135 7),Z2887,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1447,Z3495,Z1447,Z1447⟩⟩,⟨⟨(R u7 Z305 7),(R u37 Z1910 37),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z782 u14 14),(R (R Z2641 u113 113) u123 123),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1189,(R u57 Z3118 57),Z1189,Z1189⟩,⟨Z1555,Z3644,Z1555,Z1555⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,⟨(R (R Z943 u3 3) u17 17),(R u37 Z2716 37),(R (R Z943 u3 3) u17 17),(R (R Z943 u3 3) u17 17)⟩,⟨Z1219,Z3299,Z1219,Z1219⟩,⟨Z1579,Z3816,Z1579,Z1579⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R u62 Z2332 62),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2815,(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R Z1363 u59 59) u155 155),Z3384,(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨Z1598,(R (R Z4011 u50 50) u114 114),Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1765,(R (R Z4157 u50 50) u114 114),(R u1 Z45 1)⟩,⟨(R u71 Z736 71),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1148 7),(R u57 Z2923 57),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1471 u157 157),Z3503,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2025,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u78 Z798 78),Z2654,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1196,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1196,Z1196⟩,⟨Z1559,Z3665,Z1559,Z1559⟩⟩,⟨⟨(R u12 Z497 12),Z2170,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z952,(R u62 Z2755 62),Z952,Z952⟩,⟨Z1223,(R (R Z3312 u124 124) u126 126),Z1223,Z1223⟩,⟨Z1583,Z3866,Z1583,Z1583⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R u62 (R u42 Z2346 42) 62),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1076,(R Z2829 u39 39),Z1076,Z1076⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3390,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z1607,Z4042,Z1607,Z1607⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z748 71),Z2485,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1161 71),(R u57 Z2928 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3550,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z2034 u39 39),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u81 (R u65 Z849 65) 81),Z2666,(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,⟨Z1202,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1202,Z1202⟩,⟨Z1564,Z3689,Z1564,Z1564⟩⟩,⟨⟨Z538,(R (R (R Z2194 u44 44) u59 59) u171 171),Z538,Z538⟩,⟨Z976,(R u62 Z2773 62),Z976,Z976⟩,⟨Z1228,Z3319,Z1228,Z1228⟩,⟨Z1588,Z3991,Z1588,Z1588⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z2385,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1098 u150 150),Z2841,(R Z1098 u150 150),(R Z1098 u150 150)⟩,⟨Z1399,Z3430,Z1399,Z1399⟩,⟨(R (R Z1628 u64 64) u160 160),Z4049,(R (R Z1628 u64 64) u160 160),(R (R Z1628 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z768,(R (R Z2615 u59 59) u179 179),Z768,Z768⟩,⟨(R u71 Z1172 71),(R u62 (R u57 Z3111 57) 62),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z1509 62),Z3613,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 (R u42 Z2067 42) 57),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z917,Z2700,Z917,Z917⟩,⟨Z1210,(R (R Z3259 u123 123) u125 125),Z1210,Z1210⟩,⟨Z1569,Z3752,Z1569,Z1569⟩⟩,⟨⟨(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140),(R u37 Z2278 37),(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140)⟩,⟨(R Z996 u148 148),Z2806,(R Z996 u148 148),(R Z996 u148 148)⟩,⟨(R u57 Z1254 57),Z3327,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1592,Z4000,Z1592,Z1592⟩⟩,⟨⟨(R u7 Z713 7),Z2401,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1126 u94 94),(R (R Z2880 u64 64) u184 184),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u12 Z1411 12),Z3469,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z1641,(R (R Z4073 u50 50) u114 114),Z1641,Z1641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z1658 u92 92) u94 94),Z4152,(R u1 Z38 1)⟩,⟨(R u7 Z723 7),Z2418,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1137 7),Z2894,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1450,Z3496,Z1450,Z1450⟩⟩,⟨⟨(R u7 Z314 7),(R u37 Z1911 37),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u78 Z787 78),Z2647,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1191,(R u62 Z3178 62),Z1191,Z1191⟩,⟨Z1556,Z3647,Z1556,Z1556⟩⟩,⟨⟨Z493,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z493,Z493⟩,⟨(R u81 Z944 81),(R u37 Z2719 37),(R u81 Z944 81),(R u81 Z944 81)⟩,⟨Z1220,Z3300,Z1220,Z1220⟩,⟨Z1580,Z3823,Z1580,Z1580⟩⟩,⟨⟨(R u78 Z628 78),(R u62 (R u42 Z2335 42) 62),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1051,Z2817,Z1051,Z1051⟩,⟨(R (R Z1364 u59 59) u155 155),Z3385,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨Z1604,Z4013,Z1604,Z1604⟩⟩⟩,⟨⟨⟨Z141,Z1773,Z4164,Z141⟩,⟨(R u71 Z739 71),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1149 7),(R u57 Z2924 57),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1472 u157 157),Z3521,(R Z1472 u157 157),(R Z1472 u157 157)⟩⟩,⟨⟨Z334,Z2028,Z334,Z334⟩,⟨(R u78 Z799 78),(R u60 Z2655 60),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1199,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1199,Z1199⟩,⟨Z1560,Z3666,Z1560,Z1560⟩⟩,⟨⟨(R u12 Z499 12),Z2188,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u81 Z958 81),(R u62 Z2762 62),(R u81 Z958 81),(R u81 Z958 81)⟩,⟨Z1224,(R (R Z3316 u124 124) u126 126),Z1224,Z1224⟩,⟨Z1584,Z3868,Z1584,Z1584⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R u78 Z2359 78),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1083,(R Z2832 u39 39),Z1083,Z1083⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3424,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z1609,Z4043,Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z1844 u44 44) u164 164),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z758,Z2486,Z758,Z758⟩,⟨(R u71 Z1163 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3555,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z2052,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u81 Z859 81) u82 82) u89 89) u113 113),(R u60 Z2667 60),(R (R (R (R u81 Z859 81) u82 82) u89 89) u113 113),(R (R (R (R u81 Z859 81) u82 82) u89 89) u113 113)⟩,⟨Z1205,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1205,Z1205⟩,⟨Z1565,Z3690,Z1565,Z1565⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R (R Z2222 u105 105) u123 123),(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R Z992 u148 148),(R Z2776 u50 50),(R Z992 u148 148),(R Z992 u148 148)⟩,⟨Z1233,Z3321,Z1233,Z1233⟩,⟨Z1589,Z3992,Z1589,Z1589⟩⟩,⟨⟨Z705,Z2388,Z705,Z705⟩,⟨(R Z1100 u150 150),Z2859,(R Z1100 u150 150),(R Z1100 u150 150)⟩,⟨(R u60 Z1401 60),Z3443,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R (R Z1629 u64 64) u160 160),(R (R Z4059 u50 50) u114 114),(R (R Z1629 u64 64) u160 160),(R (R Z1629 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),Z1905,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u12 Z775 12),(R (R Z2616 u59 59) u179 179),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1182,(R u62 (R u57 Z3112 57) 62),Z1182,Z1182⟩,⟨(R u62 Z1515 62),Z3632,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩,⟨⟨(R u71 Z370 71),(R u57 (R u42 Z2070 42) 57),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z922,(R u37 Z2703 37),Z922,Z922⟩,⟨Z1212,(R (R Z3260 u123 123) u125 125),Z1212,Z1212⟩,⟨Z1571,Z3754,Z1571,Z1571⟩⟩,⟨⟨(R (R (R u12 Z571 12) u44 44) u140 140),(R Z2299 u173 173),(R (R (R u12 Z571 12) u44 44) u140 140),(R (R (R u12 Z571 12) u44 44) u140 140)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2808,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R Z1256 u17 17) u26 26),Z3328,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z1594,Z4005,Z1594,Z1594⟩⟩,⟨⟨(R u7 Z714 7),(R Z2404 u39 39),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z2881 u64 64) u184 184),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u60 Z1412 60),Z3470,(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R (R Z1653 u92 92) u94 94),Z4078,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u42 Z1727 42),(R (R Z4153 u50 50) u114 114),(R u1 Z39 1)⟩,⟨(R Z728 u143 143),Z2435,(R Z728 u143 143),(R Z728 u143 143)⟩,⟨(R u7 Z1139 7),Z2906,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1469 u157 157),Z3498,(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u37 Z1913 37),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z788 78),(R u60 Z2652 60),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1194,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1194,Z1194⟩,⟨Z1557,Z3661,Z1557,Z1557⟩⟩,⟨⟨(R u12 Z494 12),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R u81 Z945 81),(R u101 Z2742 101),(R u81 Z945 81),(R u81 Z945 81)⟩,⟨Z1221,Z3310,Z1221,Z1221⟩,⟨Z1581,Z3824,Z1581,Z1581⟩⟩,⟨⟨(R u78 Z635 78),(R u62 (R u42 Z2341 42) 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u81 Z1054 81),Z2821,(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨(R (R Z1366 u59 59) u155 155),Z3386,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨Z1605,Z4016,Z1605,Z1605⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z742 71),Z2483,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1151 u151 151),(R u57 Z2925 57),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R Z1473 u157 157),Z3524,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u7 Z339 7),Z2031,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u78 Z800 78),(R u60 Z2656 60),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1200,Z3211,Z1200,Z1200⟩,⟨Z1562,Z3668,Z1562,Z1562⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z968 u67 67),(R u62 Z2767 62),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1225,Z3317,Z1225,Z1225⟩,⟨Z1585,Z3980,Z1585,Z1585⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R u78 Z2370 78),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1085,Z2834,Z1085,Z1085⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3425,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z1612,(R (R Z4044 u50 50) u114 114),Z1612,Z1612⟩⟩⟩,⟨⟨⟨Z186,(R u37 Z1876 37),Z186,Z186⟩,⟨(R u12 Z764 12),Z2487,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u71 Z1169 71),(R u62 (R u57 Z3106 57) 62),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3606,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z2054,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z876,Z2679,Z876,Z876⟩,⟨Z1206,Z3257,Z1206,Z1206⟩,⟨Z1566,Z3691,Z1566,Z1566⟩⟩,⟨⟨(R (R (R u12 (R Z568 u10 10) 12) u44 44) u140 140),Z2254,(R (R (R u12 (R Z568 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z568 u10 10) 12) u44 44) u140 140)⟩,⟨(R Z994 u148 148),Z2783,(R Z994 u148 148),(R Z994 u148 148)⟩,⟨(R u57 Z1248 57),Z3322,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1590,(R (R Z3993 u50 50) u114 114),Z1590,Z1590⟩⟩,⟨⟨(R u7 Z707 7),Z2392,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2862,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u12 Z1402 12),Z3446,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z1631 u64 64) u160 160),Z4067,(R (R Z1631 u64 64) u160 160),(R (R Z1631 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u78 Z288 78),(R u37 Z1907 37),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u12 Z776 12),(R (R Z2618 u59 59) u179 179),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1184,(R u57 Z3116 57),Z1184,Z1184⟩,⟨Z1553,Z3635,Z1553,Z1553⟩⟩,⟨⟨Z386,(R u57 (R u42 Z2074 42) 57),Z386,Z386⟩,⟨Z926,(R u37 Z2706 37),Z926,Z926⟩,⟨Z1215,(R (R Z3263 u123 123) u125 125),Z1215,Z1215⟩,⟨Z1572,Z3756,Z1572,Z1572⟩⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140),Z2329,(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140),(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2810,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1341,Z3380,Z1341,Z1341⟩,⟨Z1595,Z4009,Z1595,Z1595⟩⟩,⟨⟨(R u7 Z716 7),(R Z2406 u39 39),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z2884 u64 64) u184 184),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z3475,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z4108 u50 50) u114 114),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2046170 ok2046170)
