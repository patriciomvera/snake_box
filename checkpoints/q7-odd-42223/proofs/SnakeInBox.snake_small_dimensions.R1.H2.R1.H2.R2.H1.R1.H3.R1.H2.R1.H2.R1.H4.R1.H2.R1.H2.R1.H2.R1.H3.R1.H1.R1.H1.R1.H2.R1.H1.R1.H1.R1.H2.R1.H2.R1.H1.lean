import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1809945 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 8412526040113757855876) (lf 14832771277) (lf 3482023)) (node (lf 14026940553) (lf 1433647) (lf 119311441764505) (lf 3539273)) (node (lf 963857191877664914) (lf 93696104730989123407855654) (lf 6913040483) (lf 98966247473176)) (node (lf 53330676293663) (lf 1441187619047669792) (lf 16040935598) (lf 125359358771296))) (node (node (lf 13221666949) (lf 1035923583082487970) (lf 12396644407632368042000) (lf 3375385)) (node (lf 29139004497941) (lf 16040583343) (lf 8265118743802991411352) (lf 3424599)) (node (lf 972865490711134356) (lf 35737953542169) (lf 1099008067021611172) (lf 100066832859176)) (node (lf 88521223381137) (lf 55531042086981) (lf 811059) (lf 88521223381137))) (node (node (lf 110511187435657) (lf 8560081976655523119240) (lf 12544200349672429731860) (lf 3440941)) (node (lf 86321931657349) (lf 106114751783081) (lf 6510321693) (lf 3457381)) (node (lf 10478164982626875768844) (lf 106115557187741) (lf 57731273498665) (lf 117659824472116)) (node (lf 93469629776035) (lf 179227241021511) (lf 2023639) (lf 93469629776035))) (node (node (lf 148437157003280) (lf 1351106279510409228) (lf 999917878962077846) (lf 3277119)) (node (lf 47830836387863) (lf 29140480991253) (lf 123710025195679) (lf 3391859)) (node (lf 6375596059) (lf 34638576148527) (lf 128108474212521) (lf 117660629778496)) (node (lf 125905692565667) (lf 128106595147913) (lf 25502367836) (lf 125905692565667)))) (node (node (node (lf 10872832132) (lf 56628540137507) (lf 15906611405) (lf 3227913)) (node (lf 7674638256168252833928) (lf 4228243499) (lf 14564384969) (lf 3260747)) (node (lf 31337759301641) (lf 104465886920854) (lf 6913024035) (lf 117657945423896)) (node (lf 35736342732817) (lf 12953575601) (lf 202317522337840) (lf 1884262))) (node (node (lf 40133852209157) (lf 57727112241161) (lf 123159329734856) (lf 3490073)) (node (lf 46732801155093) (lf 3288719401) (lf 6376087579) (lf 3162463)) (node (lf 1269787) (lf 11585104751532957909034) (lf 108203214782563847118798886) (lf 123156577386536)) (node (lf 123705863938193) (lf 125907840344261) (lf 2015476) (lf 123705863938193))) (node (node (lf 900803498022609028) (lf 1400875) (lf 1098999269854716100) (lf 3391797)) (node (lf 117108257235077) (lf 106114751733905) (lf 123709890978005) (lf 3408231)) (node (lf 103914386186389) (lf 106115557138605) (lf 7047258185) (lf 1474612)) (node (lf 55528894275619) (lf 15436792007) (lf 16577650871) (lf 55528894275619))) (node (node (lf 11678236816) (lf 130304007577771) (lf 1777753) (lf 3440961)) (node (lf 10256777031044749778962) (lf 11363446580124630417428) (lf 53332690051105) (lf 3187075)) (node (lf 10805829783) (lf 106115691405495) (lf 7181459499) (lf 1572928)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 1843393) (lf 125905692598437)))) (node (node (node (lf 4630585349) (lf 127004935774371) (lf 1712209) (lf 3162383)) (node (lf 10403094675) (lf 11879702695) (lf 123709622493337) (lf 3375445)) (node (lf 84628054252200188107210772) (lf 1107989974220062870) (lf 1603338648727339044) (lf 94568469331996)) (node (lf 53328528744465) (lf 12953460897) (lf 1007735) (lf 53328528744465))) (node (node (lf 40134926016521) (lf 89464347790445215167578120) (lf 5704933395) (lf 3359011)) (node (lf 46732801122309) (lf 3288703017) (lf 1810525) (lf 3342687)) (node (lf 120409073885339) (lf 855787295844155546) (lf 1108016365787996358) (lf 123156845821996)) (node (lf 8265006124671624773776) (lf 125908377247941) (lf 16443547861) (lf 8265006124671624773776))) (node (node (lf 9887797112474236461060) (lf 129204227498147) (lf 1761367) (lf 3522869)) (node (lf 117110136348821) (lf 3959857203) (lf 123709890928797) (lf 3375473)) (node (lf 8117414157133615939724) (lf 864795044787683484) (lf 15638257893) (lf 117659958689846)) (node (lf 55528894308389) (lf 99135754527527676485877828) (lf 2007273) (lf 55528894308389))) (node (node (lf 2214731785) (lf 130304007577765) (lf 53332287348809) (lf 3211591)) (node (lf 118207768879251) (lf 103366241058964) (lf 12986944728738332016672) (lf 3416479)) (node (lf 12819095703) (lf 106115691372703) (lf 130857723322538) (lf 125357748158536)) (node (lf 99517413499013) (lf 1794253) (lf 3195139) (lf 99517413499013)))) (node (node (node (lf 10000343173) (lf 127005338427555) (lf 6510223433) (lf 3326223)) (node (lf 29138736029715) (lf 12819226795) (lf 15101272265) (lf 3490133)) (node (lf 84122774184073) (lf 35737953558569) (lf 130307766132933) (lf 123155772080156)) (node (lf 106113677910173) (lf 55530505183301) (lf 1007715) (lf 106113677910173))) (node (node (lf 110510650499205) (lf 92919941079177) (lf 51133264076869) (lf 3457321)) (node (lf 117108257235091) (lf 3288670225) (lf 53332555767885) (lf 3514795)) (node (lf 981871590655615122) (lf 103366643761306) (lf 1108016365720617126) (lf 100067638165556)) (node (lf 87650737709102135901454371) (lf 1026937276964839556) (lf 7986798679) (lf 87650737709102135901454371))) (node (node (lf 95118293049477) (lf 129205167022243) (lf 103367511432038939215151126) (lf 3506487)) (node (lf 7822230220957683957892) (lf 3691405347) (lf 53332690034775) (lf 3482023)) (node (lf 2214846491) (lf 35738356244527) (lf 15638257833) (lf 125356808634426)) (node (lf 95119098552483) (lf 99135754527527676485861384) (lf 1007707) (lf 95119098552483))) (node (node (lf 5436088337) (lf 8707709976289488486564) (lf 53332287332377) (lf 3408201)) (node (lf 100615985488019) (lf 1098981675319459988) (lf 15101305049) (lf 3539325)) (node (lf 18144022470681) (lf 864796144030826654) (lf 130307430383788) (lf 125358553464916)) (node (lf 8412526040113757855906) (lf 1679437) (lf 3285391) (lf 8412526040113757855906))))) (node (node (node (node (lf 1204357) (lf 1368103) (lf 15906513101) (lf 3514795)) (node (lf 11879587985) (lf 3288719399) (lf 123709622509769) (lf 3162443)) (node (lf 963870386419851410) (lf 93696104730989123407855638) (lf 7181475939) (lf 100065759117336)) (node (lf 18143888220177) (lf 1441187619047604256) (lf 16040902830) (lf 1835104))) (node (node (lf 13221798021) (lf 1035927981531652258) (lf 114912724066449) (lf 3408153)) (node (lf 46731190542357) (lf 1450033) (lf 1794139) (lf 3473751)) (node (lf 972861642219094152) (lf 31339638497305) (lf 1099005867796758692) (lf 105564391079976)) (node (lf 106113677893785) (lf 55531042021381) (lf 679987) (lf 106113677893785))) (node (node (lf 110512261177481) (lf 1044928033423917192) (lf 12544182333624451366932) (lf 3457325)) (node (lf 99516339658901) (lf 106114751766697) (lf 6241820749) (lf 3506533)) (node (lf 88521223397525) (lf 103916399665325) (lf 7047274569) (lf 123157382692916)) (node (lf 1351717) (lf 127008023060679) (lf 2023607) (lf 1351717))) (node (node (lf 1302673) (lf 97318390292645) (lf 1108007568621101206) (lf 3350935)) (node (lf 47832447000599) (lf 31339638464533) (lf 123710025162911) (lf 3539315)) (node (lf 4228112407) (lf 34638576148511) (lf 15638012073) (lf 123158187999296)) (node (lf 125906229436579) (lf 114912455598217) (lf 25502367836) (lf 125906229436579)))) (node (node (node (lf 1089541) (lf 56628540203047) (lf 14832738445) (lf 3178765)) (node (lf 1204243) (lf 7449468971) (lf 119311441666201) (lf 3342667)) (node (lf 31337759285257) (lf 135252682399910) (lf 1876069) (lf 123155503644696)) (node (lf 53328528777233) (lf 12953575585) (lf 1657385142991847472) (lf 53328528777233))) (node (node (lf 40134925950981) (lf 26940786647049) (lf 123159329734800) (lf 3522841)) (node (lf 29139004465157) (lf 4362477615) (lf 14967087323) (lf 3211615)) (node (lf 87421711769747) (lf 11585104751532957909018) (lf 108203214755541699262988326) (lf 125355600674856)) (node (lf 123708011454621) (lf 112713432342661) (lf 2007269) (lf 123708011454621))) (node (node (lf 900812294115631236) (lf 32438613270563) (lf 990910679573102740) (lf 3424565)) (node (lf 117110136316053) (lf 864788446912544912) (lf 123709890977949) (lf 3457383)) (node (lf 121506572181645) (lf 106115557138589) (lf 7047258153) (lf 105565330604086)) (node (lf 29140078370853) (lf 1646665) (lf 2023657) (lf 29140078370853))) (node (node (lf 1187857) (lf 103915460059301) (lf 53332287348821) (lf 3522881)) (node (lf 10256777044239291965458) (lf 1387137825643986964) (lf 12986944728738600517712) (lf 3219847)) (node (lf 12819112095) (lf 106115691405487) (lf 16040960235) (lf 116561655005256)) (node (lf 99517145063557) (lf 8560262142083443769480) (lf 1835200) (lf 99517145063557)))) (node (node (node (lf 2483134469) (lf 100617059377319) (lf 53331750395977) (lf 3211535)) (node (lf 10403111059) (lf 12819243183) (lf 14564368585) (lf 3391829)) (node (lf 84628054252196339615170568) (lf 35737953558581) (lf 13134550210374361710628) (lf 98966515908636)) (node (lf 53330676293657) (lf 869299194305052832) (lf 974947) (lf 53330676293657))) (node (node (lf 40134926082057) (lf 89464347826474012186542088) (lf 6107619411) (lf 3375401)) (node (lf 83418980732527781374738436) (lf 4362477613) (lf 53332555817045) (lf 3408225)) (node (lf 102815008776339) (lf 104466222637226) (lf 1108016365787996326) (lf 125355869110316)) (node (lf 1335331) (lf 125908377182341) (lf 16443547829) (lf 1335331))) (node (node (lf 86321394720901) (lf 129205167038635) (lf 52232641372183) (lf 3359031)) (node (lf 117110136283269) (lf 3557187619) (lf 123709890863261) (lf 3408241)) (node (lf 8117414155484147122316) (lf 864795044384964764) (lf 128108608659657) (lf 123157516910646)) (node (lf 55528088969221) (lf 99135754491495030974873608) (lf 1908953) (lf 55528088969221))) (node (node (lf 3288473609) (lf 130304812916909) (lf 53332287348761) (lf 3227975)) (node (lf 100615985504407) (lf 134153036538020) (lf 12986944727638820388896) (lf 3441021)) (node (lf 14966579351) (lf 105015911309487) (lf 130307900350637) (lf 1638472)) (node (lf 125906229502117) (lf 1925325) (lf 3227907) (lf 125906229502117)))) (node (node (node (lf 11074084997) (lf 127005875298467) (lf 53331750363153) (lf 3178773)) (node (lf 46730922074131) (lf 16040452267) (lf 123709622395033) (lf 3539285)) (node (lf 119307280507017) (lf 35737953558553) (lf 128108474179749) (lf 125354795368476)) (node (lf 123705863954589) (lf 55531042054213) (lf 1007699) (lf 123705863954589))) (node (node (lf 92919001325701) (lf 128104447402149) (lf 48933972254741) (lf 3522857)) (node (lf 99516339626131) (lf 4362477585) (lf 6510321749) (lf 3375461)) (node (lf 981886983952621714) (lf 104466155389082) (lf 1908841) (lf 105565196386356)) (node (lf 11208532131) (lf 1630279) (lf 7986798647) (lf 11208532131))) (node (node (lf 112711552966797) (lf 1417261) (lf 103367511405016791359471638) (lf 3522871)) (node (lf 1237015) (lf 3691405331) (lf 53332690001951) (lf 3506545)) (node (lf 2214846487) (lf 35738356244511) (lf 128108608430249) (lf 1523770)) (node (lf 99517145063587) (lf 110514274869385) (lf 1007675) (lf 99517145063587))) (node (node (lf 5436219409) (lf 8707709976289488486540) (lf 48933972287513) (lf 3424585)) (node (lf 118209782145171) (lf 1499191) (lf 15101305041) (lf 3383707)) (node (lf 35736342749213) (lf 1581121) (lf 1957999) (lf 1736788)) (node (lf 8412490009117514285188) (lf 5436448781) (lf 3326211) (lf 8412490009117514285188))))) (node (node (node (node (lf 1335429) (lf 30239724216359) (lf 14832738501) (lf 3547567)) (node (lf 14027071633) (lf 4228259887) (lf 15101272279) (lf 3195211)) (node (lf 1253401) (lf 93696104703966975552176150) (lf 6778806307) (lf 105563317338136)) (node (lf 35736342732825) (lf 11806208975238511067168) (lf 7449747505) (lf 126459138850916))) (node (node (lf 1122313) (lf 1384489) (lf 123709085556881) (lf 3424537)) (node (lf 29138736029701) (lf 26941189365801) (lf 6376104027) (lf 3490135)) (node (lf 972865490711134344) (lf 35737953443865) (lf 1892455) (lf 109962437656616)) (node (lf 123705863938201) (lf 11953940565911115702276) (lf 13651140118577370775602) (lf 123705863938201))) (node (node (lf 110512261243017) (lf 1044931881915957384) (lf 12544200348022960848916) (lf 3522861)) (node (lf 117108525703317) (lf 97318390276241) (lf 6241820701) (lf 3539301)) (node (lf 88521223397517) (lf 103916399665309) (lf 7047274537) (lf 125356405981236)) (node (lf 29139809902627) (lf 14362935495) (lf 16577781975) (lf 29139809902627))) (node (node (lf 1433745) (lf 103915728511147) (lf 1108004270018969750) (lf 3375425)) (node (lf 47832446984211) (lf 1387139475112869924) (lf 123160269373598) (lf 3252619)) (node (lf 6375596055) (lf 11732417495893935505438) (lf 1925227) (lf 125357211287616)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 25502367836) (lf 99517413531813)))) (node (node (node (lf 1409359877) (lf 96218610196643) (lf 15906480269) (lf 3195149)) (node (lf 1543675923) (lf 4228243495) (lf 14564384921) (lf 3178833)) (node (lf 84626873552489231146975240) (lf 135252682399894) (lf 57731139264581) (lf 125354526933016)) (node (lf 53330676293661) (lf 12953559217) (lf 202317522141232) (lf 53330676293661))) (node (node (lf 22541666230281) (lf 89462576903014139050622984) (lf 5839167571) (lf 3490077)) (node (lf 46731190509573) (lf 35737416605737) (lf 14832853147) (lf 3244383)) (node (lf 102815008792731) (lf 105016045559979) (lf 108203214782563847118569510) (lf 1376296)) (node (lf 106113677861009) (lf 125908377215173) (lf 2007253) (lf 106113677861009))) (node (node (lf 900812294652502148) (lf 102816082665643) (lf 1098999269854716052) (lf 3473717)) (node (lf 99516339626117) (lf 864788446912512144) (lf 121510733455517) (lf 3506535)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 57731139051561) (lf 109963377180726)) (node (lf 55528357437477) (lf 57729796874311) (lf 2023641) (lf 55528357437477))) (node (node (lf 1140957193) (lf 95119232770189) (lf 48934106603593) (lf 3547567)) (node (lf 87421443301523) (lf 1387139475112755220) (lf 106389051217826615441096736) (lf 3375485)) (node (lf 10671579287) (lf 106115691405471) (lf 15906726059) (lf 117661166649416)) (node (lf 125906229469349) (lf 8560262142083443753096) (lf 3162371) (lf 125906229469349)))) (node (node (node (lf 4630683653) (lf 127005338443943) (lf 5436448841) (lf 3244303)) (node (lf 84672462880915) (lf 16040468655) (lf 119311307448473) (lf 3424597)) (node (lf 84628054252200188107210760) (lf 31339772813353) (lf 1603336999258325028) (lf 100066027552796)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 974931) (lf 87045020344130017658339344))) (node (node (lf 9740061028098951421956) (lf 89464347826477860678582280) (lf 5839151123) (lf 3408169)) (node (lf 86321931657363) (lf 35737416572945) (lf 6241869909) (lf 3440993)) (node (lf 120409073901723) (lf 104466222637210) (lf 1108013067185733798) (lf 126455380754476)) (node (lf 2617548835) (lf 954875284611965060) (lf 16443416757) (lf 2617548835))) (node (node (lf 95117487743109) (lf 102816082649251) (lf 103367511432038939215151174) (lf 3408183)) (node (lf 6641530511650192507012) (lf 3557187603) (lf 121510330736797) (lf 3441009)) (node (lf 8117414157133615890572) (lf 1564735) (lf 128108608659625) (lf 125356540198966)) (node (lf 55528894341157) (lf 99135754527523827993837576) (lf 135256306680024) (lf 55528894341157))) (node (node (lf 5435957257) (lf 130303739076749) (lf 48934106505241) (lf 3342663)) (node (lf 118208171548823) (lf 134153036538004) (lf 15101321437) (lf 3473789)) (node (lf 14966841503) (lf 105015911309471) (lf 130307497500845) (lf 117661971955796)) (node (lf 125905692565637) (lf 1925339) (lf 3252619) (lf 125905692565637)))) (node (node (node (lf 13221568645) (lf 127005875364007) (lf 5436416017) (lf 3211543)) (node (lf 29139004465171) (lf 12819226791) (lf 15101272217) (lf 3359063)) (node (lf 720660063086346376) (lf 31339772715033) (lf 130307497435301) (lf 1277980)) (node (lf 106113677910169) (lf 46734143692805) (lf 1007667) (lf 106113677910169))) (node (node (lf 110512261111941) (lf 792726454291169416) (lf 51132995510293) (lf 3375405)) (node (lf 117108525670547) (lf 97318524526761) (lf 53332555767837) (lf 3391845)) (node (lf 1286173) (lf 106115557187765) (lf 7047274597) (lf 109963242962996)) (node (lf 11476967587) (lf 56630687899719) (lf 7986667575) (lf 11476967587))) (node (node (lf 918820095555379332) (lf 1351106279510458404) (lf 103367511432038939215052822) (lf 3359035)) (node (lf 30238247673875) (lf 1482805) (lf 1576312652513886238) (lf 3539313)) (node (lf 4228128799) (lf 35738356211759) (lf 15638241481) (lf 109964048269376)) (node (lf 125905424130211) (lf 128107132035271) (lf 25502367836) (lf 125905424130211))) (node (node (lf 10805715081) (lf 8707709974640019669132) (lf 53332287234073) (lf 3457353)) (node (lf 118209782210711) (lf 31339772698647) (lf 15101304993) (lf 85772107743256)) (node (lf 35736342749209) (lf 11806208975238511067168) (lf 7449960551) (lf 123159664394326)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 3350935) (lf 8412526037914533249156))))) (node (node (node (node (lf 1335443) (lf 56628540153895) (lf 15906480325) (lf 3178761)) (node (lf 14027202705) (lf 7449485359) (lf 123709622509721) (lf 3244363)) (node (lf 18143619768341) (lf 93696104730989123407757334) (lf 7181492323) (lf 116558433779736)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 202317522337872) (lf 1867876))) (node (node (lf 22541666164741) (lf 57728185999399) (lf 123709085524113) (lf 3473689)) (node (lf 46730922074117) (lf 35737416622121) (lf 8255152219) (lf 3539287)) (node (lf 972865490711117960) (lf 1531963) (lf 108203214782563847118798918) (lf 116559507521576)) (node (lf 106113677893777) (lf 117111747322053) (lf 2023669) (lf 106113677893777))) (node (node (lf 756688309946753156) (lf 1044931881915941000) (lf 12544200349672429617172) (lf 3375413)) (node (lf 99516071190661) (lf 106114751766673) (lf 6241755165) (lf 3359079)) (node (lf 121506840682651) (lf 103916399599773) (lf 57731273269289) (lf 126455917625396)) (node (lf 55528088969251) (lf 15436677319) (lf 16577781943) (lf 55528088969251))) (node (node (lf 1433759) (lf 97318390292621) (lf 1108007568553853078) (lf 3408193)) (node (lf 47832447049751) (lf 1387139475112869908) (lf 1843297) (lf 3449251)) (node (lf 6375858207) (lf 11732412989545260630046) (lf 7449960547) (lf 126456722931776)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 3113052) (lf 95119098552453)))) (node (node (node (lf 2483101701) (lf 100616656707747) (lf 8707854109071898083468) (lf 3326221)) (node (lf 10134659219) (lf 7449600047) (lf 15101272277) (lf 3211601)) (node (lf 84628054144109948558278664) (lf 135252212498582) (lf 1603338648727339076) (lf 1245208)) (node (lf 35736342700049) (lf 12953559201) (lf 202317119488048) (lf 35736342700049))) (node (node (lf 40133852274697) (lf 89464347826477860678582308) (lf 6107603027) (lf 3178785)) (node (lf 46732801187861) (lf 26941055115281) (lf 122060556427418) (lf 3277151)) (node (lf 102814874558611) (lf 105015911211163) (lf 128108608413863) (lf 116559775957036)) (node (lf 123705863905425) (lf 117111478853765) (lf 2007221) (lf 123705863905425))) (node (node (lf 24740957921293) (lf 102815948431523) (lf 1098997070629994644) (lf 3506485)) (node (lf 117108525670533) (lf 3691421747) (lf 123709890928845) (lf 3285391)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 7047028777) (lf 116560447045686)) (node (lf 29139809902597) (lf 57729796874309) (lf 16577798361) (lf 29139809902597))) (node (node (lf 3288473613) (lf 130303739125925) (lf 48934106603545) (lf 3342661)) (node (lf 100615582834835) (lf 103915996881045) (lf 12986944728738600517664) (lf 3391869)) (node (lf 12819095707) (lf 106115691372719) (lf 16040943787) (lf 123158724870216)) (node (lf 125905424130181) (lf 181426532859980) (lf 3187075) (lf 125905424130181)))) (node (node (node (lf 4630814725) (lf 127005875314855) (lf 6510223437) (lf 3260687)) (node (lf 1220629) (lf 11745452199) (lf 14564368537) (lf 3473749)) (node (lf 84628054252200188107194376) (lf 31339772813337) (lf 1603338648727093284) (lf 116558702215196)) (node (lf 87046200935750735069642768) (lf 46734412161093) (lf 974899) (lf 87046200935750735069642768))) (node (node (lf 9740205152083120300036) (lf 89464347826477860678565896) (lf 1744981) (lf 3424553)) (node (lf 99516071190675) (lf 4362477609) (lf 6241869853) (lf 3490145)) (node (lf 120409073868947) (lf 855787295844155546) (lf 9076870068535266164902) (lf 1409068)) (node (lf 6644129827) (lf 1026932878649892996) (lf 2023543) (lf 6644129827))) (node (node (lf 95118293082253) (lf 129205167055019) (lf 103366625961301253300994070) (lf 3473719)) (node (lf 7822230218758660702340) (lf 3959873587) (lf 1008927827197329612) (lf 3457393)) (node (lf 1302559) (lf 35738356244535) (lf 15638257865) (lf 1490998)) (node (lf 55528894275589) (lf 99135754527527676485877768) (lf 1007723) (lf 55528894275589))) (node (node (lf 3288604689) (lf 6936768500368374268044) (lf 53332287332425) (lf 3375433)) (node (lf 118209782161559) (lf 134152566636692) (lf 15101321425) (lf 3506557)) (node (lf 1318945) (lf 864796144299262110) (lf 130307833233612) (lf 123159530176596)) (node (lf 125906229436549) (lf 15705260236) (lf 3260675) (lf 125906229436549)))) (node (node (node (lf 11074183301) (lf 819750800968704162) (lf 6510223377) (lf 3277079)) (node (lf 46732801122323) (lf 16040452263) (lf 14564270233) (lf 3408215)) (node (lf 7969714099905612644488) (lf 35737953542185) (lf 1099008067021611204) (lf 98967321215016)) (node (lf 123705863954585) (lf 55530236715013) (lf 811091) (lf 123705863954585))) (node (node (lf 92919001391241) (lf 1044931881915957412) (lf 12544200349672429731908) (lf 3391789)) (node (lf 117110136283283) (lf 106114751783085) (lf 6510321741) (lf 3424613)) (node (lf 10478164982626875818004) (lf 106115557187757) (lf 57731273498697) (lf 116560312827956)) (node (lf 11476983971) (lf 179226167279687) (lf 2023655) (lf 11476983971))) (node (node (lf 385041) (lf 1351106279510458380) (lf 1108007568621101254) (lf 3391803)) (node (lf 30238650343447) (lf 31339638579237) (lf 1576312102422495262) (lf 3359091)) (node (lf 6375612447) (lf 35738356211743) (lf 15638241449) (lf 116561118134336)) (node (lf 99517413499043) (lf 119310502125705) (lf 3113082) (lf 99517413499043))) (node (node (lf 11879456905) (lf 8707709976289488437388) (lf 14564384981) (lf 3490121)) (node (lf 819742003801809042) (lf 93694038668630720082395158) (lf 15101206689) (lf 92369177608216)) (node (lf 53328528793625) (lf 1441187619047669808) (lf 7449927727) (lf 1753174)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 3449251) (lf 8412526040113556504708))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2e189831b0e01 0x14a23c6c3ad0891 0x116a3c7c20b0afe 0x1e462de80e308e6) (w 0x66e0d4819b00d1 0xcbe1a3832f04f5 0x177a3c9c6f10c91 0x17fc32547958bb6)) (q (w 0x17cc37286868f2f 0x1a4a3ccc00107de 0x1814335479b8de2 0x1e7616782e68cd7) (w 0x19343cfc6d90d81 0x17ca3d1c5110f43 0x184a2f9c0010bea 0x403085f10dd6))) (q (q (w 0x1e9637386688beb 0x19943d3c6fb0ca5 0x81c1be83010f53 0xdf62dd8319055a) (w 0x1aec3d5c6fb0d8d 0x81c28885290f5b 0x1ebe2dd8501039a 0x199c3d8c6f10ddd)) (q (w 0x1ed616882e68f67 0x1bca3dbc6030d31 0x74417247b98f2e 0x1ef60df82228f77) (w 0xb923dfc1d505c9 0x17f430c47c18396 0x15c13f45fd80c2 0x1f0e06882f88c33)))) (q (q (q (w 0xdc30886e90c0d 0x1b7c2d2403780c2 0x1f160d780688dbf 0x193a3e3c4c50bc1) (w 0x1bc431147c98f6e 0x44c324c6490f97 0x194630286508f9b 0x14d23e7c47f08bd)) (q (w 0x6141c347d1842e 0x196e302865a8fa7 0x1b4a3eac0bf05e9 0x1bc435947d78f62) (w 0x1f6e27787d98dde 0x1ada3eec4970ba9 0x134422646b78d72 0x1f861ca844e8fbf))) (q (q (w 0xc2c18781710201 0x184c37586848fc7 0x15f43f2c06107de 0x1bec31047e78afe) (w 0x1fae08887e98ca6 0xdf2368c6fb0da1 0x7b4121437d86ae 0x1b9c35f47ed8ac2)) (q (w 0x1fbe1a482f28d7f 0x48a270c4e1095d 0x199a24ac4950172 0x15742ea47f18f26) (w 0x190637386408fe7 0x192a3fac0b705e9 0x1bc431f46418c82 0x1fde21684428c7f))))) (q (q (q (q (w 0xee23fcc5ff0d69 0x1fee1f583e907fe 0x1af23fec1db05e5 0x145c36987ff8de2) (w 0xb0403448018b1e 0x190e36c86429007 0xc22402c6010c99 0x5ac034480786de)) (q (w 0x1bda405c2931013 0x84c403480d8d72 0x1b0436c8696900f 0x20461b68068901f) (w 0x9dc13c840d00b9 0x9e63d0851280bb 0xfac1f483a70855 0x204e1d68522881b))) (q (q (w 0x1b6437a48158b62 0x6c627f81b0902f 0xf22206c40d0ff5 0x178240cc5bf0b82) (w 0x178240dc4450b36 0x1714232481d8bb6 0xea4215481f8786 0x1752410c3e907d6)) (q (w 0x85c12148238b56 0x9261248570904b 0x209e1c387f105d9 0x1a2414c7f1070d) (w 0x1f24175482b8532 0x20be2e185d4905b 0x110a418c0c50245 0x125c41848338f92)))) (q (q (q (w 0x20d610980689063 0x13ca363c6d10d8d 0x6ec12346d18976 0xdcc1844837848a) (w 0x52419d48398426 0x170c18641498666 0x20f615e80689077 0xcd419c816b1055)) (q (w 0x20461b5881082d7 0x20ae09683750669 0x18b241fc24f0671 0xdcc199462d8c06) (w 0x1a1634283ee9083 0x2102421c3ad0a3d 0x20ac0344841849a 0x16742f0482b9082))) (q (q (w 0x6c60b481b09083 0x180c37986991035 0x180e325864f0bfe 0x1bcc34ac6e70d29) (w 0x168c2f084451037 0x180e30182eb0b3a 0x211628987a105c9 0x110a423c5990b3a)) (q (w 0x2a423d82e70b46 0xf5403a83d09093 0x159e2b3850e9097 0x1604150829b0665) (w 0x1b9c379429b8ad6 0x213e3dc85de909b 0xf12428c2d105d6 0x17c2429c3c90ab6)))))) (q (q (q (q (q (w 0x140428848558dd6 0x216616882e490af 0x17be2f7868307dd 0xb92341c7a70dd9) (w 0x3cc034485b8386 0x7bc1d9852290bb 0x154c291485f8b62 0x1ba430d4861875a)) (q (w 0x2ce00080b30bda 0x157c2f6c1ef0485 0x185c36786608c37 0xd9e03083670c2f) (w 0x802330c33d05e5 0xcd20fcc1f9000a 0x1bec34e420186d2 0x218e05482ec8d3b))) (q (q (w 0x219610385470465 0x219e2a08207045d 0x21a628885990bbd 0xdfa35ec6bd0dde) (w 0x176c1ab85df0f66 0xc023d9c2b30ddf 0x14d2435c5bb040e 0x21b62e283c30aa6)) (q (w 0xf5a437c0f7061d 0x1f12438c54f0832 0x741da47c5833e 0x90c2908523080e) (w 0x1442439c85f03de 0x1bcc36085e50b32 0x192c32685ff0c02 0x1e963d286248bff)))) (q (q (q (w 0xc0243ac6b90c51 0x1a2243bc20506c2 0xc2a2fcc3ef0bf2 0x2a42214689841e) (w 0x21ee07b830c90f3 0x21f623d8033022d 0x21fe23b839b088d 0x220623c81930221)) (q (w 0x220e1cd85490a2d 0x1192274c4e90221 0x1404287488581ee 0x22263ff8634910f) (w 0x1f2c349488b8a2e 0x18e436c86268d27 0x22360c283808f97 0xc3a343c68707dd))) (q (q (w 0x7b4179488f81f6 0x18de37386369123 0xdf2449c2170615 0x18e21bec78905ae) (w 0xdf43ab46018c02 0x225606882f486fb 0x1da2309c61300c1 0x181431548978642)) (q (w 0x189637386248c0b 0x1b02315c80d0c51 0x20362ee86c1902e 0x143a40bc18709e5) (w 0xafc03448998d82 0xef4295489b858e 0xcc60968330913b 0x16f4181489f86da))))) (q (q (q (q (w 0x83c3f148a181c6 0x22963eb858e9147 0x77c3f748a78bbe 0x22ae40d84409153) (w 0x201431c48ad8bca 0x201634e86328c73 0xba4457c5a30881 0x221e1cd88869163)) (q (w 0x22ce1c381850e39 0x1e0a45ac203061d 0xb3c17448b78976 0xb9245dc1d11173) (w 0x16cc44848bd859e 0x22fe2cd84409123 0x1e62460c4bb0881 0x1e62461c5070a12))) (q (q (w 0x149c10488c58afa 0x150c1ce88c30a56 0x158c02283e8918f 0xd1417948c9893e) (w 0x203c28748cb8b4e 0x10b4236839b0886 0x23363608510901f 0x233e2ce85a10bca)) (q (w 0xbda468c34b05e1 0x206c2f048d38b6a 0xf7c23348d59182 0x235e2d3846788c6) (w 0xc3c186829d1011 0x236620d83d69013 0xb9a46dc2cf0609 0xb9a46ec6b90c9e)))) (q (q (q (w 0x238616788df8152 0xc12314c8dd0c51 0x1e22329c6fb0ca6 0x170c1be48dd8b7e) (w 0x1bc435e437d8b7e 0x219c44485108d7b 0x8da433c5010a82 0xbe2444c1d10a96)) (q (w 0x1ea41c042f98686 0x432472c8a111c7 0x1d22473c2e70c92 0x1a2c1f748e985ee) (w 0x176c26085e087df 0x23ae1cd87868d17 0xb9c476c7c90881 0x23c62d782f691df))) (q (q (w 0x1d5a479c48508c5 0x1d5a47ac77f0b7a 0x118a47bc7890b76 0x11a4238877f0b82) (w 0x23ce2e088f291f3 0x179a350c7f90d41 0x1a6634c86b90dee 0x1fe623584bb087e)) (q (w 0x127c2b1804507d9 0x1826372860891f7 0x116a47ec6991181 0xf7c29a48ff81b6) (w 0x11521efc217048a 0x1f42480c43309b2 0xb4417547d18b4e 0x84412781c09207))))))) (q (q (q (q (q (q (w 0x93c13b421183b2 0x21342f0490583b2 0xf42f6464b8c96 0x213620c858e8bdb) (w 0x10fa483c42d08b5 0xcd2484c5e10b36 0x1bcc2f3490b8682 0x243e07b8124921b)) (q (w 0x1a2401c2c91005 0x4921b7c37106de 0x12ac22f4371808a 0x227e1a0889e9223) (w 0xc2a489c01f01b1 0xdbc18549158426 0xc2c0798834922f 0x10b42204919861a))) (q (q (w 0xba431c822e9237 0x247602b814c8c73 0x21aa48fc4ad0669 0x185c0304921859e) (w 0xaa415c836586ca 0x1844374862e8c2f 0x65603081950c5f 0xcca317c62f00c1)) (q (w 0x94c19949238ada 0x49a493c347124b 0x3dc2304929808a 0x1024205827a88c3) (w 0x22be45782e68817 0x24ae2e480fd0619 0x1b7a496c24f0665 0x168428846df8df6)))) (q (q (q (w 0x202e041880a925f 0x232ec6fb0cb9 0x73c2f945f18be2 0x1872498c2d505a6) (w 0x116230ec00110aa 0x14c242ac42d01c6 0x1782499c5c50786 0xa5c3de4935917e)) (q (w 0x1f562da87d48f7b 0x1f72430c5b110c1 0x1143f649378b5a 0x6c604281b08fdb) (w 0x1e3a485c3691215 0x11bc42a478f8b76 0x1ebe2a087ae90ab 0x231a30bc2b70c2d))) (q (q (w 0x15ac2c048c7872e 0x17ee2fd80009273 0x182000c5f70001 0x184403045f78c2a) (w 0x6e631881b880c3 0x1692308c6e10b49 0x1bec0dc45a58dc6 0x185636c867c8373)) (q (w 0x1b5a318c6d90d95 0x1ae433f467d8db2 0x1a9635c86a48cff 0x184232fc6f10cbd) (w 0x1b9c33d46118de2 0x191633686448cf7 0x1aa231dc66d0c75 0x1ba4030466d8dd2))))) (q (q (q (q (w 0x1836375860c80c3 0x1a122f8c6eb0be1 0x1b9433946858dd6 0x636780008ce7) (w 0x17ea307c6630c1d 0xa8449c45fb8cc6 0x1aa62de88548cc7 0x20aa35cc5db10a1)) (q (w 0xd1c48f46cb868e 0x1036410840c8d9f 0x2236bc5bb118d 0xb3c1804137826e) (w 0x1b8616783028db3 0x49c08e84810205 0x204419880688903 0x3b409980948663))) (q (q (w 0xafc163833081db 0x13242704133867e 0xdd419b44e1826a 0x4dc19a4375825a) (w 0xb4c16a85f2826f 0x1b8e098890a85a7 0x16a2372c5b10f19 0x1e4c32a46e78b62)) (q (w 0xb3c37082e70dd3 0x1bc621380888dd7 0xfda37dc12f0669 0x93c110478d924a) (w 0xc2418685c70666 0x214616183929057 0xafc44d80f31055 0xda419f88510726)))) (q (q (q (w 0x20e401f8068857f 0x2e407780ed023a 0x76410781c081db 0x17f4358482b849e) (w 0xd1c02b82768d63 0x5b404981029073 0x21563d2811690a3 0x148c29084070769)) (q (w 0x215a485c551118f 0xab41bf491f839a 0x24f63d3886a9277 0x189a49fc0bb05e9) (w 0x1e4c3e049418c2a 0x18ec34049438cce 0xabc02782608d03 0xabe2e0877e809f))) (q (q (w 0x6e612585090371 0x92e019854f046d 0x14ca4a2c6e905d1 0xd2c17a49478aae) (w 0x1aa427484409293 0x252e280852a89d3 0x13a24a6c67b0da9 0x193c34e88750f6e)) (q (w 0x38c21684790c8e 0x17dc33983c089d3 0x12cc25c83ee8ce7 0x12e61cd85128967) (w 0x200615884191001 0x87c2b581bb0a41 0x21b4298829f0b02 0xa7c2c0494f8786)))))) (q (q (q (q (q (w 0x14824a8c5310a6a 0xa7411049538aa2 0x1d5a4aac30d061e 0x12f422049578b86) (w 0x1b6a4acc4790146 0x139422f46db8d6e 0x6ec11040fd81fa 0x257634e862092b7)) (q (w 0x5c4080c08f0201 0x44a4afc30b061e 0xbdc187809701b6 0x8dc11a81c30406) (w 0x258e3ff867892c3 0x19324b2c1cb104d 0x3f423249678c62 0x20a641487b481fb))) (q (q (w 0x1926431864910f9 0x1edc17485a310f1 0x144c36286c30ca2 0x19c03182cc92d3) (w 0x25b633e864c92d7 0x25be2ae84891045 0xe4a4b8c5570ba9 0x12242ea497386aa)) (q (w 0x12644b849758aae 0x110c1ca852292e3 0x16bc2e185a892ef 0x3ae30e80ea92f3) (w 0x110230ec0a90f69 0x4424bdc42f094a 0xdfa4bec17d02ca 0x253a153c2a706b2)))) (q (q (q (w 0x110a2a9c5c50aa6 0xff6342844107fa 0x253e016818f022d 0x1a1a0e3c1c70a21) (w 0xae42fb497f85a6 0x260e2bd85709303 0x6d611b81b50469 0x149a4c2c18f0bed)) (q (w 0x14140e349878afa 0x2ec0668008838f 0x4524c5c7191313 0xe1a4c6c17f01be) (w 0x264615a898f831e 0x1fba4c9c1c50be1 0xa3c3f247ef83e6 0x175c2ec84c302fa))) (q (q (w 0x177c2f3838706fe 0x86c29949919322 0x14142f949958b8e 0x167c29545058d0e) (w 0x21de16b8876932f 0x1f1a0acc1590655 0x5641c047c78bb6 0x594277415986b6)) (q (w 0x26442c4416582b6 0xb1c30c44ef856e 0x1bcc34a843e858f 0xd8c1b085f68c33) (w 0xd8e23c88c086c3 0x16024c8c67b0de5 0x14d407e829f07ea 0x1f9a07ec3c30a62))))) (q (q (q (q (w 0x163c2c4841f082e 0x10640c386d08fcf 0x644368499988f6 0x246a4cdc479083e) (w 0x1f644cc499d88de 0xadc3e949998f8e 0x267e30a86968fa7 0x25ba3fbc46f0fed)) (q (w 0x1a9432c496f8b82 0x157424c882e9343 0x18642f049a38b56 0x269621784b50c33) (w 0x269e287859f087d 0x110c4d4c6930225 0x14c414f821e9357 0x25224d6c5bf0a6a))) (q (q (w 0x26744ac871d012e 0x1bcc34a84bb085a 0x7cc1a782f2935f 0x1ee417249b18b5e) (w 0x161a4d9c1d10bbe 0x177a4dac5df0fae 0x21924dbc79f0dea 0x1f040e5864d0c02)) (q (w 0x26ee3d885e69373 0x13ba4dec3870cce 0x1e5c33e86670de6 0x744431864d0f26) (w 0x1f5c2c444ef864a 0xb6416d85f0937f 0x734158886685b3 0x270e12c81c09383)))) (q (q (q (w 0x1e62442c5c91109 0x21724e2c433086a 0xdbc185830d043a 0x113401083b6843b) (w 0x18c432b49c78892 0x1344062844c9393 0x25a60e889689397 0x167c419c83305d1)) (q (w 0xc8c0e889690b42 0x1e4c3cd884892d3 0x7941a182f29093 0x22844d086a8939b) (w 0x3c00888329343 0xe1c00788548023 0x1f3a419c0a5104e 0x7b429147cf8b82))) (q (q (w 0x131445587c690ab 0x49a455c0a30f8f 0x158c2ea49cf82ee 0x58c30f80e893a3) (w 0x618283010002 0x3a61af81810701 0xd7c07487a90db1 0x1eac29540e98626)) (q (w 0xc9415b824a8303 0x13cc36d858e864b 0x1b6e0c381108c3f 0x4423d4c1e31025) (w 0xbca4aec45912ba 0x63430f49d383c6 0x187e25e841908ee 0x4424eac6df0c8d)))))))) (q (q (q (q (q (q (q (w 0x275e0c284410d26 0x1baa4b4c0a912d1 0x1ba418249d98152 0xc143f481128dd3) (w 0x276e14783668fd3 0x1eea4eec1c305ed 0x13a446f47bb859e 0xed24efc2cf0152)) (q (w 0x6ec4d649e18046 0x2a432449e38a6a 0x279614483668c93 0x324227801d0245) (w 0x27a6216845493cf 0x27ae030860b00a1 0x147e4a989e10a3d 0x117c0b9808f01fd))) (q (q (w 0x1fac37049e188ca 0x27b625d85e68fd7 0x234a4f7c3950a1d 0x1b042f348d38196) (w 0xbdc0e1851113e3 0x170c43d49f38b5e 0x27d627385ea90f7 0x27de06581f305ed)) (q (w 0x13aa350c6a108a9 0xf5a4fcc5dd0fb2 0x27424fdc543077a 0x267c1ec49fd8912) (w 0x27fe1508376933f 0x8fa29bc5590a6d 0x1782500c55f03d2 0x2a446047db8fb6)))) (q (q (q (w 0x12ec46a4a03885a 0x24c417348d5885a 0x124c2ea493185da 0x281e2eb85de940b) (w 0x2812504c2ab0fca 0x7441174a0b8ac6 0x211c4db4a0d8a96 0x211e18f81d10a2e)) (q (w 0x13ba507c097024d 0xe6c4b444ef8a96 0x237c2cd88ec92d3 0x23b605488410bc2) (w 0x1bcc3288695115d 0x22be05488ed0df2 0x1772443c53f110d 0x22942f348ed8b32))) (q (q (w 0x215e0e88856914b 0x1e4c3ff892f05c9 0x22260e888890c6a 0x17c4169809905cd) (w 0x1132497c6130bee 0x2292508c0970962 0x16bc2d44a138562 0x285e3188696942b)) (q (w 0x286626d84d90fc9 0x208a350c6a109d5 0x10fa50dc5bf0aa2 0x17642f04a1d8f36) (w 0x28862af8822943f 0x2262511c79f110d 0x2432512c5e70b3e 0x258c1e8490d8f2e))))) (q (q (q (q (w 0x17044fe49638a1e 0x179c3d88634944f 0x28ae2ce85de9453 0x25362c7894d07b1) (w 0x28b604d80a70be1 0x16ec07183bd120d 0x113425584e4945f 0x1f3c23289e102e6)) (q (w 0x28c623f85ad0b82 0x184a519c5a308b5 0x16b45024a3585b2 0x28de2a28234940b) (w 0x18c418285a10a55 0x16ec35386a30cb6 0xc144e4852a9473 0x28e422d85a30b3e))) (q (q (w 0x16ec0718475077a 0x25d62df89749393 0x189a51dc6ab09b9 0xf1c5184a3d8f3e) (w 0x11fc50585d50ab2 0xc12518c5ad0b82 0x1f3446f4a3f9082 0x11bc07182cf0152)) (q (w 0x12ec23c88ae8f9b 0x170446b89fc9483 0x290e25d88ae91af 0x29162d6847f0899) (w 0x210a523c47f0ba9 0x1d42c748438b62 0x664034407380e6 0x74428b4075834e)))) (q (q (q (w 0x292e04e82e69493 0x7240eb82d30be2 0xa1c1418528949b 0xe5413c82ec8507) (w 0x9e62268449012e 0x5a609381690245 0x872527c0f30249 0x12dc50f421d8b8e)) (q (w 0x1a40798310896f 0xb0616482c106de 0x1b82188c5030a09 0x167c287450586aa) (w 0xd3c3e14a1f8886 0x16cc4e947c38b6a 0xa6414e81c093a7 0xadc18f837e94a3))) (q (q (w 0x15643e885d494a7 0x21041724a558b7e 0x2252bc7930f62 0xe0252cc1ef03ba) (w 0x28435c4a5b8642 0x1c1a52ec70b0e86 0x1ae252fc0af0142 0x1bf438b87130152)) (q (w 0x1e5c379868a8dfb 0x1cf2389ca5f05d6 0x1c5e39f87011332 0x297438b82d10e25) (w 0xe2412280430dfa 0x16bc2d689ff0bd2 0xa84187817100d2 0x16a418585590a66)))))) (q (q (q (q (q (w 0x4e2193c327042e 0xfd42b783390126 0xf12049c3530b02 0x6c021800901f6) (w 0xb14108823f048a 0xc9c3ad83690126 0xa84187817100d2 0x16bc3e8830b0a66)) (q (w 0x24e2d48559042e 0xc9e11f807f0485 0x127c4058913024d 0x3dc01f83c5048a) (w 0xc9c0e1809301de 0xc2c150817100d2 0x16bc3e88533061e 0x156410b85a90b5a))) (q (q (w 0x11ec2a689688127 0x1bf6262899c8adf 0x1c4e3db86f31269 0xee238bc64f0f2e) (w 0x1a41f583e50072 0xa7c27184f707e6 0x24cc22f853512a2 0xc543a544f78786)) (q (w 0xc4c390480b863e 0x1c12405c80b0e46 0x1bfa489c31f0646 0x244e48987230642) (w 0x492297c52f078d 0x2912499c1210032 0xfd42724969818a 0x207c4a8845f01ea)))) (q (q (q (w 0x1a0c2f0481f8786 0x91a341c2d710d6 0x29762b18a458086 0x158c52fc045048d) (w 0x298e190870e94c3 0x1c22532c46f0e1d 0x170c2e087510636 0x1d0c27188d694cf)) (q (w 0x84c004806901f6 0x1c0439c8479041e 0x17542d787410f16 0x11a401e856314ce) (w 0x8fc1238a6314ca 0x138e1518a5d0ac6 0x1ce62d685af0e7d 0x1754387831b12ad))) (q (q (w 0x11a453184e30e72 0x28c43a844e38ac6 0x1d4c23c84730e9e 0x1c0e381874b0bd2) (w 0xdbc3a0c0f90619 0x1e2e3af87518012 0x23ca3a8c5c30ea1 0xc343b1876102ea)) (q (w 0x1c1407c847908de 0x16b43c587510012 0x20d423485c30baa 0x1d4601e8563041e) (w 0x1c123c5c5e90855 0x1d0a41ac73b062e 0x16bc18b873908f2 0x16bc41a85e90e1e))))) (q (q (q (q (w 0x1d4438184690baa 0x11ac38447038ac6 0x1df2383c7070e16 0x1dd2384c47908de) (w 0x1c1c384877708e6 0x1c1423787608e0f 0x1c1e38385e90ebe 0x1c0e38385c10e05)) (q (w 0x1c26280853d0a51 0x11cc385c5e90f05 0x1c3c39cc77f0ed2 0x1c0c2d685d50b82) (w 0x91c52e846909c6 0x138e1518563047e 0x43a381c4bb087d 0x13040c385e30c56))) (q (q (w 0x1d6c2ed85e90f06 0xd2c19e80970e3a 0x1da43a482f305ee 0x1dfc18d831701c6) (w 0x942d385c112ae 0x138c2b182a3048e 0x178e3a08068821f 0x25c3ad85db11a9)) (q (w 0x1d061a782f08c57 0x1d462ea84990bd5 0x1da419087490b5e 0x1c74455875a8efb) (w 0xbcc41ac34b067a 0x282c3bf877b085a 0x22455c5af13fa 0x83c109836f0bc6)))) (q (q (q (w 0x22ac3a483170eae 0xf411f8a5d0efa 0x138c2b182a3048e 0x16b4505403d821e) (w 0x138e44b8748821f 0x144201ec03d0e1d 0x24fa2f1c5010a7a 0xc5c3a4477d8696)) (q (w 0x22ae18d8756912f 0x2246bc8970ead 0x27b2479c2f50176 0x1da24d7c5af135e) (w 0x173450a49ed9156 0x28c62f489ec9417 0xabc4f689af0f05 0x158c50585d51462))) (q (q (w 0x22157c5af0e1e 0x178a4d7c44d017e 0x1e1c3c48a0b93e2 0x1dec2d789af0962) (w 0x28c62d785d50b7e 0x70c51884930ef5 0x7b40f581db0ac6 0x1e2a157c2af007a)) (q (w 0xfa41f284090086 0x158c1d688430dca 0x210e44b89568f17 0xabe38782af11ad) (w 0x158c2e183df0ba9 0x178c360893487bf 0x280c3bf896f0f0e 0x11e405481c30d32))))))) (q (q (q (q (q (q (w 0x10c48b48978976 0x225c3c48217048a 0x43c2b1877b0f06 0xe4a44bc5e90b86) (w 0x225a48bc34100ea 0x1c4a44bc7490546 0x1c4e2f186c30d7e 0x1d2419088970ed1)) (q (w 0x225e157870f007a 0x25be3b282b30e65 0x179c39884bb0e5d 0x25c4f9472f8566) (w 0x10b425d83630e63 0x1cbc3af87610ec6 0x1b0c35f87b70de6 0xd8e280853d0bc6))) (q (q (w 0xd8c3b382b30e69 0x1cc4389436392de 0x2522397c53d0a02 0x12ec26287191316) (w 0x1e243bd85af0e5e 0x126423485c3021e 0x16bc1ef8563105e 0x70c1b187870546)) (q (w 0x7b40ed810f0e1e 0x170c4fe803d03ca 0xf7c2b1882f0932 0xa8c15788970b5e) (w 0xabe20383b8807b 0xbc21b1c025048d 0x2ec38d43df83d6 0x255c3a840bb8012)))) (q (q (q (w 0xc6c1bd85af0ac6 0x1cbe1ca87f68e33 0x28c26286990881 0x1cd61a282f48e63) (w 0x136c26c867d0fcd 0xf7e06683de8ea3 0x176c3ed87510de9 0x1d6c0c384c10d16)) (q (w 0x1d461a5833d0e3a 0x1d860ed81eb0011 0x1d443b1c2f30faa 0x1e2c3c187870a7a) (w 0x27b439c83c90bd2 0x43c2df877f0f12 0x1ce62d78a270926 0x70c04b87130f0d))) (q (q (w 0xbcc17a88910f12 0xbca3a8c5af0b7e 0x1d4450a478b8b5e 0x1e0c21684bb106a) (w 0x289c2f4877f0ef6 0x1ce438387690b5e 0x1c642d78a27007a 0xa2c4f5470792f2)) (q (w 0x1ce62ed875a8e33 0x1c3a3a8c5af05e9 0xb8c47e47db8e0e 0x1f5c2ee42e38976) (w 0x8023ebc4bb0b12 0x245c164806902da 0xd04186830b0426 0x5c44ff416d86d2))))) (q (q (q (q (w 0x85c299830b061e 0x1c3c3ed88d68403 0x225e3ed8748906b 0x1d6c0b687310e39) (w 0x10b425d85c3103a 0x1cc650186950de6 0x1224271877b0efe 0x225c38787db08d2)) (q (w 0x23f641a85c3021e 0x10c420b88c50fad 0x75c452859b085e 0x14f438982e30392) (w 0x1cc43bf80fd0f12 0x1e1c05484790976 0x139c08784e30ef6 0x23f42b185c31046))) (q (q (w 0x225c38787db007a 0x1c2c271403d906a 0xf638787db007a 0x116a07ec1810ced) (w 0x26dc2f14181932e 0x19ec01289fa882f 0x177c15186f3048e 0x116a389c543114e)) (q (w 0x2772398c5df0b36 0xb2a3ebc513012e 0x179a41ac23f064e 0x61c26084f30fb2) (w 0x113420283b68fb3 0x27c42874405889e 0x113c22683950962 0x231639c85de912f)))) (q (q (q (w 0x23f63cd87b11211 0x13ac2be80711431 0x149c14183d709e6 0x1bdc3d5867b0d6e) (w 0x22942f386ed0de6 0x24261de85b90832 0x269a48bc1d505d5 0x179437986950d7e)) (q (w 0x1f6620c87d89293 0x1a94361496f88fa 0x10644cf887e8d4b 0xd1446249798736) (w 0x1c6c06680ba9317 0xc3c0b8830a8177 0x28bc3528512819b 0x267e280853f0736))) (q (q (w 0x269e1cc839f0f31 0x227629f85011139 0x54e1a3812f02a5 0x228a4f5c5ad148d) (w 0x14fc4a548a3800e 0x27ae2e089ea9297 0x148a4fec1c30bc5 0x7542f14a038042)) (q (w 0x8c631d8230942b 0x28c610983730615 0x12619380490485 0x291e1b7892b00d1) (w 0x25441f9856b0a3d 0x167c4bb451f8a62 0x29762aa853492ef 0xc2a2b0c5610bd9)))))) (q (q (q (q (q (w 0xb2452245ed86d2 0x85c2e38a5c8593 0x103c0a38138948b 0x98c13783350112) (w 0xc011801b04d6 0x14fc288405580aa 0x11d43b941398a02 0x1dfc1f280e30222)) (q (w 0x172c40c895713da 0x18142d485c30b82 0x1c740c285e70df2 0x34425884fb0e1e) (w 0x113c22480970196 0x9ae2d78769091e 0x24fc3fe83df0011 0xf4521426f8b5e))) (q (q (w 0x1cda1efc479020a 0x290e15182b31402 0x1c4c1e9859901f9 0x277a07ec3bd08e2) (w 0x29843bd870f007a 0x150c07e43d3875a 0xe541e987730832 0x1c2c2af8247004a)) (q (w 0x1fbc50087490406 0x1e244ab85b70586 0x148c2e0877f0b7e 0x3f62af85a703d2) (w 0x221e9c5a71395 0x113403480b9041a 0x1741a884c909c2 0x123c387803f07a6)))) (q (q (q (w 0x1dcc1da85431392 0x1dfc3c489570b4e 0x170c2df87bd0b82 0x1f34387405d803a) (w 0x1741d68a610ef6 0x1dfc123802507ee 0x148c20382dd0b82 0x157c0f485210ae6)) (q (w 0x255c3b483130b4e 0xfdc09a833880bb 0x1bbc09ac0690eb6 0xa8c14882c504e6) (w 0x16fc2e187bd00ba 0xc4c2b98523080e 0x7a429080fd0ed2 0x1764ab85a70abe))) (q (q (w 0xaf413482730269 0x290c50083270dde 0x15cc291840712ae 0x7a429080fd0ed2) (w 0x17209ac5a70abe 0x1da418981350406 0x1dea02ec95701fa 0x237c17385e71422)) (q (w 0x4d62d387930f62 0x13145308a651159 0xaf63bd83b5085a 0x1c3c4f685431391) (w 0xaf440989f70ee6 0x176c38e8a010406 0xd3c13980970042 0x1fbc17982f70eb6))))) (q (q (q (q (w 0x101c02e8749139a 0x169c0f485230a42 0x16fc3c489570b86 0x1762af85c10efe) (w 0xaf64e482030091 0x169c40987730a86 0x1dfc2df878912ae 0x4142af885f0b82)) (q (w 0x169c05e87de86a3 0x4d433388b3076b 0x7b40048749059e 0x170c4f6835103ba) (w 0x1da4159885f12ae 0x123c02e87370bd2 0x92412e41358abe 0x1d6a124c1c30a3a))) (q (q (w 0xd4c18983390dde 0x148417b856d0e92 0x19f42c4857b0492 0x1be437a88510c8a) (w 0x179c1fb81210a86 0x12c426484fd0ee6 0x113c22683ad0762 0x4d4159870f0172)) (q (w 0x170c2d3805d0e6e 0x16fc3c489570b82 0x123c2af85e90ed2 0x11d431481108493) (w 0x101e2a389c88763 0x1482270c8ed0a55 0xb9439b81c30ae6 0x12a28ec5a70f82)))) (q (q (q (w 0x113c091807d075a 0x38c38780b90242 0x1dfc4ab85a701b6 0x151c27046ef8b82) (w 0xeb42588773077a 0x16dc2d3844f089a 0x81c24785c10efe 0x13864ab85bf0f12)) (q (w 0x18c4270809705cd 0x195432b87930f62 0x81c2db82cf060a 0x255c18c85bf0f12) (w 0xab4514822e89c3 0x7cc3b987370a8e 0x113c17b83ad0386 0x1d244d780bf0962))) (q (q (w 0x169c18c86ef09c2 0x1cb41038009091e 0x13862df878912ae 0x1384389c5e90ed1) (w 0xc543ea874889c3 0x2412484e08f7b 0x19343cf85e28493 0xb3c18a81d105ca)) (q (w 0x13862df878912ae 0x36c07184950e1d 0x1bcc1198025147e 0x1b1435f87a70c76) (w 0x150428085130d76 0x169c4ee4495840e 0x1da41a481fa90a3 0x125418c87bd05ee))))))))) (q (q (q (q (q (q (q (q (w 0x113c202839510a2 0x1d244d780bf0962 0x16dc2d3872d09c2 0x1dfc2df878912ae) (w 0x1e1c004848f0b82 0x125629e889683f7 0x2424785a7017e 0x16fc3c487870a02)) (q (w 0x123c2d384948f7b 0x21462df87890a02 0x1cdc0e182650481 0xe5429e8a150a26) (w 0x1d6c1f483350676 0xd541ab80250406 0x1e7c37588e7060a 0x193407181850f4e))) (q (q (w 0x2e4173870f0c8e 0xc4c42880970122 0x16dc2b185e90ed2 0x123c40c85c10efe) (w 0xb3c2df87890a02 0xa4089409192ae 0x193c2fb88750be6 0x82c104818302f2)) (q (w 0x27241d8847505ce 0x2e438780e311ae 0x1dcc202853f012e 0x1ef43a482cf0122) (w 0x22c124878703f6 0x255c2e185a70012 0x17043bf85bf0f12 0x144a014c48f0e3a)))) (q (q (q (w 0x182401a839f001e 0x49408181570bee 0x5dc082802500e2 0xe7c0eb85128123) (w 0x132426783f682af 0x27142ed86de82f3 0xe541db856707f2 0x9443ad81790892)) (q (w 0x7540e08737049e 0x80c0ab85110386 0x1eac3cf894b0a4e 0x16dc17386470c9a) (w 0x14044ab82cf0366 0x14fc2e0877f077a 0x16fc3c487870ee6 0x123c2d38405012e))) (q (q (w 0xfc081812482af 0xc4c389418380c6 0x55e014895702ae 0x14f4173896d0b1d) (w 0xfac04b82a30822 0x158c0228851106e 0x1da418984e10e5a 0x20642df87890bd2)) (q (w 0x7ee4ab82cf091e 0x1d6c09482590675 0x1da40c28357027e 0xd5432785e90c5a) (w 0x12c40bc86eb05ce 0x38c46b80a1089a 0x55c0fd870f01aa 0x170c2db85a70f0e))))) (q (q (q (q (w 0x123c38e85c10efe 0xb3c16e8029000e 0x13ec1f2412992ae 0x123c1d686e50aba) (w 0x70412a8834827f 0x81c39681dd00ba 0x176c295875b0406 0x1eac37985df0b32)) (q (w 0x150c17386470f2e 0x172c2f487690626 0xef44ab82cf0b6e 0x16fc3c485c10efe) (w 0x1d6a0fdc09702af 0x1ecc08181710666 0x13f42b683130242 0x14843b4873706a6))) (q (q (w 0x157c0ee85e900ba 0x255c2e085c30b4e 0x160a0b8c2dd000e 0x9442b881c1053e) (w 0x1f0428d85190e6e 0x5c439683150a3a 0x11342588179121a 0x16fc2d381fb089e)) (q (w 0x5c64ab82cf091e 0x5c438780a102ad 0x2064094813f0ee6 0x101a094c0290e3a) (w 0x169c3d4413f840e 0x1ffc4f7844882af 0x1f4c4de86670962 0x5c615b81850b4e)))) (q (q (q (w 0x27043b488a90e6d 0x255c2d3831d02e2 0x1e242a08501091e 0x260c3d741718b7e) (w 0x77c0de87370af2 0x101417b83a702f2 0x1c3c065844f089a 0x1e244ab85a702e2)) (q (w 0x5c63c3848f0b7e 0xe1c08682a306c5 0x143c362866b0c0a 0x14f41358185072a) (w 0x158c2f487db0ed2 0x1cc2086c70f0a02 0x1afc0fdc69d0de6 0xef4280850f0d76))) (q (q (w 0x270c3ad42418a7e 0x17944a585db0406 0x1a7c35187b10c62 0x5e42b289c508b6) (w 0xe641cf84490962 0x16dc2d38241072a 0x11d41de81b3091e 0x16fc3c4810d0ee6)) (q (w 0x32c38780e3012e 0x1dfc2d381db05ee 0x5c439689570b82 0x15740ab410d8f0e) (w 0x1cb418e813f0ee6 0xbdc065870f026a 0x255c2d3810d03c6 0x17043bf85bf0f12)))))) (q (q (q (q (q (w 0x1c7401481290e92 0x44451e85108053 0x61c18e85010a82 0x1e1c39680e308e6) (w 0x70c0f181db0e1e 0xbcc00480970196 0x255c2d387d505ea 0x17043bf85bf0f12)) (q (w 0x43601487830e3a 0x79439683190d05 0x442094c3570bb6 0x11cc18d888d0f4a) (w 0x25c065870f01c6 0x6341ab812905ee 0xd241a187690eb6 0x16fc3c489570b4e))) (q (q (w 0x4a626085c10efe 0x130408889bb0c45 0x1f643b94135830e 0x55e18e872d0e0e) (w 0x1c3c0718473026a 0x55a09ac0970196 0x14520abc10508e6 0x1e1c0b8c50113e2)) (q (w 0x70c2df878903da 0x169c24b844f072a 0x1404406851482f3 0x49c012894c8493) (w 0x151c1c782b10832 0x9243c383ad0ee6 0x1da419e875b0bb6 0x1e240bc872d0632)))) (q (q (q (w 0xe540e184c10b7e 0x55c3878497089e 0x1cdc09a85a705ee 0xa43c1810d0252) (w 0x255c2e0877f0e3a 0x1d6c2ed82488253 0x1da41d6833d0f0e 0x1cb423883190ee6)) (q (w 0x113c1ca81790252 0x1e240ab870f092e 0xbdc0e184c10b7e 0xa43c1810d026a) (w 0x255c2e0877f0e3a 0x166c3c8410d8b4e 0x4e435d89b70d3a 0x125c3b9870f077a))) (q (q (w 0x5c41ca844f0926 0x16fc3c489570b4e 0x1c3a094c5c10efe 0x124c24b8773027e) (w 0x1bb42d1865282af 0x151c51c85e708b6 0xeb43b983bd08e2 0x81c0ab844f0dde)) (q (w 0x7b40f1872d0012 0x16fc3c481290f0e 0x4d417b81c30982 0x1dfc38e80290f06) (w 0x169c2db89570b82 0xd5c341410d821a 0x238c36c41358bb6 0x71415a85f482e3))))) (q (q (q (q (w 0xb941c380ab013a 0x1e9c3c9866505ce 0x2ac4c9409d8caa 0x184c48682e705ca) (w 0x5e415a89bc82f3 0xd7404e830501ca 0x16dc0c680e902e2 0x1dfc18a8207059e)) (q (w 0x255c2df87890b82 0x194c33b409d8982 0x151c091884b01b6 0x1dcc02583bd08e2) (w 0x113c3878395075a 0xb9c3c380970142 0xb3c2db85a70f76 0x1dfc18a8157040e))) (q (q (w 0x255c2df87890b82 0x1e0c08687490e5a 0x3a6035871d0052 0x1e1c0e885410bfd) (w 0x113c091804b075a 0x1ac26081570b4e 0xc14071870f01b6 0x81c07486470f4e)) (q (w 0x16dc16785bf0f12 0x255c2e0877f062a 0x1e0c08687490e5a 0x28da035c71d0052) (w 0x25c0a0806f00da 0x1934316860100d6 0x81c0c580e90c9e 0x255c2df8789062a)))) (q (q (q (w 0x4343a4872d0982 0x1ae38e80290f06 0x39c037c81d06c9 0x1e9c37986d9060a) (w 0xc5416786470f2e 0x116c318899681d3 0x5c61828a390cae 0x48409181ad0095)) (q (w 0x11c42a3817101b6 0x1c3c1d68773077a 0x1e1c04b80a1089e 0x16dc2d387bb05ce) (w 0xc540ab8207059e 0x16fc3c485c10efe 0x1cb404e876912ae 0xa43c1810d0e92))) (q (q (w 0xe9c20241798e3a 0x2e437783f7089e 0x93c1298009026e 0x1c3c2d3833f0666) (w 0x255c2e0877f01c6 0x3a443b875a826f 0x1dfc0ab8737026e 0x2743b484c10b82)) (q (w 0x1ac38e80290f06 0x1b641aa82cf060a 0x16dc0bc86470f4e 0xc542df8789040e) (w 0x255c08687490e5a 0xa94144825c81d3 0x39c07481cb00de 0x190c37986d9060a))))))) (q (q (q (q (q (q (w 0x191c32687970f4e 0x130404e806b02f2 0x1c7401487830b6e 0x1cb418a8207059e) (w 0x17043bf810d0e92 0x1ae4ab85bf0f12 0x1be20c854307a1 0x1ba04ec4c10bcd)) (q (w 0xe543b983bd08e2 0x169c2af85231026 0x17043bf85bf0f12 0x143a074c64f0cfe) (w 0x16fc3c485010a7a 0x1e1c326879f072a 0x1d2416782e701d2 0x1ac04b8957021a))) (q (q (w 0x1b6a09bc0290f06 0x28620bcc0e308e6 0x15f40a084ed00da 0xf4429380910732) (w 0xef4238878f13f6 0x23243b9853d0832 0x125c05c84490962 0x140409b81790e1e)) (q (w 0x1adc3cf80e90f0e 0x1eac43a862d0cfe 0xb9c323864f0c9a 0x1e242e185b70b4e) (w 0x20642e0877f0b7e 0xb3c38e80290f06 0x8944ab810d0e92 0x1b60e1809700d6)))) (q (q (q (w 0xb0c10185cb047d 0x942e582468123 0x14ac366867f07ae 0xb0c0e185b70a02) (w 0x1dfc23883bd00d6 0xa43c184190b82 0x2e62df87890a86 0x24405c80fd0f0d)) (q (w 0x1ac1618a610ee6 0x1d2418987690386 0x1b4421870f12ae 0x26442f3406d821a) (w 0x11c4260809180de 0x204c1ca8773077a 0x7543c3855f0a46 0x1e242d3806d0e6e))) (q (q (w 0x1e0c2e0877f0b7e 0x70c035871d0052 0x272036c10d0e92 0x1b417587970de6) (w 0x1c740148783012e 0x255c0868749059e 0x2e646b817880db 0x49c206808507d5)) (q (w 0x242074c563008a 0x1dcc1de809188e2 0x11341ca84b101d2 0x1e242d38497089e) (w 0x20642e0877f0b7e 0x1b403580290f06 0x28431480b880d7 0x170c035870f11ae))))) (q (q (q (q (w 0xa43c185c10efe 0x4343a482cf0e3a 0x6c4091402992ae 0xd5c375406b87d6) (w 0x235c0ee835080db 0x31405e870f0012 0x3f601485c301a2 0x4362e188d706a1)) (q (w 0x24625880910f05 0x1c3c24b844d0fbe 0x1dfc1de82f7021a 0xe542df87890b82) (w 0xa42af85a70a46 0x1e5c0fd410d81fa 0x235c23a82e50c8e 0xef42e185b701c6))) (q (q (w 0x16fc3c485c10efe 0x4de3a48957059e 0x11343ef83950121 0x4dc3878497089e) (w 0x17043bf83bd0b4e 0x70c0f685bf0f12 0x24607e8029021a 0x1dcc24983ad089d)) (q (w 0x2462d380fd0122 0x16fc3c485010929 0x2443c384930b4e 0x169c17b40fd8ee6) (w 0xb0c3df8736821b 0x80c311823f0f26 0x103401287e90226 0xb3c2b184930592)))) (q (q (q (w 0x7041278736826f 0xc14174820303aa 0x188c3ad87a70f26 0x1fac08883570c42) (w 0x11cc09b87690326 0x25c40c85b70f06 0x2f40048773007a 0x1e1c0688749059e)) (q (w 0x31438780e30122 0x17043bf802901fa 0x8341bc413792ae 0xce40e08333025a) (w 0x5062e1824f068e 0x1cdc0ea853d04f1 0x1da4036875b0282 0x169c09b84d10bd2))) (q (q (w 0x16fc3c485010b6e 0x1dcc01e80970926 0x3443a480bd0012 0x1c3c07180910f0e) (w 0x1dfc01480fd018a 0x2852036c9570b82 0xba439b864d0f3e 0xb3c03681c303b2)) (q (w 0x2f43a4803d0012 0x3f404b80d1018a 0x16fc3c489570ee6 0x1b604887870052) (w 0xbac326879f0271 0x101207ec749012e 0x169c07e81378b9a 0x16fc3c4806d0796)))))) (q (q (q (q (q (w 0x2443c3895705ae 0x125c06284048283 0x76c0a0418b8b4e 0x2f409b41418386) (w 0xf2c2d381410012 0x506014809100da 0x4342e788d70579 0x255c2e185a7080a)) (q (w 0x1e1c29f85c10efe 0x62c38785bf0f12 0xa4048806d0796 0x80c2e58048831b) (w 0x63406888d71392 0x14fc2e1875b0282 0x1c3c2df87890f0e 0x24403683cb0316))) (q (q (w 0x255c2e0877f0052 0x1cdc0ea80fc8283 0x272410181c1049e 0x1d2446b8009059e) (w 0x170c0c680d1017a 0x14fc2e0877f12ae 0x1c3c2df87890f0e 0x24403683cb0316)) (q (w 0x141207ec1410052 0x6f432381490f4e 0x235c00482cf05d2 0x25c06880bd0e92) (w 0x1c3c07185c30b6e 0x24403683cb0316 0x255c2e0877f0052 0x4dc07e81c30282)))) (q (q (q (w 0x169c048806d0796 0x255c18e89c080db 0x1b439685bf0f12 0x1e0c25881288123) (w 0x1c3c24b83d3089a 0x1e1c0fc80d10122 0x70c03680290b4e 0xc640b840fd8e6e)) (q (w 0xd2c3ad876905ae 0x2437782f5068a 0x255c10385b703c6 0x16fc3c48547077a) (w 0x1dcc238806d0e5a 0x3142d3844f075a 0x125c01483d30f06 0x20c2094c5c10efe))) (q (q (w 0x5c44dc80db004a 0x4a43a482cf062a 0x1dcc1de854708e2 0xf4c2278783075a) (w 0x16dc2d38497018a 0x81c01485c10efe 0x1e244ab806d0e5a 0x4a607e87370b7e)) (q (w 0xf941f48081008d 0x55c3b9855d075a 0x4a4387831d027e 0x16fc3c4895701fa) (w 0x1cb440c85c10efe 0x1bbc0b8404780da 0x1dcc1de854708e2 0xed42278783075a))))) (q (q (q (q (w 0x2f4167831502ae 0x7840f980090e92 0x17043bf85b70b4e 0x1b439682070052) (w 0x11c2df878912ae 0x23400680b2817b 0xb3c45d81b3060a 0x1e1c396874903fa)) (q (w 0x77c1a788f2801b 0xc5400682328167 0x194431d80b30e92 0x144c35d86c50f4e) (w 0x125c062844f072a 0x10dc2db85a7020a 0x255c1038029027a 0x150428080470386))) (q (q (w 0x1b439680bd0f0e 0x1442006c5bf0f12 0xb3c18286550ffe 0xc743c381c30e92) (w 0x94c19c40fd8e5a 0x38c05980fc8253 0x14042a0800d0e1e 0x169c02380bd0f0e)) (q (w 0xa42e0877f0b6e 0x255c036872d040e 0x1cda006c5bf0f12 0x3401487c30122) (w 0x144c04b87e0808f 0x19543c987ff1176 0x1d2416781d1060a 0x38c18e8157008e)))) (q (q (q (w 0x17043bf85b70b4e 0x15042808957040e 0x16fc3c4806d0e5a 0xc540e88844808f) (w 0x23a42a08501059e 0x125c062844f072a 0x255c2d380470e1e 0x1cb401485bf0f12)) (q (w 0xbda023c00d00da 0x3401485a701a2 0x169c2ae88128123 0x12e03e804a8167) (w 0x5c406d88310242 0x3141e9878308e2 0xef409f85470e1e 0xc540ab80b30ee6))) (q (q (w 0x1e1c0488749059e 0x1cb4103800d008e 0x255c2db802900da 0x17043bf85bf0f12) (w 0x1c3c18a813e801b 0x113c06980c90e92 0x1dcc2af85cf0e5a 0x255c2d380b30a46)) (q (w 0x17043bf85bf0f12 0x55a014c00d0766 0x1cb43a4844f062a 0xa40f781f7003e) (w 0x1e244ab85a70766 0x342e0877f0b7e 0x7c2e6844e8053 0x11e00680230b4e)))))))) (q (q (q (q (q (q (q (w 0x342d380d305ed 0x25c45d406d808e 0x19541d78793089e 0x38c09f83050ee6) (w 0xb3c00685b70b4e 0x55c10380290f0e 0x1dfc0368749062a 0x255c2df87890b82)) (q (w 0xef43d5894a8123 0xebc28987730d76 0x1c3c064844f072a 0xc540e881570122) (w 0x16dc2d382070a82 0x342e0877f12ae 0x1d242df87890a02 0x246014878700da))) (q (q (w 0xec4f381690205 0x17042e185a70192 0x172c12140b38006 0x80c048872d008e) (w 0xa43c3853f1392 0x1e244ab85c10efe 0x10d42fa40bd8b7e 0x7405e877281fb)) (q (w 0x1c3c2d3844f075e 0x34048872d0166 0xb3c32382e6803b 0x25041eb40bd8e92) (w 0x137420d802f0172 0x10d42f886ab0c26 0x117422d81670866 0x11d44e4820b0412)))) (q (q (q (w 0xbe07183bd0a7e 0xbc3b9856307d1 0x2f43d3869d0dc2 0x33c01080190e3a) (w 0x1c3c071801d012e 0x255c2e185b70166 0x17043bf85bf0f12 0x1d24006800b1032)) (q (w 0x1cb4014878700da 0x250408a401d8122 0xbe20d819107ae 0x117422d816701f9) (w 0x2e63d3869d0dc2 0x44c4c680990be9 0x9401780b90c42 0x80c10582090486))) (q (q (w 0xef429f89c901c6 0x123c3b9870f0f06 0x11a42e78493092e 0x1e244ab85b7003a) (w 0x2c2e0877f0b7e 0x11c0148787001a 0x244396806d0e92 0x1c3c24b80b2803b)) (q (w 0x244396801d1086 0x19e2006c00d00da 0x1e0c03784bb143a 0xbf44a5401d8bd2) (w 0xef434e87ab08b6 0xe543fc87828053 0xbe21688c90bd2 0x230404f88c31211))))) (q (q (q (q (w 0x12ec35084d90d32 0x1e0c1ce83970832 0x10b42db85e9003a 0x343bd846d077a) (w 0x1e242a185c10efe 0x1da401787730b7e 0x1dec40c89570626 0x762e0877f001a)) (q (w 0x1a4435d87d70885 0x1e1c280839b0052 0x16dc2d3853b0abe 0x10b42df878912ae) (w 0x1dfc006877b08da 0x1aec289402f8b82 0x1e1c280853f0052 0x1e1a023c1c303da))) (q (q (w 0x110c3488029118e 0x11c17b8097018e 0x1e244ab85b70b4e 0x11b41e5842d0b7e) (w 0x17043bf800d0ef6 0x21543c34029805e 0xbc01483950736 0x1d24006877b0b4e)) (q (w 0x21c1654029803a 0xbcc139838d0522 0x7b43f6852114c2 0xbda017c5630b4e) (w 0x11e3fd80c703d6 0x158c02283eb005e 0x743a480290ee6 0x7600688190b4e)))) (q (q (q (w 0x169c17b86610c55 0x1dec2e0877f08d6 0x70c5054029801a 0x17a43c184bb0052) (w 0x1dec3b485bf0f12 0x94118402f801a 0xe3c2f381270df2 0x7dc00487f5016e)) (q (w 0x12ec01481c303c6 0x17a42a282b10f06 0xbc3c387ef0e6e 0x1c3c006877b0b4e) (w 0x16fc3c48957040e 0x15fc30940298ed2 0x14b42f8804f01ce 0x1eac0dc864508b6))) (q (q (w 0x2b437686f90d3a 0x81c21688ad0bca 0x1d6c2ed82d7098a 0x1fd41a5833d0e3a) (w 0x7dc39b80090116 0x16dc2d387ef03c6 0x1dfc2df878912ae 0x1da4006877b0b82)) (q (w 0xa43a4404f8386 0x7439683150632 0x88a00ec70f12ae 0xec30d82470522) (w 0x173400e406d800a 0x2462d388c6803b 0x81c01282430e59 0x18544a583d50406)))))) (q (q (q (q (q (w 0x110c34886970f56 0x2443c3853f0736 0x169c17b8097018e 0xef421689570b6e) (w 0x1dcc23685bf0f12 0x17043bf800d0ef6 0x9404b8122815b 0x116c1ea844301b6)) (q (w 0x1b0c34e867f0f6e 0x14fc1cd85130d76 0x11b41de842d0a02 0x2e60bb81208167) (w 0x19a422d838701b6 0x8bc31986370d3a 0x151c05b804f055a 0x1cb40048737040e))) (q (q (w 0x7b40f181f703e6 0x2b40e180b30f0e 0x16dc3b983bd08da 0x10b42df878912ae) (w 0x17043bf800d0ef6 0x13e38785cd003a 0x8b41c38025139d 0x2102056c6330cca)) (q (w 0x1d6c1a2871d098a 0xc1431a83570f62 0x9406d822d060e 0x2b43d381270242) (w 0x8b4012806a8167 0x19a43ad8637068a 0x2cc0bb838706fa 0x2dc1bd82ad05ea)))) (q (q (q (w 0x2439b82070052 0x78c0fb81f30e5a 0x255c2db85a703da 0x1dec40c85bf0f12) (w 0x1c3c2e6801d001a 0x2b2014c1c3009e 0xd5c43587a7056e 0x219a035c20705ae)) (q (w 0x2b61a18737055a 0x1ae056806b0eb5 0x2ce0f580450ff5 0x255c2d3806b05e9) (w 0x1c3c00e85bf0f12 0x270439b406b8b9a 0x1e1c00481df017b 0x1cb403580b7003e))) (q (q (w 0xa43c3802f0166 0x16fc3c489570386 0x173400e800d1032 0x24f2014c04f0e1e) (w 0x1d6c31982d706ae 0x150410380ad0466 0x1d6c262813480d7 0x1ac0e687370686)) (q (w 0x1dec3c387fb004a 0x131434c844480d7 0x10b42d38523072a 0x17043bf800d0ef6) (w 0x114035872c815b 0x2b43c387fb005e 0x25c06180c70e3a 0x13c01482f705e6))))) (q (q (q (q (w 0x16fc3c489570b4e 0x1c3c00e800d1032 0x285c22140298b9a 0xef4236839b0a56) (w 0xa2017c501085a 0x288c34b40298b96 0x11b421684bb087e 0x69438e404f8736)) (q (w 0x1ae04b80af0242 0x1e0c120880f01b6 0x14fc1cd85cd009e 0x16fc3c485b70a02) (w 0x11b438780290e92 0x17043bf800d0ef6 0x170c0368090809f 0x2c438c406d8b7e))) (q (q (w 0x16240738415015e 0x212c221826104ba 0x190c33e845b07a2 0x193434e867f0f6e) (w 0xacc17286470c9e 0x17a439b87690a86 0x7421685b700ba 0xa43a48957059e)) (q (w 0x11b42df8789077a 0x70c2e0877f0ef6 0xf2c027878700da 0x2b6006870f0b96) (w 0x10b405688b7087d 0x17043bf877b08da 0x255c45e864f0f6e 0x70c0148749003a)))) (q (q (q (w 0xf2c027878700da 0x2b6006870f0b96 0x1b5c2f384a70bbd 0x1e5c3d586f3015a) (w 0x744ab88bd0c8e 0x1e241de80290e92 0x17043bf877b0b7e 0x774004808b0386)) (q (w 0x172c1e5806d03de 0x13c3c3800d0e1e 0x240436b806e809f 0x193c34e87ab0cfe) (w 0x23c092406d8c8e 0x127c21580e9010a 0xc46483ff008a 0x1bc042818280df))) (q (q (w 0x23241ff849f0856 0x127c02283eb09ce 0x174165883680df 0x40c3fd800900ce) (w 0x49c0928021011e 0x1e0c2f4842709fe 0x232402283eb00de 0x172c0278773093e)) (q (w 0x3440c85c10b86 0x1ba4173404f8e1e 0x49c092809701b6 0x1e4c42d405d859e) (w 0x8d43c386350a46 0x17401283e31112 0x1c3c2db85a709fe 0x255c10382cf003a))))))) (q (q (w 0x1d242df87890a8a 0x17a43b482b70052 0x2e202ec04f0e5a 0xb9c1c380db012e) (w 0x1e9c3c98669060a 0x8d431986350c6e 0xadc02e83eb004a 0x20642db85e90ed2)) (w 0x1d24167801d0e1e 0x15144ab82070052 0x16fc3c4804f0e5a 0x5d8b96)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839327414026728328683785285681156),(6,2023637),(8,1785062519713071088108513899126789),(14,16576356376),(20,16577372184),(23,2393581855892634958362446972370964),(27,21762362033678585266511876),(30,110512261234745),(35,332154142351637946710604890702104482750600),(36,70125076996477583451422852),(37,900812295256481924),(39,16577273880),(42,296760788041313190439944448717391366594693),(46,1112512817515798552),(48,213858098855952),(53,68010047035895945667977237),(54,420608613716546144493177911216474461495314),(57,202317118971913),(58,106114550341789),(72,74659729681894429093560452),(73,1108012514208456860),(78,25502162973),(93,8412530538214551486492),(94,6346143887646800666665),(102,135252212498591),(117,25993897523213369436422148),(118,64382199801014222205427859),(128,963857191877664917),(134,135801834078356),(135,135254226051241),(148,1058449279075852442),(153,7121285482900595490973),(156,1603338098971320356),(159,31133049917339089525612569),(169,66497819940297229112336524),(172,792376530320781444725915140127),(178,12986944727638819987479),(180,972864940955304072),(181,846779545088639120),(182,9076667381809801404573),(184,160630559239934251580816217814850313961494),(188,693275741660924309344107044884),(192,59489889687644719326815724927050891286),(202,19344510362924130330935312),(205,123706736386205),(218,89464347826477860678557704),(227,1603338648726872099),(256,74357498235986974998978729),(264,1040434329870999715),(270,1040437629076840592),(293,89463204128345290686365721),(311,103366241099933),(321,108203214755541699262816303),(333,131407545860283),(339,11806208973589243617321),(343,1067478470241067140),(351,7121285486199130292377),(352,74356059173768196061970585),(355,71333744647247421903184017),(361,218256615301124),(364,216057726263300),(369,29319698135462782496579621),(380,9002853380617992962196),(392,3726688208735562776580),(402,10920801290145732263961),(403,1044928033423917201),(407,584365431650461100515561529484),(408,58337607614446371710673040),(432,1783460091014864912),(435,2324550991755692195856),(439,106115691372688),(440,7969898756287098986646),(442,6936818045461833441437),(495,7416352279300283998233),(503,224307486343244),(510,973123633484091255527666499604),(514,73752887684684622135984260),(517,8154384221869138354346),(523,67077122334756),(560,8191327264457341984921),(563,9076798001593365741705),(576,527417468764034219185229938824),(601,1837526928593756245),(603,25502113821),(604,107598235323386772274618404),(625,105565196328985),(628,765076263939606970228950638612),(631,3726625144595340927001),(635,4990047236500418152209701249122505),(655,609140252363733295253490827462),(663,128106528039079),(667,9076870067983295520934),(681,73752998423696959128125608),(688,1031434826929193093),(695,3726625148993387438105),(722,15938536383717355175986),(753,195719982784548),(758,1107991623756079270),(759,213862125879372),(761,218255339962372),(763,217706389553168),(764,220459195646028),(765,224852409729028),(766,224853215133712),(768,3481897),(769,3394583752917836398612),(770,3547417),(774,3219725),(775,3350797),(776,15385134061506068627506),(777,215507366297616),(778,3481929),(779,283758665650216990),(780,4501419933535065227332),(782,11363577187812761837593),(783,31435650361176763058749469),(786,3449113),(791,158882517467152),(795,3449129),(796,2109509264084285687177835008262164),(797,3547433),(799,3416365),(800,2531629),(802,3547437),(804,210471871640996663293414473753),(805,20737638492),(808,3547445),(813,3547447),(814,3383611),(815,3416379),(816,1098984424501321892),(817,16040960191),(821,3547457),(822,3187039),(825,3763460089245669244944),(829,3449161),(830,3481969),(832,2695465),(834,216061149134924),(835,217710416576588),(836,1107989974220087459),(837,208913719320605),(841,2793753),(842,3449173),(846,3383639),(850,2924887),(852,12617996332616766644249),(856,192967377928208),(859,3514721),(860,32439150084116),(862,229255154540580),(863,3449189),(864,3121509),(867,3023207),(869,842273747243344016),(871,8154447273364171366557),(872,12986944725439595806752),(875,7261357680959358016732692570628114),(879,15237560108916392214578),(880,93696104730989123407880214),(881,986394433817075869),(883,16510656725),(888,68009493737162027396333704),(893,855787295844049043),(894,12544177830021266874388),(897,12544222867670566584388),(899,7416406362082727370777),(900,13208400242012121243686),(901,1581152),(907,1391662868298637332),(919,12544673227083547353108),(922,1098981125563588756),(924,1523835),(928,815246651317002388),(936,12617949332),(944,99517145063570),(945,1098995419684708521),(958,1098984424098472083),(965,12617949348),(966,8043699254927570722989),(967,13208337187768711438383),(969,3416373),(970,3113019),(971,3449141),(972,3911115109376611991556),(973,3416405),(974,1387139475247112212),(975,3481957),(976,2924853),(977,1391669466240925732),(979,3383607),(981,3383655),(982,2941285),(984,3416445),(985,292766415130648621),(986,1387141124581662740),(987,3514709),(988,3121461),(989,11363649243757465215017),(991,11363649243757330972717),(992,11363446580124630491177),(994,123706736386201),(995,3247009808025143975956),(996,2793781),(997,2433305),(998,26297272775342534433120264),(999,122060220833990),(1000,9039949558238112309417),(1006,1108019664322732185),(1009,9076761955201811939474),(1010,3911115109377417396240),(1011,111225012791237309633003550),(1012,19607897928538539447156311339269521416),(1016,2629941),(1017,1108019664121430217),(1018,1098981675319369875),(1019,12544177830023884120084),(1021,574473094970082794893887996036),(1022,1098981675319500963),(1023,3416421),(1024,257522057127301517024545808420),(1025,106114751733918),(1026,2810153),(1027,869295345141883030),(1028,1107986124452839568),(1029,864791195288018997),(1030,23958863964),(1031,31435797993683845814755348),(1032,106115691405456),(1034,1044961021927170212),(1035,106389051208817216625811481),(1036,2023623),(1037,3121493),(1038,25502122043),(1039,609136625549349430874531766425),(1040,574473397496703618129044045960),(1041,135255501349080),(1042,8560329682331811217544),(1043,19647110842791150504640532),(1044,19647221536769141228437524),(1045,842273747243442339),(1046,1535756613347213332),(1047,134155989614775),(1049,217897094025069719532482011141),(1051,1044931881915932808),(1052,56523776100114064710279313),(1053,12752183446),(1054,797232253143072912),(1055,846779545894019226),(1056,25502122035),(1057,135801766092825),(1059,3837377668281709010985),(1060,126033652970117782038814745),(1062,1657381843987144752),(1063,2531450),(1065,128107467563177),(1067,13134550211474074542121),(1068,1387141124581662756),(1070,824254399589310608),(1072,1040457422299799716),(1073,11363577186163292930073),(1074,732891635790277066021579030536),(1076,1711563578450681892),(1077,93695551328666912121307177),(1078,1040457422434017446),(1079,1108003718115410073),(1080,99135496273106796059893768),(1081,73753035317176858062405765),(1082,3514649),(1084,102761941677051505598177305),(1085,118210252169369),(1086,693272114366956623696335413268),(1087,102762421346446116274118676),(1088,693275741587177865995402526740),(1089,1603336998385950756),(1090,972895730301067417),(1091,1603338098971418697),(1093,1337626270712234020),(1095,1108003718115410067),(1096,125906699329705),(1097,1108012514678333609),(1098,1098995419684708509),(1099,73752444949280313653895266),(1100,1715928639411601476),(1101,106114751766686),(1102,108203214751036999385817126),(1103,869297543829512349),(1104,93694961032856553415655449),(1105,9076761955202013356184),(1106,57180779315248),(1107,67077189271600),(1109,100059920670745),(1110,4501419933535065227284),(1111,3394597273062768812057),(1112,6896781864114308599321605406228500),(1114,135252212367399),(1116,11363446581224343371796),(1117,93091014604861155041419284),(1119,12544339963460102823956),(1121,3800475185030400983044),(1122,3113146),(1124,905332389907341465),(1125,1112491924445757597),(1126,1715928639411601444),(1127,468429892758167588),(1128,869294244891959444),(1129,117110136406169),(1130,4501442451533336322068),(1131,100067638190105),(1132,812120101421584147896101642248),(1133,93696104703966975753502742),(1134,2023526),(1135,11363577186163293044761),(1136,11363577186163427287065),(1138,215421214167873402515579207705),(1141,125350030417989),(1142,25502179420),(1143,227807566732857310913233305620),(1144,12148048020),(1146,14362787959),(1147,15436529783),(1148,999881587158622281),(1149,936859236566376601),(1150,1878051628054650948),(1151,103368729025234195102449734),(1152,103367511445551387431854150),(1153,1387141124380196884),(1154,56826413396899792099238028),(1155,103367511405016791560798230),(1157,73752998423695309793427588),(1158,2531420),(1159,7969961814378463568008),(1160,9076793500193768792262),(1161,864783497632882741),(1162,1107989974220136617),(1163,11363649242107862163476),(1164,9076653868810956382352),(1165,12544200349672563974164),(1166,56825896815999337094086801),(1167,13134550211474074476585),(1168,93695551328666912121331753),(1169,1067482317055295675),(1170,1058450378654703789),(1171,1058450378587480221),(1172,7969898756287098986644),(1173,118210252169375),(1174,855787295844180131),(1175,6247120823229078816654041624477700),(1176,14648101934000496779284),(1177,972865490711134341),(1178,14021056770476006350868),(1179,135255501217945),(1180,16040960174),(1181,11806208975238511042601),(1183,1098981675319402643),(1185,11843061926041078833193),(1186,11474127044566887727124),(1187,1108016365720641702),(1188,36876074875927667220848708),(1189,108203214751036998446268454),(1191,693273020766173429488393814033),(1192,1108014166764740806),(1193,1099008066954502308),(1194,9076834012795984167062),(1195,2023478),(1196,12544222866021097381913),(1197,1035923583082487973),(1198,19608019702233996458672799008914849812),(1199,9076761955201811939477),(1200,27040902729827892490211995585688770869606115123208),(1201,257522057164262565765324521540),(1202,160949132024145109882421641236),(1203,2941237),(1204,990910129816969369),(1205,105564995911839),(1207,53331213131801),(1208,1108019664255721673),(1209,869298093987987519),(1210,134155922497737),(1211,6896623450106886094795237938077716),(1212,2109620691987555093833865152856072),(1213,12544213862120780636180),(1214,693275137234948523123475161108),(1215,3911115109377887330308),(1216,1783452393560940574),(1218,14610114065644726239257),(1219,108203214769053048236687430),(1220,99516675235989),(1221,208919894335645),(1223,11806208971939439124497),(1226,1071984270166646947),(1228,3579051196404113580057),(1229,1585320400852819985),(1230,12544200349122673451028),(1231,2089338279663635848318868003258393),(1232,232759024658453856363122933785),(1233,125909182521527),(1234,549489188224540740),(1235,32040260867454665727688722),(1236,103064173001319434529439752),(1237,1785062519713513823463338049437704),(1238,8560329690579020873890),(1240,125906229502109),(1241,4501460448337377771561),(1242,67077592121424),(1243,2924666),(1247,209464347918384),(1250,3911101602428839280644),(1251,73752887702700670785781960),(1254,1098981125563719849),(1256,1108019663248892073),(1257,125906699329699),(1258,11400637341584805478450),(1259,15287907014046245941536782288240689172),(1260,292179541232665052705399709718),(1261,4095460943029506129936),(1263,29319661241960341292097561),(1264,74356907868122320521592981),(1265,74357498235990273265303717),(1266,2324550991755490869264),(1268,103367511432038939215175750),(1269,15571017941),(1270,105565330546713),(1272,2924636),(1273,6678387944609091960924),(1274,1572961),(1276,4501442454832206774352),(1277,99135717634043377827258376),(1278,195724143550565),(1279,1076465876877131934),(1280,1031421083302305958),(1281,9003056068988899598469),(1282,135255501217993),(1283,3113067),(1284,114851273619632348413018128),(1286,89464237146016167670128678),(1287,972865490711019541),(1289,468424944150487081),(1290,1603338098971156525),(1292,32040113316027771239383056),(1293,15504023768),(1295,881516070503235678486194061332),(1296,135255299915945),(1298,468429892758429764),(1299,134154848641193),(1301,3113011),(1302,1769961385082691605),(1303,846782119958074001606855548953),(1304,1107988324952694953),(1305,103367511405016790554009622),(1306,2029371556979827408900),(1309,1765463836863447070),(1312,436895896857649177),(1314,1040457421293019305),(1315,968380035039084688),(1316,13134550210372348321833),(1317,11363446580124630360083),(1318,983043179518018319343650381853),(1319,7969817686545936883848),(1320,105015105847459),(1321,1441187619047645225),(1322,1040450274467438761),(1323,1878051625906905124),(1324,125905424130194),(1325,11806208975238309609497),(1327,8560194570494699405465),(1328,905320293467455641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1809945,get4 s1809945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1809945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161427585fd0965 0x8bc2be84530572 0x744384852b0f1e 0x1b2423585450a02) (w 0xc1407386b30c6a 0x1be16782070caa 0x1da409281ad1041 0x8bc11982b7004a)) (q (w 0x1f9c1548980810b 0xea42b983f70946 0x148c29085f30e6e 0x70c0e281cb039e) (w 0x3940378787010a 0x1b4c18280db01ce 0x16dc2d386550c6a 0x1dec40c85c10efe))) (q (q (w 0xb3c00e870f001a 0x255c10380290e92 0x1e24027872d0a8a 0x172c02e87830b7e) (w 0x148c1ca870280df 0x11ac21685a70386 0x343bd85c10efe 0x22e0e88510810b)) (q (w 0xb92056c54510ad 0x1ffc0568787010a 0x172c03787930f36 0xb3c00e805d0f06) (w 0x13c39680290e92 0x1762df878912ae 0x1be432868107ad 0x48c04b806d05d1)))) (q (q (q (w 0x36c20c806f004a 0xb3c1de817101ca 0x1b62368545040e 0xae401585f306c1) (w 0x8bc11986170a12 0x1eac300886b0a56 0x81c323864d0f4e 0x1ac174402b8a8a)) (q (w 0x36c03687830056 0xef40b880e501ce 0x11b42a28207059e 0x1c3c03582e680db) (w 0xb3c1de817101b6 0x1cb410380290e92 0x1dcc236801d009e 0x17043bf800d0ef6))) (q (q (w 0x16dc4ab85bf0f12 0x162c363852c80df 0xc411585f70afe 0x10642a285b710e2) (w 0x15f4259843e810b 0x1e6c480852d0dae 0x19dc33c869d0f56 0x81c21685b7010a)) (q (w 0x21623683bd0a8a 0x1edc22a897b09b9 0x1bc323864f0d3a 0x10b4042878300d6) (w 0x1ab42fd80e701b6 0x5c407281c50be6 0x151410382cf077a 0x1dcc03681cf08da))))) (q (q (q (q (w 0x343bd870f003a 0x16fc3c485c10efe 0xa43a485b712ae 0x17602e804f0e5a) (w 0x73c2f985fb0109 0x1e0c006877b038a 0x5c407280e7093a 0x1c3c24f8773077a)) (q (w 0x81c0148749059e 0x13c3968545003a 0x16dc2df878908d2 0x1ae4ab85c10efe) (w 0xb92036c24d0665 0x39c072806b0056 0x127c3b983bd02e2 0x1dfc2db805d08d2))) (q (q (w 0xb3c00e870f0b82 0x255c10380290e92 0x1e24027872d0a8a 0x1e6c397401d8b7e) (w 0xc143c386550a46 0x16dc2d3820703a2 0x1dfc07185bf0f12 0xc5c16781c30b82)) (q (w 0x343bd80a912ae 0x1c401b4029803a 0x28bc088820b02ce 0x181445083050d52) (w 0x1a4434d87a70d3a 0x10b44d58879001e 0xc5c167846f01c6 0x943e6400f8152)))) (q (q (q (w 0x17043bf82030486 0x343bd8957062e 0x1e0a015c72d003a 0x941f4849907be) (w 0xe6c3b9802b0fd2 0x3c1ca85230f0e 0x16dc2d380290e5a 0x38c40c85bf0f12)) (q (w 0x70c2e0877f08de 0x2a44ab8317059e 0xa600e800d0ef6 0x158c2af88eb0ee5) (w 0x1e1a007c72d001e 0x4fc0e887730aba 0x16dc18b8029001e 0x1dfc2df878912ae))) (q (q (w 0x74006877b0b82 0xa626289d6801f 0x184428089770f0d 0x176c45086550f36) (w 0x232c3ad82d706ae 0x1e242db80290e3a 0x172c071842d0b7e 0x169c0e1810d012e)) (q (w 0x74237800f0e92 0x1dec4ab85c10efe 0x1f1c38e402b801a 0x19841a5804f8eb6) (w 0xbcc0868097085a 0x3c3a485a70386 0x74006877b08de 0xaa007c5c10efe)))))) (q (q (q (q (q (w 0x170c007876913da 0x1ecc39b400f803a 0x1c74465834f0eb6 0x43417980970052) (w 0x11bc071842d0b4e 0x343bd85c10efe 0xae4ab801d0636 0x176450865b0b49)) (q (w 0x1d6c16b83570bb6 0x1ae18d826f068a 0x1ac38e80a30051 0xac0f687870a02) (w 0x10b42df87890b6e 0x17043bf846f01c6 0x7418d800d0ef6 0x4401b402992ae))) (q (q (w 0x44c4be820b00e2 0xc143548a2f0222 0x193c3d3869d10ea 0xb3c05482e90c8e) (w 0x16dc39680290e92 0x38c21685bf0f12 0x1dec2e0877f08de 0x7418d800f001a)) (q (w 0x2514182401192ae 0xfa2014c2cf0152 0x943c184990b96 0x1fdc0898881072a) (w 0x195432c879b10ea 0x1dec23780e31032 0x4409f8773001a 0x17043bf801d0636)))) (q (q (q (w 0xae4ab85bf0f12 0x253c01bc0271469 0xda035c31b0226 0x15141194037805a) (w 0x1ac3138601006e 0xc14183835d06be 0x44103846f0056 0x3c18d85bf0f12)) (q (w 0x742e0877f01c6 0x16dc4ab800d0ef6 0x4543e5822c8057 0x184c01b82b5031e) (w 0xc1c16c835d06be 0x8ba01bc31b060a 0x195c3008545056e 0x16dc01580a7006e))) (q (q (w 0x343bd846f01c6 0xc6c0088207001e 0x1e242e0877f003a 0x1c72008c9570b7e) (w 0x25c05182f50696 0x74006877b0b4e 0x13a015c0110ed2 0x185a01bc34b067a)) (q (w 0x1aa411782d702ce 0x1a7431d8305060e 0x38c348869b0f4e 0x2564385404f863a) (w 0x13c21680110ed2 0x16fc3c482070a8a 0x343bd801d001e 0x16dc4ab85c10efe))))) (q (q (q (q (w 0x77c05e8786809f 0x1c7449f800903c6 0xbcc17a801f009e 0xa43a4802b006e) (w 0x16dc2d38207063a 0x38c21685bf0f12 0x1dfc00e846f12ae 0x3c006877b0b82)) (q (w 0x9ba027c0110ed2 0x1a4c4ac406b8696 0x1c742f4878302f2 0x1c2a037c42d00d6) (w 0x21616782e909d2 0x255c042806f0e91 0x1dec2e0877f003a 0x13c396800f001a))) (q (q (w 0x1e1a037c0110ed2 0x1dcc4cf80371122 0x255c03788430e0e 0x41421685bf0f12) (w 0x17043bf801d08de 0x1da4007800d0ef6 0x3e027872d0022 0x3c054802b0e91)) (q (w 0x36006877b003a 0x19d41f783bf130d 0x460df8220801f 0x10bc21885fb001d) (w 0x7602b86f0801f 0x53c02c812f0011 0x254a015c34702aa 0x16bc4e640378b56)))) (q (q (q (w 0x1be2d7882e809f 0x25c2042c5c9111d 0xd3416340b38b7e 0x2f62d789d08173) (w 0x2692074c5bf0a6d 0xc5445d40fd8bb2 0x44e2b088728207 0xbda09ac3410661)) (q (w 0xc8c32441378b62 0x4fe23588d4827b 0x20ca014c3170051 0x171c2d441418642) (w 0x55e2a489788293 0x147a0b8c54f1001 0x120c27b41838b56 0x63615d8a088317))) (q (q (w 0x1872049c5c70125 0xc543dd41b18642 0x6e618b89de8367 0x27620dec5ab1215) (w 0x11dc0ab41e3862e 0x5c60e6817082af 0x62a0c1c5bf0305 0x4c4257418b8b8a)) (q (w 0x40c4b3852a83df 0x150428085bb040e 0x7ee1a3833483f3 0x5cc202800301fd) (w 0x103a07fc45f13c2 0x65a0fec575084a 0x7142f941978c5e 0x30c39a4209839e))))))) (q (q (q (q (q (q (w 0x70414c83768417 0x552106c0cd0616 0xcd2029c1a700a6 0x93413b41a78262) (w 0x88e00685a88443 0x1ec449a42318b5e 0xe6c4a442418f36 0xdac12b83328493)) (q (w 0x644016811484a3 0x5c61cd8170822b 0x22520c8c36b066d 0x4c441f42558b6a) (w 0x2ac1694257868e 0x1ec442082e68157 0xc446c42598f26 0x9862c885de8063))) (q (q (w 0x996246849f0789 0x6fc10c88390269 0x222c12541bf8376 0x1d9439189130a9a) (w 0x866382875d0e76 0x92e2a5854f0ee1 0x9ae149813306f1 0xfda137c5ad0445)) (q (w 0x9d42b842738aea 0x1b2c1bc8a510542 0xfdc408833902de 0x95c1a3805b00ae) (w 0xf1429c416f849e 0x9e616788a084eb 0x199a139c57304e5 0x1c7a149c37f14ae)))) (q (q (q (w 0x233c3aa4299856e 0x1be432882e5059e 0x2b43c3429f8bce 0xa9652986670ffe) (w 0x9ce0f0827304f9 0xfb41f385570791 0xa961528748856b 0x1e8408142bd8ed2)) (q (w 0x9dc0e18510858f 0xb16162883c8593 0x5bc49642cb920a 0x1af4333416f868e) (w 0x55216cc54b14a6 0x40c2ee80970962 0x1da2179c7930f62 0x21ba17ac78705b2))) (q (q (w 0x15bc3ae42fd8b86 0xa542c043198e0a 0xc6e1aa892c852b 0xc762d085930601) (w 0xcca198c5c30bd9 0x4cc0ec896b04d6 0xd1c127816f04f6 0x24941aa82f484d7)) (q (w 0x1d741cd821885eb 0xc6c16c42198ebe 0xf1417e82190677 0xa544ca85390aae) (w 0x9ec15181d905ea 0x93c0e181df04e6 0x9ec099826b0e92 0x95c127816f03be))))) (q (q (q (q (w 0x14ca0ecc26f068e 0x9d210cc5570536 0x1624380857b05fa 0x1afc31d86d5064a) (w 0xa6439e88830d8a 0x9ae2a5873b0e7e 0x9d619d83190ebd 0xf141b989390a71)) (q (w 0x9ac13a82fd0616 0x9ae1a383310432 0x1d241a3833b0ed1 0x22c213ac1c303be) (w 0x1be437986510d2a 0x2a425d84790bba 0x1d41b5892c852b 0x102c26b4299868e))) (q (q (w 0x1d3c1cd874c85eb 0x1c9c3ff82f30a2e 0x177425d87790e7e 0x192c08142f38f62) (w 0x1cf43b5874d0976 0x23e443843198ee2 0x220a18cc6790632 0x1ddc3a9876f058e)) (q (w 0xc62163c7810e86 0x55a163c2c705e6 0x1c9c39487250976 0x14ec1dd82c70e56) (w 0x4642df85330a72 0x55e04b80250082 0x10a4163c5bf128d 0x15ac40881570112)))) (q (q (q (w 0x6fc13983f7125a 0x227c27281c304f6 0x55406b82bf0422 0x9dc0ef825705ea) (w 0x93c1a3816f0266 0xa641378005000e 0x198c0ab808885e7 0xbcc20183931022)) (q (w 0x9cc0e1827b037e 0xafc108889f09ca 0x95c17a815501ae 0x5bc099827703be) (w 0x14003824f068e 0xb220abc29904de 0x1d5c2a581030f42 0x16643c387490e5a))) (q (q (w 0x25c06b82bf02ae 0x9cc00382f502aa 0x5bc13b81df04de 0x95c12781330422) (w 0x17a414c8347000a 0x171c10d830a8207 0xf141ee808882af 0x14e418780f70232)) (q (w 0xdcc034829b132a 0x1c0aa80d702ae 0x9ec2e3837504de 0x86c0e081df02de) (w 0x4661a38005049e 0xf120abc0410039 0x180a0abc15705fa 0x1cac39387250736)))))) (q (q (q (q (q (w 0x1d9415b8292837f 0x95c0b7827304ea 0x7040e183470206 0x6fc149c24f0436) (w 0x12c40e181031226 0x14e40ab892d06aa 0x9bc17a86cb0b8e 0xfdc2b5821b0382)) (q (w 0x9cc13d81190816 0xd1c12b824f02de 0x9ac38f41bf8422 0x70c2e382110e8a) (w 0x9ec10d81c103be 0xa4a14cc24f068e 0xa6449683550962 0x95c127827304de))) (q (q (w 0x1bfa149c16f068e 0x6fc14987270152 0x55c08182991226 0x9ec2b585c70a72) (w 0xbd420583f70d96 0x84410d826f0232 0x95c127816f04e6 0xf8400e4157868e)) (q (w 0x1b2c4ca853902ae 0x102c17a83f70ad6 0x86c13782570232 0x5bc1a3827b0b8e) (w 0x171c10c401d849e 0x93c10d816f04f6 0x4f43b84119868e 0x1cb42e3826b0e1a)))) (q (q (q (w 0x70c0ef827b0532 0xd1c127821b0382 0xcec3bc413d8422 0x14e209ec13d0ebe) (w 0x9ec10d85c70536 0x55e127816f068e 0xa6417e813d0e59 0x86c0e081c30422)) (q (w 0x55c1e2824f068e 0x9cc00e81770232 0x40c137825702de 0x1e1a00ec24f068e) (w 0x171c108872d03b2 0x9c412b816f04e6 0x93c00e821b0382 0x984180401d868e))) (q (q (w 0x199433387a70f62 0x704151820306fe 0x844396411984ee 0x55e0818274827b) (w 0x1d7424c855707d9 0x554441840909ae 0x20c03f80870ffe 0x18e41668635012e)) (q (w 0xabc1018291141a 0x55c13b827d0382 0x9bc3af82111016 0x152c00e874b059e) (w 0x9cc0818765027a 0x1412b824f02de 0x55c13b407f868e 0x9cc3b2807f0546))))) (q (q (q (q (w 0xd1c12b824f02de 0x21a203fc13d0206 0x19343cb879f0de6 0xbb421e874e8107) (w 0xa7c42380830366 0x202c09e807f0a96 0x9bc081801d0422 0x93c12b816f04e6)) (q (w 0xc6c52941b3868e 0xb3c17287970cd2 0x9cc03f81b30eaa 0xd1c12b824f02de) (w 0x40c108801d1016 0xc6c08c407f827a 0x7443b28755059e 0x202c09e807f0386))) (q (q (w 0x95c127816f04e6 0x740818211068e 0x5bc139878680ff 0x4661a38257049e) (w 0x19403183791259 0x761a3801d0206 0x9dc0e082910599 0x93c1a3801d02ae)) (q (w 0x464081821102de 0xc1c2cb82fe803b 0x1e1416c87468233 0x70c0ef813d857a) (w 0x741bd892d06aa 0x5bc127825704e6 0xdec09e4157868e 0x1e140e88746827b)))) (q (q (q (w 0x55c3c5813d054a 0x24b41aa8273003a 0x95c1a3816f049e 0xce409682cb0e5a) (w 0x761a3816f049e 0x1e243d389210ead 0x1e2209ec7490d76 0x4f63c3813d0bc6)) (q (w 0x4f43ab83150e91 0xd54139810306d2 0xd1c0b7824f125a 0xaf43b3410384ae) (w 0x9cc081873b00fe 0x24b41aa824f02de 0x1fe00e834704ae 0x4cc3b281d10e75))) (q (q (w 0x1fc1a381c304ee 0x93c12b801d04e6 0x1da203fc34702de 0x77c13b8133003a) (w 0x5bc127834700fe 0xce409682cb0e5a 0x761a3816f049e 0x44203fc7f10f39)) (q (w 0x28c4034410382c6 0x28141e2413d819a 0xc4c172415793d6 0x72c12e416f859e) (w 0x32c09b41b3855a 0x2360468304826f 0x6fe0e883150465 0x234208cc2070231)))))))) (q (q (q (q (q (q (q (w 0xe6c30c41d98186 0x8462ab895a83bf 0x1a1a10cc0c705e1 0x2ac17642338412) (w 0x93e0d183928157 0xdfa12bc4c70bcd 0xef422a426b856e 0x9ce07181e284e3)) (q (w 0x9d62ac85bf0fb9 0x9f62c885971365 0xba2149c54b0a21 0x1e8c17442998f92) (w 0x164c2cb81d10a96 0xa7e1c5830c8537 0x912152c559105d 0x122040c081010e))) (q (q (w 0x21e52c80498226 0x1132089c79f0a1d 0x21a157c4490042 0xf0c3e840878aaa) (w 0x16dc2d442bd8ab6 0xeac21183ec857f 0x7c0aa40398072 0xb2602d82770816)) (q (w 0x4ea14dc0a90535 0x4ee0a68155095a 0x1644165c4bb03bd 0x1e8c17242cd8b2a) (w 0xba6520877a85b3 0x225a07fc0ff08c9 0x6ec10f42f1812e 0xbce2dc877e843f)))) (q (q (q (w 0xb2c3b942f58f12 0x16443bd83df0f0e 0x1c2c3b442cb8b2a 0x1dcc2b1872c85ff) (w 0x1e1c14d877a860b 0xafc2d685ab0e5a 0x237c3dc82608537 0xa6c191872c860f)) (q (w 0x62e0c585ea8537 0x16b42cb83070ef5 0xb7616e84e3057e 0x1c2c3bd84790595) (w 0xb7415f85ad0b56 0xb343b9429b8536 0xb2e3c3877b0f06 0x35210dc21b0fc5))) (q (q (w 0x20c17240d5811e 0x22e2c9808a85bb 0xc1e29c88530a65 0x60a18cc29b0e1d) (w 0x98218dc49f04ca 0xc961cd85491132 0x157417a83c71109 0x9f43c38a1b1046)) (q (w 0x12742db872d063e 0xce63b485eb0632 0xcee2ac8563078d 0xd261f983b911f5) (w 0x49c2c08081003e 0x1141508069104a 0xf14183830b019a 0x24c52a8937034a))))) (q (q (q (q (w 0x288417a8559042e 0xbf2040c5b7093a 0x1f141b842a1842e 0xbf44428213078e) (w 0x127404080f70542 0x20619c85eb0632 0x13043a789690e29 0x1e1a150c4b10976)) (q (w 0x1cb415f85ab04fa 0xc943b942bf9016 0x27ac0c587870ef6 0x123415f85591442) (w 0xa6c38785930b6e 0x20604088f711ea 0x49a0c5c9bf0bbd 0x1daa0d0c0410342))) (q (q (w 0x1db215fc77508e2 0xafe15f846b08ee 0x7ba166c4770599 0xaac1bf41ef8d9e) (w 0x19e41e8432586ba 0x1c3c373831a8673 0xa6c50d85510b6e 0x1cb44db808a8637)) (q (w 0x1754152853b0f0e 0xd3e47a85910b6e 0x25c1a8c041024d 0x1dec235813f0596) (w 0x1c3c0d685910efe 0xd3c2d6821d0536 0xa6c38788f50636 0x22a1a7c5e90f06)))) (q (q (q (w 0x1d541508721101a 0xb343bd408b8b22 0x119429782fc8543 0xc5413e42cd81ee) (w 0xc6404587870e5a 0x156418c82cd0f06 0x16dc2ea89750a76 0x22e1a7831b0bd2)) (q (w 0x1e0c3c382a10ee5 0x16b42e8870f103e 0xa6c2f485b70116 0x22e040834f0636) (w 0x1c3c24f84970595 0x17a418d808b08d2 0x492045c29b0102 0xc3414f836f0082))) (q (q (w 0x123407b8465078e 0x22c38782f511ee 0x206040829b0b6e 0x22e0d6819d00d1) (w 0x67601280970239 0x91213ec8cd0bbd 0x86a14dc2170582 0x7ac2024007800e)) (q (w 0x259210dc5b505ee 0x15440c1429f855a 0x2ae05582e48307 0x6242fb42a18412) (w 0x2bc48d42c182f6 0xab41c342cb897a 0x4bc48e8068859b 0x1c603881968633)))))) (q (q (q (q (q (w 0x4218dc4db08b9 0x46199830b052e 0x2214bc1c30485 0x1cda1a7c0c1016a) (w 0x4ac04a4353942a 0x4ae1018296812b 0x202203dc07b09e1 0x3dc091812100fa)) (q (w 0x130412c407d8b92 0xa8416a8a4a852f 0x16742cc82d88543 0xd8601087fa85b3) (w 0x1a24106832d0381 0x8c22741c1841e 0xe8c289432d880a 0x1de03b807a86c7))) (q (q (w 0x14d400281bb0379 0x16640894005935a 0x1e40cb407b8d2e 0x44e4a1893a80f3) (w 0x162df85510009 0xd8a0ddc0af0f39 0x8c1f441bd83a6 0x1fc1c041d38ff6)) (q (w 0x4a41fb407f815e 0xf140024129825e 0xd9637685e086c7 0x2922196c32d05ed) (w 0xdc62a585dd0d82 0x17541bac33b08c9 0x1fa078c5c101e2 0x2934055407f8626)))) (q (q (q (w 0x86a055c6130bee 0x2aa10dc2f703da 0x31c004437782f6 0x86400440b7816e) (w 0x31e3fe87f50ec2 0x1d0210cc90d0f7d 0xb4c17243798186 0xe2e2ce82ea86fb)) (q (w 0x25fa1c6c563105d 0x1e4c12c82e7096a 0x29c013811684b3 0x45e0c78612804f) (w 0x28821c9c5c71125 0x14fc01740918122 0xe8e25a85e0805f 0xe9e216846d04e1))) (q (q (w 0x145a1bcc1e506f1 0x252a1d4c39b136e 0x49a1d5c7ab116a 0x157c04843ad807e) (w 0x280c086409183da 0x7b42af8a210122 0x206402340918b5e 0x16bc2b180bd008a)) (q (w 0x4362a483a8808f 0x96204ac0f90129 0xe7407cc7b1140e 0x22bc26180a91092) (w 0x134c094425988f6 0x15c0b543a98996 0x4bc1d48153029e 0x54e00b82d2829f))))) (q (q (q (q (w 0x220b5c4210b19 0x2ec17c81f1029e 0x2ee38d8733003a 0x53e312863712c1) (w 0xb4e52987f110c5 0x14aa17cc17d1309 0x15642ea431d863a 0xaac1bb43a98b7e)) (q (w 0x19441bf83810576 0x5f408b43778cd6 0xe3624c838c822f 0x143c04d80a70621) (w 0x11ec1cd8549143e 0x1a7447f83aa814f 0x7b40244311877a 0xe12024c55f0b56))) (q (q (w 0xe1a1c2c18f0576 0xeae15d81898312 0x27c16ac2d505cd 0x55e40c8156813f) (w 0x1b8213ac5ad04e9 0xc8452043af8102 0x4a61a381288763 0xe9a1d9c5b91139)) (q (w 0x123407843a78b72 0x78e04081e281e3 0xba014c0810051 0x16f4139402f8b72) (w 0xb3618f82cc84e7 0xaa1dac31f0f81 0xd1c18c402b803a 0x44e18f81128633)))) (q (q (q (w 0x86a023c49f008d 0x171c100421b8b6a 0x1762de805c8403 0x3a02ac06300a9) (w 0x171c003400f8b2a 0xb2e23582ca800f 0xa6a14fc31f053d 0x7740e0429b8b8e)) (q (w 0x1561f880548383 0x29a007c42d001d 0x29e23d81df0986 0x17aa0eec6fb0011) (w 0x8c00443b7893a 0x129421984548047 0x9561a2825487a3 0x5521e9ca331141))) (q (q (w 0x26449840cf819e 0x1a741e941558412 0x149a1e9c0e30f4e 0x10bc45643d58a0e) (w 0x26c2fd43dd896a 0x9e23d887d004e 0x26e1a283430e21 0x20ea166c7f10599)) (q (w 0x257c033829d0202 0x1bc4af82110b86 0x8462e1878b0ea2 0xa7616889d50f69) (w 0xe8a0a9c15310c5 0x130c2f343438bb2 0x26c05d8780868b 0x2ec2a588688177))))))) (q (q (q (q (q (q (w 0x26c3c581c303e6 0xf3c210409b8b5e 0x17c147858d0b12 0x17c147816a8177) (w 0x974009805080bf 0x41c22b416b84be 0x3f43fb83cd09ba 0x19b434780bb00be)) (q (w 0xfec028860b0c1a 0x9742c685890026 0x191434a867d04be 0x1be437986f50d3a) (w 0xa3c237842d0dda 0xf3402f40138512 0x1b4c22a858d0b12 0x137431e863f0d3a))) (q (q (w 0x183c34686af02d6 0xa3c1f785ef0bf2 0x6344c740518512 0x17e50383450fca) (w 0x5041c380f90ccd 0x2a40c782bb0177 0x2572083c8af0986 0x2ea0a0c15d02c6)) (q (w 0x2ee45784c30152 0x1a5446f81530fed 0x2a437c86f30ca2 0x58e1a1879882a7) (w 0x17a081c15d0205 0x17e19086690de6 0x1e5c0d8416b8686 0xe9a02fc36700be)))) (q (q (q (w 0x5020f9c2590d3e 0x281c028414182ce 0x41c02f40138026 0x14619088af096a) (w 0x72c0d9864110c5 0x63c4f2405f8642 0x2a414f805f02fa 0x1ec41a280f880bf)) (q (w 0x209c0b3c667039e 0x5aa0d9c2b7070e 0x9763cb816b8de6 0x6c61ac835b0362) (w 0xd741af825d11c1 0x1d241bd84e30eae 0x40c4ed425d8462 0x3e436486230a52))) (q (q (w 0x14f428080090016 0x1e1c3c480fb0406 0x1a241c9830d0616 0x2a404083551442) (w 0x22bc26182fb001a 0x840fe83f68017 0x15c0d386fb01ae 0x249c1a386cb0056)) (q (w 0x6cc3c3873702ee 0x2c39684ef00be 0x22bc25884c50e3a 0x41412e82fb020e) (w 0x1d6c24280a9086e 0x1e0c1aa837b09c6 0x2e11887490762 0xe5429587ad0a1d))))) (q (q (q (q (w 0x10c1f583ed0776 0x80c29e8501084e 0xc2c3c3878900d2 0xe3415e85631256) (w 0x12140068a311442 0xe400440218eb6 0x1b2c0d386fb07ee 0x1c7400e8347124e)) (q (w 0x1e1c39b81850aba 0x1cb4277805f0366 0x1dcc12e82fb0042 0x1dfc242800b08f6) (w 0xec43c180a90102 0x1d241bd84e30eb6 0x1ac2005c3550462 0x1aa408884dd031e))) (q (q (w 0x193c25a869d10ea 0x238407188ef0c8e 0x5041d8835d059e 0x138c054842d08de) (w 0x8c43a4808106f6 0x11bc21680128043 0x4041864013850a 0x1cdc365802b00c6)) (q (w 0x1c7405d819b0026 0x130c2628281050a 0x22bc02884b1096a 0x5040108757020e) (w 0x2c228842d08de 0x1e0c0548081020a 0x138c3ad800d0762 0xd54118874906f6)))) (q (q (q (w 0x2e11887490362 0x4e1a283430319 0x861c0837f02fa 0x13743558a2d07f9) (w 0x12a40b08569036e 0x1ec451588a08073 0xdfc33286670f4e 0xe419540518566)) (q (w 0x195432f879b0652 0xb5c18189a100ba 0x176c237842d01c6 0x151448f40398b7a) (w 0x4c0a982f880bb 0x176c14e40138556 0x18e2de83d280bf 0x1e6c05dc0a30df9))) (q (q (w 0x28ac18140d78c46 0x199433387a70f62 0x19ac37980208203 0x8600586c50d7e) (w 0x167c2ef881b014d 0x152407e850f0b32 0x1d22053c47b0736 0x9a07ec5af0762)) (q (w 0x58a013c205022e 0x1ec406e83a1140e 0x4040e3850f037a 0x2c13580210cce) (w 0x1e1c443878881bb 0x2441d487730203 0x12140068437017a 0x6d401382348123)))))) (q (q (q (q (q (w 0x9e15b854f0066 0x23dc2a282070639 0x372081c7570f12 0x9842a585df0b32) (w 0xefc08185530f0e 0xfbc33880270ee6 0xd1450383430d0a 0x1eac3d886250c6e)) (q (w 0x199433386690f4e 0x84048872d04d6 0x246228800b0eae 0x52451081010609) (w 0x53a06ec00d044a 0x1d6a080c47b0066 0x1cdc2ed84c50136 0x1e2402e85df0bce))) (q (q (w 0x1dcc4d180b30f0e 0x199c33487b10202 0x37439682b704d6 0x244037853b0042) (w 0x1214273800d0016 0x37c192816a80bb 0x1e5c334800b03c6 0x1d243ab809191c2)) (q (w 0x20bc01080dc8137 0x26e02e809b090a 0x2c135816705a5 0x37639680b38152) (w 0x17602e87490136 0x1443ad89cd0e6d 0x1cda01cc00b0072 0x614159871d1362)))) (q (q (q (w 0x146005838106fe 0x1eac3cd89770a55 0x25c02886650cce 0x7b42af820311e2) (w 0x1dcc2a181050092 0x12444387868093 0x1e2417a8773077a 0xe43ab8149071a)) (q (w 0x1dfc23784e70042 0x4641e0403980ba 0x2c0718063004e 0x9e33887a708de) (w 0x842024c54f0201 0x1243b984991316 0x1a141f780270eae 0xd0c1a28a070e3a))) (q (q (w 0x1ec431286370176 0x199433386690f36 0x34005810504d6 0x1cb415b805d0efe) (w 0x25f400940278072 0x199c3118a5b06fe 0x1e243b981f304b2 0x2a42378149071a)) (q (w 0x9c3a482730eae 0x374005805d0efe 0x17aa009c0270e92 0x24ba009c01306f6) (w 0x5f4155816b0f2e 0x199c52d837f070a 0x75c28783a101f2 0x178c280853d0392))))) (q (q (q (q (w 0x16bc3a480a90016 0x4c01085ab0f0e 0xc9c18c81fe8017 0x4f41b980030352) (w 0x8044af80cd0fc6 0xaf404980070726 0xc140058789042e 0x1d5c39680a70ee6)) (q (w 0x1e0c04880b30042 0x16ac07e87490f0e 0x41400680130b5e 0x8c4271400386f6) (w 0xa4a001c00306f6 0x1b9a003c5dd0b32 0x16ac111400b801a 0x140429f89f28027))) (q (q (w 0x20f411f40218982 0xcec07f4027864e 0x16b405e89eb1442 0x22c2f5403988fe) (w 0x176c20b4049835e 0x125c087840480a3 0x18e23f844880bb 0x24620b80830715)) (q (w 0x26e24685c11441 0x29e3bd80030e1d 0x642059c0a302f1 0x2f61a38075049a) (w 0x336129813304f5 0x63206ec8111245 0x12dc1bf838102f6 0x3f62be83d481f3)))) (q (q (q (w 0x3fe15d82ab032d 0xce2036c36b00d9 0x35c059410191fa 0xb642d0827c8167) (w 0x6340c440d785ba 0x281c25b82570fca 0x41e05f821a8207 0x10d421989a70a1d)) (q (w 0x1142ad8242822f 0x26604c82d48233 0x90a0a0c5490a1d 0x1c20a4c1c3004a) (w 0x8bc11b815d051a 0x53e31d866b06fe 0x5a20a9c55d1029 0x8620b0c49f008a))) (q (q (w 0x2f40a841638976 0x1640674167868e 0x5a62a48248819f 0x2f4126814504f5) (w 0xda4199416b80ea 0x5f62ec83dc82f3 0x243a0a1c1430179 0x5c17541898916)) (q (w 0x207200ac3a5002a 0x1c5c3ce40178976 0x63e3db88be831b 0x1e37b86c3000d) (w 0xbaa0c8c35714a5 0x22a041c8cf0106 0x11407b8189100e 0x77c03d843e832f))))))))) (q (q (q (q (q (q (q (q (w 0x1ee1cd84770976 0xf220cdc525078d 0x14c43c441a78a4a 0x6c629a87888353) (w 0x1e220d9c5570f11 0x15443c441b58ab2 0x6f610b8788836f 0x1e220e3c3c30f11)) (q (w 0x21b43c441df842a 0x7ce430878883c7 0x1e2201bc0370f11 0x286c3c441fd843a) (w 0x3a6074878883ff 0x1e22102c9750f11 0x24c3c4421192a2 0x85652a87888127))) (q (q (w 0x1e22100c2010f11 0xa943c44087810e 0x8661638788842f 0x1e2210ec2750f11) (w 0xa6c3c44223860e 0x160028788845f 0x1e220c1c1830f11 0x278c3c4423786c6)) (q (w 0x462928010847f 0x1e22121c52512a9 0xea43c44249948a 0x9761c9878884b3) (w 0x1ea08cc1190f11 0x12ec2a4839b144a 0x16b4249844e80f7 0x93402a806884bf)))) (q (q (q (w 0x226c164827f065e 0x102402c812d028e 0x148a02ac3470802 0x372130c5ab036e) (w 0xb42fe405380a6 0x180433a8283037e 0x191c32683bf0f56 0x7e431c80e301be)) (q (w 0x20405480291172 0x81c2808315059e 0x1a743d581808053 0x3762e1816c805b) (w 0x170423f837513d5 0xe1c0e5814e81bf 0x3cc184414f8cd6 0xc020b6c3891006))) (q (q (w 0xcd20c0c20312e6 0xfc09241bf9022 0x7360e6888283f3 0x228a135c8dd0b51) (w 0x99400242738b86 0x27c4443400583fe 0x4b40b3425984b2 0x9d6099889b04ce)) (q (w 0x7fc132849f0305 0x127c3f9427b843a 0x6b41d6427d8b56 0xa0e18982fe8503) (w 0x60e0c1826503fd 0x882131c2630265 0xcfc0cc80751136 0xcfc09982768333))))) (q (q (q (q (w 0x824058837c8443 0x281c11942099262 0x27c0b78343068a 0x27ea0b7c7930f62) (w 0x74406b423388ea 0x1b403a42658a96 0x12fc2794075819e 0x4c40fd40cf8826)) (q (w 0x9de132878683f7 0x6de0da81b70e5a 0x1e0a142c4990f05 0x123c3c141ab8356) (w 0xa3624287828513 0x1e0a14dc49d0f05 0x13e43c1429d8922 0x6960d28782853f))) (q (q (w 0x1e0a152c4d10f05 0x13d43c142ab89a6 0xaf621387828577 0x1e0a163c49b0f05) (w 0x132c3c142d3890e 0x67e0cf878285ab 0x13920d7c1af0f05 0x139c21442d989ce)) (q (w 0xbd627384a085bb 0x12217cc4e709ad 0xc5c13c404980ca 0x9c62dc827080cb) (w 0x17a0ddc3130375 0x1504014405f8102 0x9e62dc83108053 0x1752180c4ab0891)))) (q (q (q (w 0x20420d9c8dd0366 0x2141e2430780ae 0x1102042c249037a 0x1cda124c42d08da) (w 0x1afc0e643118566 0x179c12c86f30e5a 0x152430f829b098a 0x30c17b41cd8566)) (q (w 0x30e2d781cd0e3a 0x70c10587390219 0x16bc0e680c30e3a 0x1dec065832c8187) (w 0x1e1c2d7829b0186 0x30e1bd89f50ee6 0x436142828d0789 0x49a0e6c31f04c9))) (q (q (w 0xfd42bb420b853e 0xa6c510428587e2 0x36c0ce428d801a 0x1a5448389fb0492) (w 0x1bb4379869d0cf6 0x68c2f3819d877a 0x1dcc04d82498efe 0xedc13d808104fa)) (q (w 0x52214fc00d1442 0x14ac4fd82eb0406 0x1eac30a859d0b32 0x1a4434b8717027e) (w 0xa7c38e82cb015e 0x9ec20c8543077a 0xafc3bf855f0102 0x9f43b984370136)))))) (q (q (q (q (q (w 0x674345413f801a 0xe3c179875b0e3a 0x27d413d833d00d6 0x26c15f877f0832) (w 0x3413e8773086e 0x16ac09f8749018e 0x1dea09fc28d0976 0x4de0f6813f026e)) (q (w 0x234c0f5800d00b9 0x17609b80cb0b6a 0x17409b80470185 0x32e0f287370187) (w 0x1c742ed84c502d1 0x1da419e834b0eb6 0x3c43bf846d0196 0x1dcc3bd87870ec2))) (q (q (w 0x31c02e8137008e 0xa6c12c40c78b5e 0x32e38e84c500f6 0x1dcc3bd878703b2) (w 0x16bc02e8137008e 0x30c3b440c7818e 0xde406540c3818e 0x16bc3b980c30e6e)) (q (w 0x1dec09b8787008e 0x124404404780ba 0x2342024c18901ee 0x1df43fe87611312) (w 0x1ac38e405d8696 0xc03587688187 0x30a063c0470e1e 0xc3b48447098a)))) (q (q (q (w 0x30a065c0470e1e 0xc3b480cb0146 0xbfa061c0470e1e 0x274023870f0006) (w 0x1a5437980c70e3a 0x2cc3bf40c38186 0xbfc01e8a270e3a 0xc3b485af00d6)) (q (w 0x1d5c059c0470e1e 0x30e061839b0ee6 0x1c2c05989990ee5 0x174330871d0eb6) (w 0x30c3c385b303da 0x1c3c00187690eae 0x11e417f40b3808e 0x11c38780030166))) (q (q (w 0x30e2da87628167 0xbfa01cc00d0071 0x11c3878185030e 0xa94144844c818f) (w 0x34402e87690326 0x11c38780c70e3a 0x31e059877b0b6a 0x32e1ab82d711c9)) (q (w 0x25c10d809d0511 0x19a43d886250222 0x1dcc23a80c70cce 0x1dfc071800d021e) (w 0x1d5c059877b0072 0xe1a078c0470e1e 0x13c38e80f10622 0x1dfc065875b04aa))))) (q (q (q (q (w 0x2cc3bd87570072 0x11c38788ab018e 0x43c4b787728073 0x17438e800d05fe) (w 0x1dec2da80390ed2 0xe6023870f0166 0x289c3bd80bb0efd 0x1c3c00685af021e)) (q (w 0x25bc34a8773008e 0x11c387809d0de6 0xdbc48a8a4680bb 0x17417f409d8b92) (w 0x1763b4806b0e3a 0x176c39b804f0eb5 0x1bcc1c185df0566 0x50436286bf0cd6))) (q (q (w 0x27d415d8449072a 0x1dcc23f835508be 0x9cc34485010336 0xdec0068093021e) (w 0x24068871d030a 0x16d417b80d3017e 0x11c38780030ef6 0x702027c03900ba)) (q (w 0x240278787001a 0xdec17b80d3017e 0xc3bd80c30b6a 0xe4023870f00ba) (w 0x1c740108092809f 0x7b43c380c305de 0x43c08382890ee6 0x1dec0278761001a)))) (q (q (q (w 0xe4023870f0006 0x27fc074402180ba 0x4e404a825d037a 0x9544c586f30d7e) (w 0x41c23f83c50042 0x1e1c006810f0ee6 0x70c0f6876105de 0x1dec061837b009e)) (q (w 0x11c387805d0006 0x20446d40218072 0x11e0ea80d68073 0xa52027c3231481) (w 0x2a40e88007031e 0x1e19184790976 0xa542ce8299117d 0x17623c84bb0152))) (q (q (w 0x772027c04f0e91 0x1ae00e827f00b2 0x25626a84cd07ed 0x740a6801f03b9) (w 0x4bc02a80088167 0x7ec1fb4055803a 0x98c0b580b28177 0x1541fb40b3867e)) (q (w 0x9b405940558262 0x2ce02a833f066e 0x1dcc43f80130f0d 0xb5425584630912) (w 0x7a43c340bf8962 0x119c3b9804d10fe 0xaac20082d90112 0x1943bf80bf07ee))))))) (q (q (q (q (q (q (w 0x191c32787a70f6e 0x23c38788d71172 0x7c3a48009016a 0x1d5c0a680971312) (w 0x20441b6836900ae 0x98c0598355001a 0x12c400e833f0386 0x15405e80950ef6)) (q (w 0xc8c52082aa809b 0x204403582c30e5a 0x1c3c05d833f0172 0x5344c48749069e) (w 0x2044035833704ce 0x7419f804d0172 0x15405e80950ef6 0x1cb40c08a00809b))) (q (q (w 0x70c1108269009e 0xa14120805d0caa 0x204167847911ae 0x52c1a787490e1e) (w 0x7419f80971312 0x2f404a877b0962 0x1b8c3ab82d500aa 0x13e026840907ee)) (q (w 0x13c0f783070299 0x13420483f70956 0x13619f8055017a 0x1cb403a80070ef5) (w 0x7d40f387490f0e 0x4bc0cc800903e2 0x2f40d581450e1e 0x7419f802b0346)))) (q (q (q (w 0x2240344007809a 0x6413f824d0806 0x4b4004801f0592 0x7402d8151025e) (w 0x59c02b81be8033 0x50c00c83f70262 0xcfc0268275000e 0x33400f8052800f)) (q (w 0x94c02c8221067e 0xfcc1fa81290012 0x2f200cc01d000e 0x1b410f404d828e) (w 0x15bc3b980290432 0x70c2b581790eae 0xcfc06685730f0e 0x79c39681f10e92))) (q (q (w 0x2412980590442 0x1c1f983f50252 0x97c16e4029803a 0xa9412881350112) (w 0x7c09980290ef6 0x88419f801b0046 0x4a4004825300b2 0x7400383f307ea)) (q (w 0x82a011c019009a 0x8c387848105f2 0x7c00d8019009a 0x227c00480590442) (w 0xfd4129812902f2 0xcfc00e800707e6 0x240fb88d0800f 0x664e9893f1312))))) (q (q (q (q (w 0x70c0458a0f05d5 0x6e122824703be 0x584011c097122d 0x6c16188030e6e) (w 0x179c02286f90ca2 0x1d242d0807b0ee6 0x1dec17f84bb0042 0x1da428081b5043a)) (q (w 0x127c03d87728043 0x8743bd82ff0042 0xb1c49440218a02 0x13606d80388053) (w 0x13e0d7819f00d1 0x1d62029c1b5045d 0x7f202ac7450d72 0x91a029c053007e))) (q (q (w 0x46c40180598ba6 0x16202dc83b01e6 0x16c1b78389007e 0xdbc2e1891880b3) (w 0x8f402ec03f00b7 0x2174090406582da 0x272035c08b0502 0x1dea036c0f703f2)) (q (w 0xecc3b982cb021e 0x1bb437987ab0d2a 0x1c743c384c10bce 0xd3c2e18a210e92) (w 0x14c1bd82ff016e 0x1ac045806d0efe 0x194101820f0426 0xb1c092405980b2)))) (q (q (q (w 0x12340924065808a 0xbc09f878680d7 0x1dec04b80530efe 0x4742e1830f0406) (w 0xc22017c8070116 0x16411c803f06de 0x1b424b802e80db 0x201c045806d024a)) (q (w 0x24dc1a780d8805f 0x1be2e1883700de 0x70c029805100a9 0x170c5108059012e) (w 0x76c00440558eb6 0x16400f80ef00aa 0x1bc11d8331005e 0xbc079880301de))) (q (q (w 0x7e02c8127003e 0x17400f81ad00b5 0x140429f84b8803f 0x1dec1de89070d4a) (w 0x1640e1877f0f0e 0xbcc24b846901b6 0x2964017801f00a6 0x7e01780ef00b2)) (q (w 0x201c036808b00d5 0x74a00fc01f01ee 0x43c13e849f034e 0x14c02281970ac6) (w 0x1dca017c5c300b2 0x1d2200fc02f003e 0x26dc287402f86a6 0x14e29e85010bb6)))))) (q (q (q (q (q (w 0x49202ac87b0efd 0x118202cc03f035e 0x1a403281750336 0x84c0de80591012) (w 0x172407b82d305fa 0x20b202ac0550efe 0x113202cc2cb015e 0x230a02dc2af01aa)) (q (w 0xb4480852b01ca 0xd942de869d0f56 0x12ec080839d072e 0x28ea02ec3bd08ee) (w 0x116c138868501c2 0x1a623a83bd07a2 0x1ae2eb857d0315 0x1b62d684930365))) (q (q (w 0x84411f856b006d 0x55442c40378352 0x1d616d808c80df 0x181c03080e70635) (w 0xf5c039822b006a 0xd620c8587050e 0xeac192835f0155 0x186328866b06ee)) (q (w 0x205a039c35f0605 0x12c09140898982 0xbc3c3404b8242 0xe6c1d0800e805f) (w 0xc0416c400f8a02 0x37c3e7847f02e6 0x26d42be81170efe 0x43c0cd87730832)))) (q (q (q (w 0x3c006877b0b5a 0x1b7c35f850f072a 0x1bcc0e481d70f56 0xb443ca80510dda) (w 0x176c3a4870b0102 0x1b9a007c53d0a02 0x6f4043405191ba 0x1041b74085810a)) (q (w 0x3dc2d3830d0092 0x12614583288083 0x1dfc3c381e30ee5 0x22e0f08736810f) (w 0x38c23789a91339 0x23e13e8772811b 0x1c3c2a5854f0f0e 0x29a04ac20711ba))) (q (q (w 0x153c3b4877300da 0x27604a8105040e 0x1b2055c1570361 0x153c3b9406d840e) (w 0xba4385406d80da 0x1b404e8095044e 0x11442a780868167 0x89412582370a16)) (q (w 0x81c036820305f6 0x1dfc25d808c810f 0x8a411380870912 0x14ec38585d5012a) (w 0x237405987490b5e 0x1b43bd809d040e 0xd2c00c8786810f 0x1dec051871d0a96))))) (q (q (q (q (w 0x1d24043806d0b5e 0x6604a809d0166 0x1b62c782870b0d 0x1e740e780750001) (w 0xb92000c2cf05ca 0x61678001038a 0x4203ac3570ed1 0xd1c39b401186d2)) (q (w 0x2361a68736810f 0x1cda04ac2c30e6d 0x20ac39b405780ae 0x28e44d8736813b) (w 0x1cda059c78d0e6d 0x7439b402b8056 0x9e0138736803b 0x1cda05ac2c50e6d))) (q (q (w 0x96c0174007800e 0x2860508296805f 0x1452039c0e700e5 0x2de1d084c311da) (w 0x1d6a05cc4dd08a9 0xbb43da81cb000e 0x7f40d683508177 0x1b0414940bd893e)) (q (w 0xae450c40bf8bbe 0x30e45389f900da 0x27a422c81650ce5 0xa3c02440c79432) (w 0x107c06382a90316 0x197425d85db0186 0x1bd433e86ed0d3a 0x1dfc00b86f70d6e)))) (q (q (q (w 0x168421f850d0742 0x140c280859f0b26 0x5c37986950976 0x30e22980ea8093) (w 0xd1450382090d0d 0xc2063c09f0686 0x17dc08a80770186 0x1de2a7884c8063)) (q (w 0x30e26280af0105 0x1bcc35f80ad04d5 0x16b417f84c10bce 0x7440e680c30ef6) (w 0x1d2400987870a96 0xac403b40138462 0x127c01781b280ef 0x19f403b877304fa))) (q (q (w 0x8c437986f50d7e 0x441354077801a 0x1dc3ca875b0682 0x1da4006822505fe) (w 0x1afc01780bc80ef 0x20c3b986f3012e 0x72c25d81710bce 0x1e1c2a582310e92)) (q (w 0x16b42d5877b05fe 0x122017c76900ee 0x20c3b9843b0082 0x74403d8371017e) (w 0x1dec3c384bb0a96 0x8c43a485ad0b56 0x81402440418bb6 0x2fc04187730876)))))))) (q (q (q (q (q (q (w 0x74403d8371082e 0x176c11887490a96 0x13cc0af81948093 0x11dc15482b913f2) (w 0x1dcc2a2884d0832 0x1243c3827d0306 0xbfc082800d0ef6 0x1adc37a867d0bb6)) (q (w 0xdba024c7950dee 0x28c09d824f00ae 0x125c09080ef01e6 0x15e04681a3018a) (w 0x12ec3ad80410091 0xbfc00380570ef6 0xbe38e8769005e 0x194433d801507b1))) (q (q (w 0x1ba00ac6f90de6 0x5fc06740418646 0xcc1548031002a 0x19bc23e884d0832) (w 0x7140a985fb0ee6 0x216402080a50386 0x19f435b80990176 0x1bdc32886050cf6)) (q (w 0x1e5437c86f30dea 0x1dec028854505a2 0xc8c13287871482 0x4c38e82310e92) (w 0x1d6c1a08010802b 0x29043bd8051002a 0x34009871d044a 0xc8c13287870eae)))) (q (q (q (w 0xbfc11887490e1e 0x1da40098757005e 0xa942d8844c8023 0x170c0474015853a) (w 0x574166402f8a9e 0x17643f28113076a 0x107420a857f0b3a 0x1be42c785890bbe)) (q (w 0x27d4035814f0dba 0x9f401781ff0ee6 0x9943c3800d076e 0xab4082831f06f6) (w 0x4c3ab82310e92 0x73400840318022 0x49a019c2310e92 0x1ec40634041876e))) (q (q (w 0x241c353869f0ca2 0x541de877b08da 0x24cc06d80f70efe 0x8c43a480810182) (w 0x201411a4049834a 0x8342368203120e 0x241de877b0116 0x3bc012877f002a)) (q (w 0x12c093807d01b6 0x1dcc11887490102 0x1c200ac225034a 0x19a40ac8235054e) (w 0x1e5c101865d0c02 0x22c10686470c9a 0x25c1a787b51052 0x1d6c16885db002a))))) (q (q (q (q (w 0x12401782b7020a 0x3413e877313ea 0xc7c1bd83b703fe 0x5638e82310e92) (w 0x7400480ef0485 0x8944fa8049002a 0x7fc38e8749063e 0x1dcc1bd8231076e)) (q (w 0xcc3c3800d04fa 0x4400987570062 0xc005877a8027 0x8c43a4831f04ee) (w 0x4600880130e1e 0x168c2cd884f05cd 0xe5415d80628027 0x1afc3bf850f0f9e))) (q (q (w 0x177c37686f304f2 0x342d685d50a76 0x1dfa00ac5010512 0xe64258806900c6) (w 0x1bcc28785e7072a 0x19343cb869d0f3e 0x16742eb82e70c8e 0x1d240408013002a)) (q (w 0x16b42ea853b0462 0x562808289001a 0x1e1c10b850105e1 0x16b42ea853b1442) (w 0x34008872d0eae 0x1c2c3b480a70512 0x74004402f820a 0x3ec15d82af00b6)))) (q (q (q (w 0x1d6c3bf80df0f9e 0x4c00a805f08ea 0x1e1c0238501005e 0x28843b9819b0a76) (w 0xa2408782170baa 0x1da427180a70b5a 0x8c43a481050e16 0x443968757001a)) (q (w 0xec0648040802b 0x13c0768009005f 0x1d6c3bd8a31013a 0x11c280805f101e) (w 0x3429d81b5060a 0x1e1c0098055003e 0x443968757051a 0x2d2018c2310e92))) (q (q (w 0x2984022804f149e 0x70c3ad87731462 0x11c06b805f101e 0x15414d853d0a02) (w 0x1d2414687870026 0xc449b877b0462 0x34008872d0eae 0x3041f983b88027)) (q (w 0xaf40d08581056a 0x88c1e28a310086 0x8541008093027a 0xc449b8013037a) (w 0xa3414d801f001a 0x44396805508a2 0xaf41a440138eae 0xa409e85810182)))))) (q (q (q (q (q (w 0xf140d2820106e6 0x24c0da830b0446 0x7c10e81bd042a 0xc602a84510536) (w 0x11446483610051 0xa614d8563021e 0x242017c01f005d 0xbc00440338a7a)) (q (w 0x1dcc407877b01da 0x28c404e804f0052 0x14f402a8451034e 0x1e1c00680310a02) (w 0x443968757051a 0x269c1de80fc8013 0x232421984350ee6 0x1bb41ca87ab0dbe))) (q (q (w 0x1d6c3ca85db00a6 0x7540e482df0012 0x1d2404080130066 0x15422881a70462) (w 0x3401885010a7a 0x1cb43ab828d0f0e 0x3f44e240098022 0x1bb41cc87ab0dbe)) (q (w 0x14f43ca85db00a6 0x2172009c3bd0a02 0x13c0938121007e 0x9c00983048053) (w 0x70c0eb81c905c2 0x8c43a4872d0102 0x1d6c2ed841703aa 0xa40338a310426)))) (q (q (q (w 0x1e1c0188009012e 0x1c3c14d8055051a 0x1cb43ab800d002a 0x2611887490022) (w 0x2312009c00d021d 0x443ab872d01ba 0xf408782e8802b 0x7c38782310e92)) (q (w 0x2400887570e5a 0x2843594027801a 0x6dc05540298112 0x29043bd800d037a) (w 0x7c38782310e92 0x2400887570e5a 0x91c0128232805f 0x163c4f582a30efe))) (q (q (w 0x150c00787870abe 0x19ec33e81c3005e 0x1d6c37986f510b2 0xa438e80dd002a) (w 0x8c43a48a410ef6 0x9c3b9841908fa 0x1d5c396801f0e1e 0x1d6a014c0090022)) (q (w 0x25bc007871d01ba 0x1c3c118855f0f0e 0x443ab872d003e 0x3e01387730012) (w 0xbe00a80890e39 0x19e433d87b10d6a 0x9c3b9841908fa 0x1d5c396801f0e1e))))) (w 0x18c0090022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51513832111003258032267622117494013976),(1,5704785945),(2,69218825493244765409583206),(3,106115422724140),(4,786486),(5,1876181),(6,247),(7,128106057490486),(8,442409),(9,14295834793),(10,208920162574390),(11,208913719533627),(12,57728051781671),(13,419266428039952321990088446785518045667378),(14,102815277228076),(15,106115154387097),(16,761192456443945024),(17,11363865441278456381485),(19,13490462774),(20,169337743147062),(21,8117409653533988519980),(22,8376927351593282970459234346778646),(23,940940822449895206290331189273),(24,22080397366),(26,2256089380899391040751882405561854407754994666175572672516),(27,74357498226983074010562662),(28,11437233557519181594646),(35,468429890342264877),(38,11437661400033671946278),(39,95668317397088),(44,29319661241958691688972317),(46,20272836561363714589537458349268197414),(48,130869946508351263287451677),(50,7416352313939464470624),(54,202317119488047),(56,29015916919841163728584713),(57,767558490878640635589368889375),(58,105557344608311),(60,29017208250474767954706456),(61,55531847458889),(63,25692072022793869227982877),(64,974901),(66,73752924506098680762400870),(67,103916399468588),(74,106114751733804),(77,125908511170713),(79,1387155418232823827),(83,14228324417),(85,1108013065977512038),(89,8043699254927570722860),(91,14021128833017645211684),(92,58160661691857385122657342692778360862),(107,468429890342264868),(110,869297544702009501),(124,114859759121906255679389725),(127,29016617968175208131166232),(129,114859759072361710902034461),(134,14564253792),(135,135254226051241),(140,7416352317238737576038),(149,1044928031409627173),(177,30528955996456444523593773),(183,126033652934082387882975273),(190,50033685340180),(198,27808540860930202242818068),(200,11806208973589176557609),(210,88521223381088),(218,15637749862),(220,3579060210200169848857),(221,11363577191111229612061),(222,100616656707686),(227,118210990497894),(233,574473094970082794893888233608),(249,1031441426146426982),(270,117109331009638),(280,181),(281,99135717629535929439035400),(288,1878051628054650900),(292,291313776894438788912528173521055192318025),(299,25501999133),(304,125907236061286),(306,55529095733289),(311,213),(317,125905424031846),(318,135255299793049),(321,52780383789109),(326,125905424031840),(336,14648101934000496779293),(341,121509793472608),(352,1783461189653897245),(362,121510732996704),(364,122610177523809),(369,29319698135462782496579621),(378,8006850814871858249825),(383,786496),(386,15636955176),(402,1441187618645008431),(413,15637995689),(417,25502113877),(418,25502064717),(423,89070979195029),(471,11437260579666835972118),(753,195719982784548),(808,3547445),(829,3449161),(830,3481969),(834,216061149134924),(846,3383639),(856,192967377928208),(859,3514721),(863,3449189),(872,12986944725439595806752),(901,1581152),(969,3416373),(971,3449141),(972,3911115109376611991556),(974,1387139475247112212),(975,3481957),(979,3383607),(984,3416445),(988,3121461),(999,122060220833990),(1106,57180779315248),(1153,1387141124380196884),(1160,9076793500193768792262),(1179,135255501217945),(1201,257522057164262565765324521540),(1207,53331213131801),(1229,1585320400852819985),(1251,73752887702700670785781960),(1269,15571017941),(1274,1572961),(1278,195724143550565),(1283,3113067),(1289,468424944150487081),(1296,135255299915945),(1312,436895896857649177),(1327,8560194570494699405465),(1328,905320293467455641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1809945 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1bb4481812b0059 0x1c7406e80150eb6 0x94085810912de 0x27ac3bf83bd0466) (w 0x1d240408543001e 0x1dcc20c847d0462 0x1cb400f870f004e 0xc400480110eae)) (q (w 0x6d4055400f8052 0x44396800f037a 0x1ac2007c00d0eae 0x150c22884df00da) (w 0x13ac04282f502fe 0x16ac51086d11336 0x5f43c386b30da6 0x12ec054807b0482))) (q (q (w 0x3411887490ef6 0x9c3b9841908fa 0x1d5c396801f0e1e 0xba00ac0090022) (w 0x193c3cb86b70de6 0x11f420c8015001e 0x7c38780270ee6 0x24008872d0eae)) (q (w 0x1c2a004c00913ea 0x1da411887491482 0x27d2008c003001f 0x20404d827b0492) (w 0x11dc25d82310e92 0x5603d87870832 0x1be43d386510001 0x176c00b805d0dda)))) (q (q (q (w 0x1c002875b040e 0xf2c21b82fb0102 0x1cb4509807b0f0e 0x634057871d002a) (w 0x44387800908ee 0x12ec20c82310e92 0x3413e400193ea 0x298404a89f4800b)) (q (w 0x99406b872d0386 0x1dcc0028787008e 0x1c3c11887490002 0x1ee408140018022) (w 0x1e42c740078376 0x199c19286d301fe 0xb5405940178012 0x21c1a7802b0556))) (q (q (w 0xd5403a875b003a 0x241c383810566 0xeba00fc1a506f6 0x7c00b835f02b6) (w 0x1c3c00486670caa 0x5e38e82310e92 0x1e640e4828d0f0d 0xd0c503872d0162)) (q (w 0x1e74172809f068a 0xb3c3c987b102de 0x7e11887490012 0x1c0bd835f00fd) (w 0x7c3338017064a 0x4008870f0012 0x417f82310e92 0x40c1af80f88003))))) (q (q (q (q (w 0x1bcc003c32504ae 0xb041c340178cd2 0x288439682b70542 0x1c37c80610f0e) (w 0x5c3cb800d064a 0x1e00482310e92 0x6000826f0ef5 0x43424f81b90e1d)) (q (w 0x5e00482310e92 0x6e4002c0050e1d 0x9611887490012 0x741ed834f023d) (w 0x8b40e181cb04c2 0x1c43ad871d01b6 0x1c039803902ee 0x18d41c383250322))) (q (q (w 0xc0b786670caa 0x9417f80a7056e 0xb3c040877b002e 0x1dfc00c82310e92) (w 0x3429d8037038e 0x152c3c3800905f6 0x1cb42a787730a8a 0x38c00240038002)) (q (w 0xb9432387a70072 0x1dfc00181f30386 0x1e1c3b98037038e 0x152c00c854f0a8a) (w 0x2416782fb0e5a 0x1d24000853b001a 0x1600980038462 0x1dcc2a4800b0f0d)))) (q (q (q (w 0x1c3a002c001000a 0x1dec001801104f6 0x1cc05c4007800a 0x145417f86ab0872) (w 0x166c25d86850efe 0xd0c1dd81c70b32 0x74c50385df0bce 0x14ec040849f008a)) (q (w 0x191c34e87a70006 0x1dec326879f016e 0xb943cb86f3000a 0x1d2400482cf0386) (w 0x1e1c2a487730462 0x3a005c001000e 0x2c007c70f014e 0x2882005c0050ef6))) (q (q (w 0x1dcc008870f093e 0x3429e85430f0e 0x143bd80030002 0xbfc0b180948023) (w 0x1d2400482cf0ed2 0x2984002877b0462 0x1e1c2a487730016 0xc0008011000e)) (q (w 0x195402680648027 0xdec4fa801f009e 0x46414882030026 0x8c43a4800914c2) (w 0x2c002877b0006 0x1c3c385490ee6 0x1dec00780010022 0x241418001800a)))))) (q (q (q (w 0x6a001c2310e92 0x160228a5f13fa 0xe4404a8023024d 0x1bcc32886bf000a) (w 0x179c24f80450df2 0xb3c03d8773060a 0xc5439683130ed2 0x2400083170e1e)) (q (w 0xc25d82310e92 0x1c741718058800b 0x11a43bf842d002a 0x9f4510809b0ee6) (w 0xb3c00180050f0e 0x1c3c18a872d001a 0x1d240048001062e 0x31438e40038462))) (q (q (w 0x1625884c10896 0x1afc33e80350bc5 0x1bcc37a869d0cf6 0x142f388a50dda) (w 0xef44b18395073e 0x271a002c41908e2 0x3d416c83f11222 0x143bf84650f9e)) (q (w 0xcec17f87870042 0x125c3b9853b0abe 0x16b40878937043a 0x1cb438780030ef6) (w 0x41898315062e 0x1d240408009001a 0x462 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h30 h54 h56 h58 h62 h63 h89 h92 h105 h113 h124 h125 h127 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have good : Claims4 f s1809945 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z916,(R u101 Z1933 101),Z3335⟩,⟨(R u71 Z367 71),Z1129,Z2253,Z3660⟩,⟨(R Z541 u67 67),Z1363,(R u57 Z2490 57),Z3942⟩,⟨Z768,(R (R Z1629 u30 30) u64 64),(R (R (R Z2856 u103 103) u120 120) u127 127),Z4147⟩⟩,⟨⟨(R u65 Z70 65),(R Z966 u67 67),(R Z2033 u39 39),Z3432⟩,⟨Z452,(R u71 Z1175 71),Z2271,Z3719⟩,⟨(R Z595 u92 92),Z1406,(R Z2589 u113 113),Z3982⟩,⟨Z795,Z1729,(R u57 Z2927 57),Z795⟩⟩,⟨⟨Z185,Z1019,(R Z2140 u58 58),Z3530⟩,⟨Z477,Z1213,(R u62 Z2345 62),Z3780⟩,⟨(R Z678 u30 30),Z1529,Z2651,Z4026⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u124 (R u121 Z3028 121) 124),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1102 u30 30) u54 54),(R Z2218 u105 105),Z3610⟩,⟨Z500,Z1296,Z2412,Z3835⟩,⟨(R u7 Z720 7),Z1564,Z2689,Z4071⟩,⟨Z897,Z1854,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z897⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z932,(R u101 Z1939 101),Z3353⟩,⟨Z386,(R u7 Z1143 7),(R u124 Z2257 124),Z3666⟩,⟨Z554,(R (R Z1388 u89 89) u92 92),(R u57 Z2503 57),Z3952⟩,⟨Z772,(R u128 Z1641 128),(R (R u56 (R Z2881 u54 54) 56) u64 64),(R (R Z4161 u63 63) u127 127)⟩⟩,⟨⟨Z156,Z980,(R (R Z2058 u103 103) u120 120),Z3437⟩,⟨Z456,(R u56 Z1189 56),(R u37 Z2291 37),Z3750⟩,⟨Z599,(R Z1469 u30 30),Z2616,Z3992⟩,⟨Z799,Z1750,(R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u125 125),Z799⟩⟩,⟨⟨(R Z189 u67 67),Z1023,(R Z2164 u105 105),Z3564⟩,⟨Z481,Z1225,Z2356,Z3786⟩,⟨Z684,Z1537,(R u56 Z2659 56),(R (R Z4033 u63 63) u127 127)⟩,⟨Z873,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3041 121),Z873⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1106,Z2223,Z3616⟩,⟨(R Z515 u3 3),(R Z1312 u58 58),Z2439,Z3866⟩,⟨(R u71 Z736 71),Z1580,(R u37 Z2719 37),(R (R Z4078 u63 63) u127 127)⟩,⟨Z903,Z1868,(R u128 (R u124 Z3309 124) 128),Z903⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z947,Z2011,Z3382⟩,⟨(R u65 Z418 65),(R u71 Z1161 71),Z2262,Z3707⟩,⟨Z569,(R Z1392 u92 92),(R (R Z2563 u54 54) u58 58),Z3961⟩,⟨Z776,(R u128 Z1652 128),(R u57 Z2919 57),Z776⟩⟩,⟨⟨Z160,Z993,(R u57 Z2074 57),Z3477⟩,⟨Z460,(R u56 Z1195 56),Z2329,Z3757⟩,⟨Z635,(R Z1494 u89 89),(R Z2641 u113 113),Z4010⟩,⟨Z808,Z1755,(R u121 Z2980 121),Z808⟩⟩,⟨⟨(R Z269 u5 5),Z1056,Z2170,Z3570⟩,⟨Z485,(R u57 Z1242 57),Z2368,Z3826⟩,⟨Z702,(R Z1549 u126 126),(R u124 Z2675 124),Z4042⟩,⟨Z879,Z1839,(R u128 (R u124 Z3089 124) 128),Z879⟩⟩,⟨⟨(R u7 Z339 7),Z1115,Z2228,Z3644⟩,⟨Z523,(R (R Z1335 u89 89) u92 92),(R Z2460 u64 64),Z3875⟩,⟨(R u71 Z748 71),Z1585,(R (R Z2748 u113 113) u125 125),Z4108⟩,⟨Z907,(R u101 Z1891 101),Z3319,Z907⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z956,(R u56 Z2028 56),Z3390⟩,⟨Z443,(R u71 Z1169 71),(R u124 Z2266 124),Z3713⟩,⟨Z574,Z1399,Z2579,Z3973⟩,⟨Z787,Z1724,(R u57 Z2923 57),Z787⟩⟩,⟨⟨Z180,Z999,Z2128,Z3512⟩,⟨Z470,(R u56 Z1201 56),Z2340,Z3763⟩,⟨(R Z647 u69 69),(R (R Z1498 u89 89) u125 125),(R Z2646 u113 113),Z4017⟩,⟨Z833,(R Z1763 u97 97),(R u57 Z3013 57),Z833⟩⟩,⟨⟨Z290,Z1067,Z2193,Z3578⟩,⟨Z491,(R u57 Z1250 57),Z2383,Z3830⟩,⟨(R u7 Z707 7),Z1555,(R u124 Z2682 124),Z4059⟩,⟨Z891,Z1844,(R u62 (R u57 Z3111 57) 62),Z891⟩⟩,⟨⟨(R u7 Z343 7),Z1124,Z2236,Z3653⟩,⟨Z531,(R Z1339 u89 89),(R u128 Z2473 128),Z3879⟩,⟨Z759,(R Z1604 u127 127),(R (R Z2805 u120 120) u126 126),Z4134⟩,⟨Z912,Z1905,Z3324,Z912⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z917,(R u101 Z1934 101),Z3337⟩,⟨(R u71 Z368 71),(R u7 Z1135 7),Z2254,Z3661⟩,⟨(R Z545 u67 67),Z1364,(R u57 Z2493 57),Z3943⟩,⟨Z769,(R (R Z1630 u30 30) u64 64),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4152 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R Z969 u67 67),Z2050,Z3433⟩,⟨Z453,Z1182,Z2276,Z3721⟩,⟨(R Z596 u92 92),Z1408,(R Z2591 u113 113),Z3984⟩,⟨Z796,Z1732,(R u57 Z2928 57),Z796⟩⟩,⟨⟨Z186,(R Z1020 u92 92),(R Z2141 u58 58),Z3531⟩,⟨Z478,Z1219,(R u62 Z2346 62),Z3782⟩,⟨Z679,Z1531,(R u56 Z2653 56),Z4027⟩,⟨Z864,Z1799,(R u124 (R u121 Z3029 121) 124),Z864⟩⟩,⟨⟨(R u71 Z320 71),Z1103,(R Z2219 u105 105),Z3613⟩,⟨Z503,Z1302,Z2415,Z3841⟩,⟨(R u7 Z722 7),Z1565,(R u124 Z2693 124),Z4072⟩,⟨Z899,Z1857,(R (R u62 (R (R Z3182 u30 30) u54 54) 62) u64 64),Z899⟩⟩⟩,⟨⟨⟨Z35,Z935,(R u101 Z1940 101),Z3372⟩,⟨Z387,(R u7 Z1145 7),Z2258,Z3670⟩,⟨Z560,(R (R Z1389 u89 89) u92 92),Z2541,Z3953⟩,⟨Z773,(R u128 Z1642 128),(R u56 (R Z2882 u54 54) 56),Z773⟩⟩,⟨⟨Z157,Z982,(R (R Z2061 u103 103) u120 120),Z3439⟩,⟨Z457,(R u56 Z1191 56),(R u101 Z2304 101),Z3752⟩,⟨Z626,(R Z1470 u30 30),Z2618,Z3993⟩,⟨Z800,Z1751,(R u124 (R u121 Z2974 121) 124),Z800⟩⟩,⟨⟨(R Z190 u67 67),Z1028,(R Z2165 u105 105),Z3566⟩,⟨Z482,(R Z1232 u120 120),Z2359,Z3789⟩,⟨Z696,Z1538,(R u56 Z2660 56),Z4035⟩,⟨Z875,Z1818,(R u128 (R u124 Z3083 124) 128),Z875⟩⟩,⟨⟨Z334,Z1107,Z2224,Z3619⟩,⟨(R Z519 u3 3),(R (R Z1313 u30 30) u58 58),(R Z2456 u64 64),Z3868⟩,⟨(R u71 Z739 71),Z1581,(R u101 Z2729 101),Z4105⟩,⟨Z904,Z1869,(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),Z904⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z948,Z2022,Z3384⟩,⟨(R u65 Z424 65),(R u71 Z1163 71),(R u124 Z2263 124),Z3708⟩,⟨Z570,Z1395,(R Z2565 u58 58),Z3962⟩,⟨Z777,(R Z1653 u92 92),(R u57 Z2920 57),Z777⟩⟩,⟨⟨Z161,Z994,(R u57 Z2076 57),Z3508⟩,⟨Z462,(R u56 Z1197 56),Z2330,Z3759⟩,⟨Z637,(R (R Z1495 u89 89) u125 125),(R Z2642 u113 113),Z4011⟩,⟨Z811,Z1758,(R u121 Z2981 121),Z811⟩⟩,⟨⟨Z284,Z1058,Z2188,Z3572⟩,⟨Z486,(R u57 Z1244 57),Z2370,Z3827⟩,⟨Z703,(R Z1552 u126 126),Z2676,Z4043⟩,⟨Z880,Z1841,(R u128 (R u124 Z3095 124) 128),Z880⟩⟩,⟨⟨(R u7 Z340 7),Z1117,Z2230,Z3645⟩,⟨Z525,(R (R Z1336 u89 89) u92 92),(R Z2461 u64 64),Z3876⟩,⟨(R u71 Z749 71),Z1590,Z2786,(R (R Z4113 u63 63) u127 127)⟩,⟨Z908,(R u101 Z1892 101),Z3321,Z908⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z958,Z2029,Z3412⟩,⟨Z444,(R u71 Z1171 71),Z2267,Z3715⟩,⟨Z581,Z1400,Z2583,Z3974⟩,⟨Z788,Z1726,(R u57 Z2924 57),Z788⟩⟩,⟨⟨Z181,Z1000,Z2132,Z3515⟩,⟨Z472,(R u56 Z1202 56),(R u62 Z2341 62),Z3775⟩,⟨(R Z651 u69 69),(R (R Z1499 u89 89) u125 125),Z2647,Z4019⟩,⟨(R u65 Z840 65),Z1765,(R u57 Z3014 57),(R u65 Z840 65)⟩⟩,⟨⟨Z293,Z1076,Z2194,Z3579⟩,⟨Z493,(R u57 Z1251 57),Z2389,Z3831⟩,⟨(R u7 Z710 7),Z1556,Z2683,(R (R Z4064 u63 63) u127 127)⟩,⟨Z892,Z1848,(R u62 (R u57 Z3112 57) 62),Z892⟩⟩,⟨⟨(R u7 Z344 7),Z1126,Z2238,Z3654⟩,⟨Z535,Z1341,(R u128 Z2475 128),Z3881⟩,⟨Z761,Z1606,Z2806,(R (R Z4139 u63 63) u127 127)⟩,⟨Z913,(R u37 Z1909 37),Z3327,Z913⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z922,(R u101 Z1936 101),Z3339⟩,⟨(R u71 Z369 71),(R u7 Z1137 7),(R u124 Z2255 124),Z3663⟩,⟨Z546,Z1365,(R u57 Z2497 57),Z3945⟩,⟨Z770,(R Z1631 u64 64),(R u56 Z2869 56),Z4153⟩⟩,⟨⟨Z141,Z970,Z2052,Z3434⟩,⟨Z454,Z1183,(R u37 Z2278 37),Z3722⟩,⟨(R Z597 u92 92),Z1411,Z2594,Z3987⟩,⟨Z797,(R Z1737 u33 33),(R (R u57 Z2929 57) u58 58),Z797⟩⟩,⟨⟨Z187,(R Z1021 u92 92),(R Z2142 u58 58),Z3534⟩,⟨Z479,Z1220,(R u62 Z2348 62),Z3783⟩,⟨Z680,Z1532,(R u56 Z2654 56),Z4028⟩,⟨Z866,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3039 121),Z866⟩⟩,⟨⟨(R u71 Z321 71),Z1104,(R Z2220 u105 105),Z3614⟩,⟨Z509,(R (R Z1310 u30 30) u58 58),(R (R Z2432 u103 103) u127 127),Z3854⟩,⟨(R u7 Z723 7),(R Z1577 u63 63),Z2700,Z4073⟩,⟨Z901,Z1865,(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z944,(R u101 Z1941 101),Z3373⟩,⟨(R u1 Z389 1),(R u7 Z1146 7),(R u124 Z2259 124),Z3689⟩,⟨Z567,(R (R Z1390 u89 89) u92 92),Z2544,Z3954⟩,⟨Z774,(R u128 Z1647 128),(R (R u56 (R Z2883 u54 54) 56) u64 64),Z774⟩⟩,⟨⟨Z158,Z991,(R u57 Z2067 57),Z3456⟩,⟨Z458,Z1193,(R u101 Z2311 101),Z3753⟩,⟨Z628,Z1475,Z2619,(R (R Z3998 u63 63) u127 127)⟩,⟨Z801,Z1752,(R u124 (R u121 Z2975 121) 124),Z801⟩⟩,⟨⟨(R Z191 u67 67),Z1051,(R Z2166 u105 105),Z3568⟩,⟨Z483,(R Z1233 u120 120),Z2362,Z3791⟩,⟨Z699,Z1540,Z2663,Z4038⟩,⟨Z877,Z1824,(R u128 (R u124 Z3084 124) 128),Z877⟩⟩,⟨⟨(R u7 Z335 7),Z1108,Z2225,Z3620⟩,⟨Z520,(R (R Z1314 u30 30) u58 58),Z2457,Z3873⟩,⟨(R u71 Z742 71),Z1582,(R u101 Z2736 101),Z4106⟩,⟨Z905,Z1870,Z3317,Z905⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z950,(R u56 Z2023 56),Z3385⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1165 71),Z2264,Z3710⟩,⟨Z571,Z1396,(R (R Z2566 u54 54) u58 58),Z3963⟩,⟨Z779,Z1712,(R u57 Z2921 57),Z779⟩⟩,⟨⟨(R Z162 u3 3),Z995,(R u57 Z2080 57),Z3509⟩,⟨Z467,Z1199,(R u62 Z2335 62),Z3760⟩,⟨Z641,(R (R Z1496 u89 89) u125 125),(R Z2644 u113 113),Z4012⟩,⟨(R u1 Z814 1),(R Z1760 u97 97),(R u121 Z2982 121),(R u1 Z814 1)⟩⟩,⟨⟨Z285,Z1060,Z2191,Z3574⟩,⟨Z487,(R u57 Z1245 57),Z2373,Z3828⟩,⟨Z704,Z1553,Z2677,Z4044⟩,⟨Z882,Z1842,(R u124 (R Z3102 u92 92) 124),Z882⟩⟩,⟨⟨(R u7 Z341 7),Z1121,Z2232,Z3651⟩,⟨Z526,(R (R Z1337 u89 89) u92 92),(R u128 Z2464 128),Z3877⟩,⟨(R u71 Z751 71),Z1591,Z2798,Z4132⟩,⟨Z909,(R u101 Z1901 101),Z3322,Z909⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z961,(R u56 Z2030 56),Z3424⟩,⟨Z446,(R u71 Z1172 71),(R u124 Z2268 124),Z3716⟩,⟨(R Z593 u92 92),Z1402,Z2586,(R (R Z3979 u63 63) u127 127)⟩,⟨Z790,Z1727,(R u57 Z2925 57),Z790⟩⟩,⟨⟨Z183,(R Z1017 u92 92),Z2135,Z3527⟩,⟨Z473,Z1209,Z2342,Z3776⟩,⟨Z652,Z1527,(R u56 Z2648 56),Z4022⟩,⟨(R u65 Z843 65),Z1773,(R u57 Z3015 57),(R u65 Z843 65)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1098 u30 30) u54 54),Z2195,Z3589⟩,⟨Z496,Z1288,(R (R Z2406 u39 39) u63 63),Z3832⟩,⟨(R u7 Z713 7),Z1558,(R u124 Z2687 124),Z4067⟩,⟨Z894,Z1850,(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),Z894⟩⟩,⟨⟨(R u71 Z365 71),Z1127,Z2241,Z3656⟩,⟨Z538,Z1349,(R u128 Z2477 128),Z3939⟩,⟨Z764,(R Z1627 u30 30),(R u56 Z2807 56),Z4140⟩,⟨Z914,(R u37 Z1910 37),Z3328,Z914⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z926,(R u101 Z1937 101),Z3351⟩,⟨(R u71 Z370 71),(R u7 Z1139 7),Z2256,Z3665⟩,⟨Z547,Z1366,(R u57 Z2499 57),Z3951⟩,⟨Z771,(R (R Z1632 u30 30) u64 64),(R (R u56 (R Z2880 u54 54) 56) u64 64),(R (R Z4157 u63 63) u127 127)⟩⟩,⟨⟨Z155,Z979,Z2055,Z3436⟩,⟨Z455,Z1187,(R u37 Z2284 37),Z3724⟩,⟨(R Z598 u92 92),Z1447,Z2615,Z3990⟩,⟨Z798,Z1749,(R u121 Z2930 121),Z798⟩⟩,⟨⟨(R Z188 u67 67),(R Z1022 u92 92),(R Z2143 u58 58),Z3563⟩,⟨Z480,Z1222,(R u62 Z2349 62),Z3784⟩,⟨Z682,Z1534,Z2657,Z4029⟩,⟨Z868,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3040 121),Z868⟩⟩,⟨⟨(R u71 Z330 71),Z1105,(R Z2222 u105 105),Z3615⟩,⟨Z512,(R (R Z1311 u30 30) u58 58),Z2435,Z3861⟩,⟨(R u7 Z725 7),(R Z1579 u63 63),(R u37 Z2712 37),Z4074⟩,⟨Z902,Z1866,(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64),Z902⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z945,Z1957,Z3380⟩,⟨(R u65 Z415 65),(R u7 Z1149 7),(R u124 Z2261 124),Z3690⟩,⟨Z568,(R (R Z1391 u89 89) u92 92),(R (R Z2562 u54 54) u58 58),(R (R Z3959 u63 63) u127 127)⟩,⟨Z775,(R u128 Z1648 128),(R (R u56 (R Z2885 u54 54) 56) u64 64),Z775⟩⟩,⟨⟨Z159,Z992,(R u57 Z2070 57),Z3469⟩,⟨Z459,Z1194,(R (R Z2325 u105 105) u125 125),Z3754⟩,⟨Z631,Z1487,Z2630,Z4008⟩,⟨Z802,Z1753,(R u124 (R u121 Z2976 121) 124),Z802⟩⟩,⟨⟨Z261,Z1054,(R Z2167 u105 105),Z3569⟩,⟨Z484,(R u57 Z1239 57),Z2366,Z3823⟩,⟨Z701,Z1543,(R u56 Z2666 56),Z4041⟩,⟨Z878,Z1830,(R u124 Z3086 124),Z878⟩⟩,⟨⟨(R u7 Z337 7),Z1109,Z2227,Z3641⟩,⟨Z522,Z1331,(R Z2458 u64 64),Z3874⟩,⟨(R u71 Z745 71),Z1584,(R u101 Z2742 101),Z4107⟩,⟨Z906,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3318,Z906⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z952,(R u56 Z2025 56),Z3386⟩,⟨Z440,(R u71 Z1167 71),(R u124 Z2265 124),Z3712⟩,⟨Z572,Z1397,(R (R Z2567 u54 54) u58 58),Z3971⟩,⟨Z780,Z1723,(R u57 Z2922 57),Z780⟩⟩,⟨⟨(R Z164 u3 3),Z996,Z2117,Z3510⟩,⟨Z469,(R u56 Z1200 56),(R u62 Z2339 62),Z3762⟩,⟨Z644,(R Z1497 u125 125),Z2645,(R (R Z4016 u63 63) u127 127)⟩,⟨(R u1 Z830 1),(R Z1761 u97 97),Z2999,(R u1 Z830 1)⟩⟩,⟨⟨Z287,Z1064,Z2192,Z3577⟩,⟨Z490,(R u57 Z1248 57),(R Z2376 u126 126),Z3829⟩,⟨Z705,Z1554,(R u124 Z2681 124),(R (R Z4049 u63 63) u127 127)⟩,⟨Z884,Z1843,(R u62 (R u57 Z3110 57) 62),Z884⟩⟩,⟨⟨(R u7 Z342 7),Z1123,Z2234,Z3652⟩,⟨Z529,(R (R Z1338 u89 89) u92 92),(R u128 Z2469 128),Z3878⟩,⟨Z758,(R Z1603 u127 127),(R (R Z2800 u120 120) u126 126),Z4133⟩,⟨Z910,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3323,Z910⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z964 u67 67),(R u56 Z2031 56),Z3427⟩,⟨Z450,(R u71 Z1174 71),(R u124 Z2269 124),Z3718⟩,⟨Z594,Z1405,(R Z2588 u113 113),Z3981⟩,⟨Z791,Z1728,(R u57 Z2926 57),Z791⟩⟩,⟨⟨Z184,(R Z1018 u92 92),(R Z2138 u58 58),Z3528⟩,⟨Z476,Z1210,(R u62 Z2343 62),Z3778⟩,⟨(R Z675 u30 30),Z1528,Z2650,Z4025⟩,⟨(R u65 Z849 65),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u124 (R u121 Z3027 121) 124),(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1100 u30 30) u54 54),(R Z2217 u105 105),Z3591⟩,⟨Z499,Z1290,(R (R Z2408 u39 39) u63 63),Z3833⟩,⟨(R u7 Z714 7),Z1559,(R u124 Z2688 124),Z4070⟩,⟨Z895,Z1853,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64),Z895⟩⟩,⟨⟨(R u71 Z366 71),Z1128,(R u124 Z2252 124),Z3658⟩,⟨(R Z540 u67 67),Z1362,(R u128 Z2481 128),Z3940⟩,⟨Z765,(R (R Z1628 u30 30) u64 64),(R u56 Z2813 56),(R (R Z4146 u63 63) u127 127)⟩,⟨Z915,(R u101 Z1932 101),Z3333,Z915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
