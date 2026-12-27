import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214460470) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 100344827939109294114897932) (lf 115457101795695841518534718)) (node (node (lf 647199) (lf 16913465468) (lf 647199) (lf 647199)) (lf 4228243495) (lf 68725718605853) (lf 3440941)) (node (lf 88520954929289) (lf 136901614280873) (lf 130857454854342) (lf 3244397)) (node (lf 10625756950164884652048) (lf 140200551833775) (lf 13503516619794991923246) (lf 10201251864))) (node (node (node (lf 11074117765) (lf 138550948364346) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 1827023) (lf 3350935)) (node (lf 10805715085) (lf 3557187619) (lf 53332690001951) (lf 3522871)) (node (lf 32437673615379) (lf 1548349) (lf 136904835915977) (lf 3391869)) (node (lf 87650737709102135901454371) (lf 55530236715013) (lf 15839592656) (lf 125354795368476))) (node (node (node (lf 22541666230281) (lf 16644636744) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664867) (lf 1777861) (lf 3326223)) (node (lf 29138736029701) (lf 846777897163456660) (lf 123710025179345) (lf 3195211)) (node (lf 88521223397517) (lf 103916399599773) (lf 109412288176133265261609002) (lf 11543830572)) (node (lf 55528357404677) (lf 40136939708425) (lf 8523800663) (lf 126455112319016))) (node (node (node (lf 15944059559941) (lf 15435874390) (lf 15944059559941) (lf 15944059559941)) (lf 90673421238059478307651620) (lf 53332287234073) (lf 3522845)) (node (lf 47832447000599) (lf 104465954168998) (lf 107598678076773038304280612) (lf 3244383)) (node (lf 86441664369572614550798358) (lf 69823216705567) (lf 15906726061) (lf 2031623)) (node (lf 125905692565637) (lf 745549) (lf 8523833403) (lf 139649520484396)))) (node (node (node (node (lf 10872733828) (lf 125356540198966) (lf 10872733828) (lf 10872733828)) (lf 127005338443943) (lf 14027432077) (lf 17114579134)) (node (lf 1433745) (lf 11745452199) (lf 12839366271999406604316) (lf 3309873)) (node (lf 119307817394313) (lf 16711622809) (lf 130857387475110) (lf 3482023)) (node (lf 10805813401) (lf 12819341473) (lf 17114718439) (lf 16644243480))) (node (node (node (lf 73735) (lf 704579) (lf 73735) (lf 73735)) (lf 128105521160357) (lf 53331750363153) (lf 3482023)) (node (lf 14027071633) (lf 3691405331) (lf 105785658223678075989245982) (lf 3522875)) (node (lf 12483543195) (lf 33539064438813) (lf 15638241481) (lf 3539325)) (node (lf 93469629776035) (lf 15369576645) (lf 958515) (lf 139648446742556))) (node (node (node (lf 84122371432581) (lf 1695830) (lf 84122371432581) (lf 84122371432581)) (lf 129205167038635) (lf 14832836805) (lf 3522835)) (node (lf 99516071190661) (lf 103366241058964) (lf 1013431976714764496) (lf 3342667)) (node (lf 121506572181645) (lf 12685058205) (lf 130857723322538) (lf 12483354682)) (node (lf 125905424130211) (lf 99135754527527676485877768) (lf 7986667575) (lf 98967589650476))) (node (node (node (lf 42334217805837) (lf 125359358771296) (lf 42334217805837) (lf 42334217805837)) (lf 130303739125925) (lf 16711885001) (lf 3424547)) (node (lf 100615985504407) (lf 12416639157) (lf 107598678076773038304034852) (lf 3375461)) (node (lf 12819095707) (lf 11732696719070564040734) (lf 15906676941) (lf 17046683655)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 114852565098911132447113276) (lf 12080242740)))) (node (node (node (node (lf 4630618117) (lf 139650191573046) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 15906480269) (lf 3162371)) (node (lf 1695919) (lf 16040452263) (lf 16980353229) (lf 3473717)) (node (lf 7969822186296669536392) (lf 94905178124558541550665754) (lf 57731273269289) (lf 3473779)) (node (lf 10805780625) (lf 104466222612640) (lf 140203773452463) (lf 94568469331996))) (node (node (node (lf 1237127) (lf 16912449603) (lf 1237127) (lf 1237127)) (lf 1044936279962468488) (lf 15101206733) (lf 3383707)) (node (lf 1812127763) (lf 11363464594523139899412) (lf 1843297) (lf 3547567)) (node (lf 51129237069845) (lf 68723570810925) (lf 16712016073) (lf 3441023)) (node (lf 55528088969251) (lf 15369543813) (lf 1007715) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 15435874383) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 12618104422856315822150) (lf 3408153)) (node (lf 12147990677) (lf 11437260579116744491030) (lf 1013430876934635680) (lf 3359063)) (node (lf 8117414157133615939732) (lf 16980091037) (lf 68726792478765) (lf 704519)) (node (lf 99517413531813) (lf 114912455598217) (lf 16711876792) (lf 109962706092076))) (node (node (node (lf 112710479126669) (lf 139653010145376) (lf 112710479126669) (lf 112710479126669)) (lf 1062952877763674276) (lf 123709622395033) (lf 3227943)) (node (lf 10330320810210796666888) (lf 12416639129) (lf 129757741613220) (lf 3506533)) (node (lf 14966841503) (lf 17114325179) (lf 15906480301) (lf 94568200896536)) (node (lf 56627600613411) (lf 15705161932) (lf 16980345020) (lf 125356405981236)))) (node (node (node (node (lf 10000343173) (lf 123157785346106) (lf 10000343173) (lf 10000343173)) (lf 8486322024707362447494) (lf 778319) (lf 3260675)) (node (lf 2214731785) (lf 26941055115281) (lf 1135030266232406172) (lf 3408183)) (node (lf 17044376608787) (lf 104466222637210) (lf 128108608659625) (lf 3449251)) (node (lf 8264866511433774596240) (lf 565315) (lf 130857723298000) (lf 109961632350236))) (node (node (node (lf 40133315338245) (lf 13422477384) (lf 40133315338245) (lf 40133315338245)) (lf 32438613270563) (lf 14027399313) (lf 3211535)) (node (lf 29138736029715) (lf 93091568025196665124454420) (lf 6510223393) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 12685107373) (lf 9150634525732254580904) (lf 10200743943)) (node (lf 29139809902597) (lf 113263121064070) (lf 8389566565) (lf 13892911144))) (node (node (node (lf 7379382255801213173892) (lf 16913129596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416811) (lf 1777753) (lf 3195163)) (node (lf 30238247673875) (lf 11437512784544503480342) (lf 7181492323) (lf 3490135)) (node (lf 2080595991) (lf 34638576148527) (lf 68726792233005) (lf 15301640199)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 8523849851) (lf 125355869110316))) (node (node (node (lf 918820095555379332) (lf 139653278580836) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 8255168603) (lf 3457321)) (node (lf 10330573015638421454856) (lf 136901614297241) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 18143888220177) (lf 17114325167) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 56628540137507) (lf 6241755205) (lf 8523735135) (lf 139650057355316))))) (node (node (node (node (node (lf 1106053) (lf 13893025846) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 14027432133) (lf 140203773386943)) (node (node (lf 647215) (lf 17047683198) (lf 647215) (lf 647215)) (lf 7449468967) (lf 68725987057741) (lf 3457325)) (node (lf 119307817394327) (lf 136901614280857) (lf 130857454854310) (lf 3211631)) (node (lf 10805829789) (lf 140200551833759) (lf 13503584176538449985582) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 139650460008506) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 1958095) (lf 3416479)) (node (lf 14026940557) (lf 3557187603) (lf 69825364451415) (lf 3359035)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 136904835915945) (lf 3416479)) (node (lf 11208532131) (lf 11953832472922519257092) (lf 974965) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 138551887888456) (lf 40134926016521) (lf 40134926016521)) (lf 102816082665643) (lf 1777813) (lf 3490065)) (node (lf 29139004465157) (lf 103366442524836) (lf 123710025113761) (lf 3244363)) (node (lf 121506840682651) (lf 139100906021037) (lf 16040960235) (lf 12080701492)) (node (lf 55528894275589) (lf 44535120453641) (lf 8523800631) (lf 16644374568))) (node (node (node (lf 24740957921293) (lf 2031702) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238057828838834188) (lf 15101272265) (lf 3359007)) (node (lf 47832446984211) (lf 104465954168982) (lf 107598382910851810972958756) (lf 3318163)) (node (lf 10805829783) (lf 69823216672815) (lf 139104127639781) (lf 2031751)) (node (lf 125906229436549) (lf 745551) (lf 8255266875) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 13758931085) (lf 140203706269886)) (node (lf 1695889) (lf 12819226795) (lf 15101305037) (lf 3375413)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 1908841) (lf 3359091)) (node (lf 123705863938201) (lf 12819308705) (lf 16040911023) (lf 138548666662936))) (node (node (node (lf 188423) (lf 15301640259) (lf 188423) (lf 188423)) (lf 828755251310133384) (lf 12396644407632502292496) (lf 3514795)) (node (lf 936836693155217544) (lf 3959840803) (lf 140202833862815) (lf 3277119)) (node (lf 1286173) (lf 68723570860077) (lf 15638241449) (lf 3359103)) (node (lf 1351717) (lf 13490495621) (lf 1007735) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 15033172047) (lf 92918464454789) (lf 92918464454789)) (lf 102816082649251) (lf 14832836757) (lf 3211543)) (node (lf 10268876933) (lf 1499191) (lf 1013431976714764448) (lf 3440973)) (node (lf 121508719730837) (lf 16980091061) (lf 1941613) (lf 13422362631)) (node (lf 99517413499043) (lf 99135754527527676485861384) (lf 136904835801273) (lf 100067101294636))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130304812884139) (lf 14564270233) (lf 3457315)) (node (lf 86871620378758) (lf 101717107974313) (lf 129757943210180) (lf 3391845)) (node (lf 14966579355) (lf 12819325111) (lf 15906676909) (lf 17046757502)) (node (lf 8412526040113757855876) (lf 1695949) (lf 139104127525053) (lf 13893009460)))) (node (node (node (node (lf 2483200005) (lf 109963645616186) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 3195139)) (node (lf 927837191354318982) (lf 16040583343) (lf 14832738461) (lf 3506485)) (node (lf 7969822190145161576584) (lf 94905178115550791936065562) (lf 57731139051561) (lf 3506547)) (node (lf 123705863905425) (lf 12752224416) (lf 9372022478413690945710) (lf 98966515908636))) (node (node (node (lf 1368199) (lf 17046683715) (lf 1368199) (lf 1368199)) (lf 1044936279962452104) (lf 14027432081) (lf 3227913)) (node (lf 10109040946669330530323) (lf 11363716799950764785700) (lf 6510338129) (lf 3178821)) (node (lf 51129237069837) (lf 68723570810909) (lf 16712016041) (lf 3211649)) (node (lf 29140078338083) (lf 1026932878649892996) (lf 1007667) (lf 11274838056))) (node (node (node (lf 110512261177481) (lf 15436734566) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430763) (lf 12618104422856315822102) (lf 3473689)) (node (lf 12147925125) (lf 11437512784544503578662) (lf 6913040483) (lf 3408215)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 68726792429645) (lf 1106006)) (node (lf 95119098552453) (lf 128106595131529) (lf 136904768684216) (lf 13892943916))) (node (node (node (lf 95118293049477) (lf 126459138850916) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 136904298930329) (lf 3326247)) (node (lf 84628054144109948558278664) (lf 16711622839) (lf 1062977070777794724) (lf 3539301)) (node (lf 1318945) (lf 12819292335) (lf 139104127590605) (lf 98966247473176)) (node (lf 30239724216359) (lf 1679437) (lf 139104060407996) (lf 126455917625396)))) (node (node (node (node (lf 11074084997) (lf 125356808634426) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 909391) (lf 3285391)) (node (lf 3288473609) (lf 1369121227842879504) (lf 1826911) (lf 3424567)) (node (lf 32437673631771) (lf 855787295844155546) (lf 16712016103) (lf 3187075)) (node (lf 1335331) (lf 811075) (lf 15973843176) (lf 13892812828))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 58827831877675) (lf 15101206673) (lf 3244303)) (node (lf 29139004465171) (lf 11363716799950764670996) (lf 106389051217826615441096736) (lf 3408201)) (node (lf 85837127663780156267462668) (lf 12685107357) (lf 1925227) (lf 10201653272)) (node (lf 55528894308389) (lf 1035941177416278150) (lf 8389566517) (lf 11274993704))) (node (node (node (lf 7379454313395251101828) (lf 17047347326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 59926403964965) (lf 53332287348809) (lf 3244315)) (node (lf 47830433718291) (lf 93696104730988573316399126) (lf 6913024035) (lf 3539287)) (node (lf 4228112407) (lf 34638576148511) (lf 13429720636300764741676) (lf 15301927012)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 8389615723) (lf 126455380754476))) (node (node (node (lf 918828891648401540) (lf 16644882534) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 12765696389844770185242) (lf 3506473)) (node (lf 10330573015638421438472) (lf 12416622761) (lf 108203214755541699262988326) (lf 3506535)) (node (lf 53328528777241) (lf 17114325151) (lf 1957999) (lf 109961363914776)) (node (lf 56628540203047) (lf 7315497029) (lf 8523735103) (lf 102266795671606))))) (node (node (node (node (node (lf 1335429) (lf 12214517814) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 14832771277) (lf 17114710238)) (node (node (lf 9961593105864873607174) (lf 139654889193596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 68725987057693) (lf 3522861)) (node (lf 88520954912905) (lf 12416524441) (lf 1071984270166769830) (lf 3285391)) (node (lf 10805829785) (lf 9371806279240076607646) (lf 16040943847) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 1712209) (lf 3449251)) (node (lf 10805715081) (lf 3959873587) (lf 69825364418591) (lf 3391803)) (node (lf 102815008792731) (lf 33539064504349) (lf 128108608430249) (lf 3441021)) (node (lf 11476967587) (lf 11953940561512599404548) (lf 1007733) (lf 16644276252))) (node (node (node (lf 40134926082057) (lf 139651399532616) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 1810629) (lf 3358995)) (node (lf 86321931657349) (lf 103366442524820) (lf 123709890896033) (lf 3260747)) (node (lf 121506572230805) (lf 139100906021021) (lf 15906726059) (lf 12214255623)) (node (lf 95119098552483) (lf 99135164195684672269221896) (lf 7986798679) (lf 138549740404776))) (node (node (node (lf 24740957888517) (lf 16912449622) (lf 24740957888517) (lf 24740957888517)) (lf 90673421238059478307602444) (lf 16711950553) (lf 3178785)) (node (lf 47832447049751) (lf 101167352037526) (lf 107598678058756990325784612) (lf 3375457)) (node (lf 14966595743) (lf 69823216672799) (lf 139104127639725) (lf 16912449543)) (node (lf 8412526040113757855906) (lf 876623) (lf 2072701) (lf 102266661453876)))) (node (node (node (node (lf 1409359877) (lf 16644489270) (lf 1409359877) (lf 1409359877)) (lf 100617059360931) (lf 15906611405) (lf 8523849825)) (node (lf 1433759) (lf 16040452267) (lf 16980386013) (lf 3391797)) (node (lf 7969714099905612644488) (lf 1531963) (lf 57731273498697) (lf 3391859)) (node (lf 10805813393) (lf 12685090977) (lf 17114718383) (lf 139648178307096))) (node (node (node (lf 319495) (lf 15435874371) (lf 319495) (lf 319495)) (lf 1044936279962468516) (lf 123709085556937) (lf 3522821)) (node (lf 1543675923) (lf 3959840787) (lf 123160269275294) (lf 3309887)) (node (lf 18143888236565) (lf 68723570860061) (lf 136904835899593) (lf 3383707)) (node (lf 24741763391523) (lf 15369609413) (lf 974947) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 15034081376) (lf 92919001325701) (lf 92919001325701)) (lf 129205167055019) (lf 14832672917) (lf 3277079)) (node (lf 12147957909) (lf 34638307680279) (lf 1013431976714698912) (lf 3178833)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 68726792478821) (lf 13422878792)) (node (lf 125905692565667) (lf 119311039013061) (lf 16712007896) (lf 102266124582956))) (node (node (node (lf 95117487743109) (lf 16644833376) (lf 95117487743109) (lf 95117487743109)) (lf 130304812884133) (lf 16711884953) (lf 3522851)) (node (lf 100066162565254) (lf 136901614297269) (lf 129757943210148) (lf 3424613)) (node (lf 12819095703) (lf 12819325103) (lf 16980484301) (lf 85772107743256)) (node (lf 1368103) (lf 1925325) (lf 16980476124) (lf 12080300084)))) (node (node (node (node (lf 4630683653) (lf 13893058618) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 663631) (lf 3227907)) (node (lf 1187857) (lf 1071961176664260774) (lf 16980353181) (lf 3522869)) (node (lf 7969822190145161560200) (lf 105015911211163) (lf 15638257893) (lf 3539315)) (node (lf 15100813465) (lf 12752191648) (lf 16040960233) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 13422420040) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 15101206729) (lf 3244301)) (node (lf 1220629) (lf 11363716799950764785684) (lf 53332689952801) (lf 3227973)) (node (lf 51129505521685) (lf 68723570745373) (lf 15638012073) (lf 3244417)) (node (lf 29140078370853) (lf 1630279) (lf 811059) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 2031695) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 12618104419557713690646) (lf 3490073)) (node (lf 1237015) (lf 11437512784544503578646) (lf 7181475939) (lf 3424599)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 68726792429613) (lf 15033171975)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 136904768684216) (lf 11543429164))) (node (node (node (lf 112710479093893) (lf 16644866148) (lf 112710479093893) (lf 112710479093893)) (lf 1062952877763674252) (lf 136903761928345) (lf 3375401)) (node (lf 10330573015638421454868) (lf 101717107875993) (lf 1892455) (lf 3359079)) (node (lf 18144022470681) (lf 12819292319) (lf 139104127590573) (lf 100065759117336)) (node (lf 56628003282983) (lf 5436448837) (lf 139104060407996) (lf 16644472884)))) (node (node (node (node (lf 13221568645) (lf 126456320278586) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1712335) (lf 3293443)) (node (lf 5436088337) (lf 3691421747) (lf 53332690034775) (lf 3473719)) (node (lf 32437539397651) (lf 103366643761306) (lf 15638257865) (lf 3219847)) (node (lf 2885984291) (lf 1613893) (lf 15973843152) (lf 10469687324))) (node (node (node (lf 40133852209157) (lf 125357748158536) (lf 40133852209157) (lf 40133852209157)) (lf 32438747488291) (lf 8265082710607389065360) (lf 3260687)) (node (lf 15944596496389) (lf 101716973625493) (lf 123710025212113) (lf 3457353)) (node (lf 85837127663781805736230924) (lf 16980091067) (lf 7449976939) (lf 11274616839)) (node (lf 55528088969221) (lf 126457663250566) (lf 7852564533) (lf 123156577386536))) (node (node (node (lf 7379454317793297612932) (lf 15033172054) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 59926403964941) (lf 53332287348761) (lf 3391773)) (node (lf 30238650343447) (lf 105015642742935) (lf 1876069) (lf 3359067)) (node (lf 6375596055) (lf 69823216705591) (lf 15906726117) (lf 15435874311)) (node (lf 99517413499013) (lf 8560262142083443753096) (lf 8389615707) (lf 16644407340))) (node (node (node (lf 918828892453707908) (lf 138553901154406) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 1810525) (lf 3522857)) (node (lf 101715094462613) (lf 12416622745) (lf 108203214782563847118569510) (lf 3539303)) (node (lf 53328528777233) (lf 105015911309487) (lf 69826438324327) (lf 10201194520)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 8523604031) (lf 12214362166))))) (node (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 15906513101) (lf 17114710206)) (node (lf 1302673) (lf 91277957943850287122169894) (lf 68725718491165) (lf 3359023)) (node (lf 119309428007061) (lf 16711622825) (lf 127558852591782) (lf 3309935)) (node (lf 15100813471) (lf 12819341497) (lf 17114718443) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 647235) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 53331750395977) (lf 3457285)) (node (lf 14026940553) (lf 3691405347) (lf 105784551419033653416149022) (lf 3440955)) (node (lf 10604478619) (lf 68723570860085) (lf 16712016101) (lf 3473789)) (node (lf 11476983971) (lf 125907840344261) (lf 958563) (lf 138548935098396))) (node (node (node (lf 79791760533807327459983364) (lf 704591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204227498147) (lf 1810581) (lf 3391763)) (node (lf 10537345173) (lf 101167217803412) (lf 123709622460577) (lf 3293515)) (node (lf 121506572230797) (lf 12685058221) (lf 16040943787) (lf 12214919222)) (node (lf 99517145063587) (lf 99135754527523827993837576) (lf 7986798647) (lf 139649252048936))) (node (node (node (lf 42333143932933) (lf 17046683734) (lf 42333143932933) (lf 42333143932933)) (lf 103915460059301) (lf 15101272217) (lf 3359011)) (node (lf 84023517438318590189256710) (lf 104465886920854) (lf 107598678076771388835266596) (lf 3514795)) (node (lf 10671579287) (lf 11732696719070832476190) (lf 16980484325) (lf 16912539772)) (node (lf 8412490009117514285188) (lf 876635) (lf 8389501021) (lf 109963242962996)))) (node (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 14832738445) (lf 25770836064)) (node (lf 1695903) (lf 12819226791) (lf 15101304989) (lf 3424565)) (node (lf 7969822190145161576596) (lf 94905178124558541550665770) (lf 57731273498665) (lf 3424627)) (node (lf 15100813469) (lf 12752224440) (lf 140203773485287) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 2031683) (lf 1122439) (lf 1122439)) (lf 1044928033423917192) (lf 14027432137) (lf 3547567)) (node (lf 1812111379) (lf 1482805) (lf 139652943691934) (lf 3350935)) (node (lf 15944730714125) (lf 33538661785629) (lf 136904835899561) (lf 3408255)) (node (lf 29139809902627) (lf 13758931077) (lf 974899) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 15302516836) (lf 110511187370117) (lf 110511187370117)) (lf 837765199746654370) (lf 120960776175764) (lf 3375385)) (node (lf 10537312389) (lf 34638307581975) (lf 1013431976446263456) (lf 3342673)) (node (lf 8117288054694580748428) (lf 16980091053) (lf 59930565189677) (lf 647175)) (node (lf 125906229436579) (lf 128107132035269) (lf 16712007864) (lf 11543273516))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 846771849111306380) (lf 136904298930377) (lf 3211559)) (node (lf 1253401) (lf 12416639145) (lf 127558718357668) (lf 3457381)) (node (lf 14966579351) (lf 12819325087) (lf 16980484269) (lf 92369177608216)) (node (lf 30239321546787) (lf 1925327) (lf 16980476092) (lf 123157382692916)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12482953274) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322021408760414342) (lf 647239) (lf 3252619)) (node (lf 3288473613) (lf 26941189365801) (lf 139103053652125) (lf 3359031)) (node (lf 1269787) (lf 104466222637226) (lf 136904835916005) (lf 3252619)) (node (lf 15100813457) (lf 12617973920) (lf 15906709713) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 13893173320) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 123709085524113) (lf 3162383)) (node (lf 15944596496403) (lf 11363716796102272647188) (lf 6510321697) (lf 3342661)) (node (lf 85835946946058649289785356) (lf 12685107381) (lf 136904835670185) (lf 3277185)) (node (lf 55528357437477) (lf 56630687899719) (lf 13651140118578578866226) (lf 11274936360))) (node (node (node (lf 6198790635083801870468) (lf 2031823) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 103367511432038939215052822) (lf 3522841)) (node (lf 17044108140563) (lf 11437512780695877238806) (lf 6778806307) (lf 3473751)) (node (lf 4228128799) (lf 1564735) (lf 59930162339885) (lf 15033491552)) (node (lf 99517145063557) (lf 7969930299079227113608) (lf 136904768684216) (lf 123156845821996))) (node (node (node (lf 112711552966797) (lf 138553766936676) (lf 112711552966797) (lf 112711552966797)) (lf 1062952877763625100) (lf 6241869851) (lf 3408169)) (node (lf 10330573011789929414664) (lf 136901614297257) (lf 108203214782563847118798918) (lf 3408231)) (node (lf 53328528793625) (lf 17114325175) (lf 139104127393965) (lf 102264782405656)) (node (lf 56628540153895) (lf 7315529805) (lf 2089087) (lf 138550545711156)))) (node (node (node (node (lf 10000375941) (lf 16644522042) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929636) (lf 1695943) (lf 3326211)) (node (lf 82209907429036952849055752) (lf 3959857203) (lf 69825498701911) (lf 3506487)) (node (lf 50031738724379) (lf 104466155389082) (lf 15638257833) (lf 3375485)) (node (lf 2886000675) (lf 55530505183301) (lf 15973810384) (lf 123155772080156))) (node (node (node (lf 40134925950981) (lf 126457259802696) (lf 40134925950981) (lf 40134925950981)) (lf 10994736874783114616866) (lf 1810649) (lf 3293455)) (node (lf 29139004497941) (lf 103915996881045) (lf 123710025212065) (lf 3490121)) (node (lf 88521223397525) (lf 103916399665325) (lf 7449960491) (lf 11275395112)) (node (lf 55528894341157) (lf 1646665) (lf 8523800679) (lf 125355600674856))) (node (node (node (lf 1155085) (lf 15301640278) (lf 1155085) (lf 1155085)) (lf 59926672416781) (lf 48934106505241) (lf 3490077)) (node (lf 47830836387863) (lf 855785096552431766) (lf 107598678076773038304280644) (lf 3277149)) (node (lf 6375858207) (lf 69823216705583) (lf 16980484331) (lf 15436144742)) (node (lf 125906229502117) (lf 647245) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 7449468971) (lf 68725987057755) (lf 3309867)) (node (lf 119307280507029) (lf 16711622837) (lf 131407277777063) (lf 3539307)) (node (lf 53328528744465) (lf 140200551866543) (lf 69826438291503) (lf 13892780056)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 69826438225983) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8c2443c1d70011 0x221a444c51f0416 0xc5413a4887838e 0x1c8c34643158682) (w 0x4310861e9117 0x2236312868e8c3f 0x17b2447c34b0bdd 0x1c5c3614891891a)) (q (w 0x224e00083e90c2a 0xfc244ac0d505a9 0xa7415a48978922 0x20dc44b85ec9133) (w 0x226e2b683f0912f 0x181441b8587112e 0x227638486ee912f 0x2286270889f8d22))) (q (q (w 0x430ac6170c29 0x1ac08e86350c2f 0x18e2035c13d0272 0x404286130e3a) (w 0x19408e811b0c6b 0x173a451c13d0272 0x1cb434b48a58a66 0x1bd639686f4914f)) (q (w 0x138427c88a98dd2 0x171c26981b703ee 0x22b618085ce9157 0x1742457c2fb071d) (w 0xbe617c88b188da 0xad2390c7230e41 0x14cc45648b3853e 0x22d64468724915b)))) (q (q (q (w 0x22de14f85e9056a 0x182245cc1bb0565 0xc0c45848bb86ee 0x22f62b584ec8607) (w 0x188e311870d0b6d 0x134c27c870d8dee 0x149c0fb883d0b72 0x22b417f85cf0f6a)) (q (w 0x149c45e48bf8b8e 0x6d441e87d1117b 0x1a2c15981ab0376 0x7dc16986970c62) (w 0xc1c45248c18b8e 0x2304462c7b51187 0x22fc3f385bb064e 0xdc440985df054a))) (q (q (w 0x20fc2bd860906ae 0x225c42186050b12 0x86a44bc8bb0ffe 0x6fc15948bf834e) (w 0xaca463c3311183 0x225c42048c9836a 0x2143108640912f 0x190606882c88c43)) (q (w 0x16da465c1850729 0x173a318c6310e16 0x142c420870b8612 0x3341634897912e) (w 0x1a343918650919b 0x1a5631786948d1b 0x233e0e781e30011 0x15ac13b80a30b41))))) (q (q (q (q (w 0x234e0fb84f891a3 0x1b5246ac57307e1 0x1a6a36ac7310e32 0x235e398869b8e32) (w 0x1caa46ac56311a9 0x18bc350472b8e5a 0x3341a582c48d43 0x236e28b85ce91b3)) (q (w 0x173246ec4950be1 0x110427748df8a4e 0xb940b680ea8883 0x1c7436048e185c2) (w 0x238e04283e90c72 0x1a5e34b872d0c9d 0x5ac09348e581ea 0x23a6453867491cf))) (q (q (w 0x233c16448eb85ae 0x23be28b85cc91db 0x17c2478c2ed0ba1 0x1d2400448f38696) (w 0x1bb638c86ec91eb 0x175a1d4c3a909d5 0xb0a47bc4690a6e 0x75427748f9868e)) (q (w 0x1d063a0800891f7 0x223a1c7430011 0x1c7432c48fd8ec6 0x23fe2a183f08cb3) (w 0x24062ba834f0bdd 0x240e19984850279 0xd3c482c56f0bdd 0x24262b083f0920f)))) (q (q (q (w 0x242e19a83291041 0x7a2486c1c70585 0x243e11982310346 0x1a0a375c7230dd5) (w 0x18bc33046838e12 0x244631486908cc3 0xb92489c37305bd 0x81c48949158406)) (q (w 0x245e1b780929227 0x9bc138841100f1 0x246e44f84e49233 0x44a48ec3770c0d) (w 0x22c248fc19508e6 0xa7415b4921860a 0x174e23485d29247 0xb8a393c7090e4d))) (q (q (w 0x221c163492586ee 0x24a62c48606924f 0x1732239c4730bad 0x1c8c32e492b88d2) (w 0x24b60e582c88cbb 0x17c2497c55f07e1 0xc242e84931869e 0x24a49ac4751267)) (q (w 0xc1c2e94937840e 0x68c11949398a6e 0xdec049493b8462 0x15b4497493d86f2) (w 0x24fe1a885f0925f 0x250e3c58941892a 0x17c24a2c5310b99 0x245a4a3c495068a)))))) (q (q (q (q (q (w 0x92c18b491786da 0x25260e2822a8497 0x252e3fd83230f95 0x25362b2857707e1) (w 0x17b2315c62b0cbd 0xdf418b465f8a96 0x253e36083e886fb 0xdf24a8c28f0461)) (q (w 0xc84482437d8486 0x170c1ae82d4920b 0x1fd40dd887492a7 0x255e44f82b292ab) (w 0xee24acc5e1061d 0x1382292c3bd0a4a 0xddc494495b89a6 0x13c1d583d892bb))) (q (q (w 0xeae2c28502809f 0x24a4afc1ab0565 0x1614280496181d2 0x25962b385ec92c7) (w 0x14024b3c5890b3d 0x13ba4b4c5890772 0x1aaa4b5c1db0762 0xb0a355c63d0e0a)) (q (w 0xc141ca496d866e 0xcc4159496f8322 0x140f549718b76 0xdac18c41e583ca) (w 0x1b4639686d083d7 0x25ce2468465089d 0x8824bac5270b9d 0x87a4bbc1f70a22)))) (q (q (q (w 0xb4a4bcc50f03ee 0x23224bdc5c703ee 0x13824bec323053e 0x1bbc2d8c5e90b62) (w 0x1a4431286290e4a 0x1b9c32a46258d1e 0x7cc1ac82d28cab 0xfa430d86c48d1f)) (q (w 0x14d42d0461b8dbe 0x406080822a8d8b 0x3ea36fc34f0be5 0x19da4bfc17b008a) (w 0x8d418749818dd6 0x1b0e36183e89307 0x13c24c2c51509d9 0xbfc2e749878816))) (q (q (w 0x262e10582e09313 0x1732314c6290cf1 0x5ac09445218a42 0x263e1ab8394931b) (w 0x260e0d483571305 0x22c24c8c0cd0589 0x1a3407d49938612 0x18e631c8084932b)) (q (w 0x25fa317c62f0cad 0x1c9c377465788c2 0x1c9e1db84fa8ddf 0x25fe07085c905a9) (w 0x19e2470c20311c1 0x7b417246799222 0x22ce19388b29223 0x18d24cbc1bb1245))))) (q (q (q (q (w 0x25c24ccc0dd01b2 0x11bc2ea499b853a 0x136c449499d8a62 0x1bbc27044d989b2) (w 0x16e42d985b50bd2 0x267e10382e08b67 0xb5a4d0c4290791 0xc1c2eb49a3853a)) (q (w 0x3ec34682b4934b 0x26a617682e2934f 0xfa24d5c33f0591 0x2fc4d346c98d92) (w 0x26be17d82c0935b 0x19d22ebc5330bad 0x172443349b18dea 0x41402b49b39022))) (q (q (w 0x244a4dac0a50032 0x15b42f6491385de 0x26e636886b8936f 0x18ca4ddc5890a01) (w 0x35422a46338e2e 0x26fe02a8230937b 0x1ad24e0c0e101ed 0x184400046b58e2e)) (q (w 0x127422846118e36 0xa7c19382b89387 0x14e0298230938b 0x271e0e2824504dd) (w 0x167a4e4c52909d5 0x2aa4e5c423083a 0xe0c04949cd80a2 0xa7446443818702)))) (q (q (q (w 0xcc20f89688707 0x162428a85031376 0x6fc0da87be92d3 0x16cc31282b2939f) (w 0x274e1ab897a93a3 0x24a4eac33b0f29 0x23fa4ebc37506e6 0x23fe2cf85a1081a)) (q (w 0xb8c17080e9126d 0x27661ce84f2926f 0xe5a33cc679043d 0x15842ce49db860a) (w 0x5cc1c949dd8b0e 0x259e28e896693bf 0xce44f0c3710725 0x27962b8859c93c7))) (q (q (w 0x2064411849f102d 0x27a614e897a93cf 0x18f24f5c1bb0fb1 0x1aac042463d8e0a) (w 0x163c303436786ce 0x18dc38d86648d57 0x128c4714665810a 0xc2c1cb44a3894a)) (q (w 0x27b61b8860a894b 0x181a4f0c33b13c1 0x161c30349ef8a86 0x27ce02a811493e3) (w 0x27d6206840f04e9 0x454207801f00f9 0x1c0a00fc051139a 0xfa42c086c10e3a))))))) (q (q (q (q (q (q (w 0x430a865a881f 0x91418b46158246 0x1b060f682d68cb7 0x1a8a4fbc5b509c1) (w 0x27e634586a38e5a 0x1ac435449fb8622 0x27f612382708d53 0x8aa4ffc1f70441)) (q (w 0x184c000404b8096 0x280607088168c27 0xe5231ec63d0109 0x134c27c4a0386ee) (w 0x5160a28126940b 0x1724dac02f1369 0xcc10b405d805e 0x164e2118592842f))) (q (q (w 0x12ba256c4210959 0xcc10d44af8842 0x84e01982128437 0x86210ac0330429) (w 0xa2445f42198066 0x3b601880ec917f 0x10f2075c03101d5 0xbc02c443d883a)) (q (w 0x15e017805680b3 0x39a02dc02f00b5 0x105421540e78056 0xa601480468857) (w 0xe92023c3990745 0x106425343a38732 0x129e20c84a8874b 0x160a254c41b0b01)))) (q (q (q (w 0xb40ff45818836 0x7f601681fc83ff 0x247a100c02d0401 0xa944a945838612) (w 0x13e235804e923f 0x14a459c5bb1165 0x16ec4e240538a6a 0x232e18288ca92a7)) (q (w 0x22aa463c5b9118d 0x16e431248ab8a1e 0x13661cd84d88c4b 0x2662207c41b081d) (w 0x272c47f49998056 0x24de17a893691ff 0x2451c3291145 0x187400046198c32))) (q (q (w 0x187631380168003 0x21200bc62d002d 0x18dc04246278c76 0x21631f80848c5b) (w 0x2ca04fc643013d 0x191405946378c8e 0x2ce32480b28c77 0x6820b0c66302c1)) (q (w 0x19a40d0463f8cd6 0x191633381a08c87 0xa1a0d0c66d0341 0x1b1c1f442878d0e) (w 0x1006365840087d3 0x150223dc6dd08f5 0x1c3c2db45418dfe 0x192638a85b68c8f))))) (q (q (q (q (w 0x16da331c7130b6d 0x1cb431d45b78e22 0x58639681608c77 0xa1a322c72d0c89) (w 0x1cb423d42878e5a 0x199e38486bc88f7 0x1872334c7090df1 0x1c2431f461d8e12)) (q (w 0x19ae37386be8c7f 0x27a336c6e70db1 0x1c8c352409f8dce 0x18de39186368d0f) (w 0x191a321c7190c85 0x1ac434246478e32 0x19f6358867c8d0b 0x2ca00bc6b1002d))) (q (q (w 0x1ac40d040b38d62 0x18b638d862c8343 0x253a309c71d0c25 0x1c5c33846a58e3a) (w 0x186638286188ce3 0x212000c6e30001 0x1b8c1f440858dc6 0x19ce357867287d3)) (q (w 0xee21ddc41f0775 0x107c1de43b9883e 0x1abe01988be877b 0x22292c41f0a49) (w 0x1cfc00446b18e9a 0x1afe3b580088d7b 0x22363c75f0011 0x1d1c00446cb8ea6)))) (q (q (q (w 0x1b7639d80088db3 0x22371c7670011 0x242413a46e78eae 0xdc4306885a8df3) (w 0x1c1614e82d28dff 0x1e82384c29d05a9 0x42a387c78f0376 0xa8c30b471181da)) (q (w 0x222c34c42a18542 0xa7438482b50e27 0x1c5e0b380ec8e2b 0x1c661a582ff0589) (w 0x8dc16985ab061d 0xb4a2d5c2a503e6 0x6dc112471b8b86 0x18c214809e8e3b))) (q (q (w 0x1c8e28d85cc813f 0x1cb634f866d08a9 0x1cee07b8697123d 0x18d23a6c1ef1331) (w 0xd642d54757846e 0x1d360f9874c8b57 0x1d9e4bd88e9043d 0x8fa45fc51b0b9d)) (q (w 0x600089098cfe 0x72c161494f8a7e 0x281e3e9889a938b 0x18e14c806304c9) (w 0x882132c57b1155 0x136c3224a098076 0x1044cc4a0b8472 0x166a506c0fb01ea)))))) (q (q (q (q (q (w 0x13ea507c56b0a4e 0x7dc2878a1189a6 0x1b542284a138b8e 0x28561ce84e48dab) (w 0x13b250bc2ed0585 0x1b443274a198a2e 0xfc250ec4531437 0x5b40754a1f9006)) (q (w 0x7b4510c2e105ca 0x28960db84e09447 0x1aea513c6f309c9 0x1aee1e384e50dd6) (w 0x28a6269850f09c1 0x27aa515c6690d21 0x18a411249eb836a 0x28be2848852945b))) (q (q (w 0x1f2c518c2f30b9d 0x28d617983969467 0x272251bc5c110c5 0x135427043a7874e) (w 0x28e63dc83f09393 0xb120c0c6650301 0xba4161466585d2 0x6c60d884e09477)) (q (w 0x28f61b283630c71 0x226a51fc5670fb1 0x5e407d489b909e 0xa641124a418082) (w 0x226e2b3889a9487 0xb52522c85907e1 0x1d3416a4a4786b6 0xba41cb4a4985a6)))) (q (q (q (w 0x293636884549497 0xc420d8c4d70361 0x186c2444a4f82b2 0x5dc06e80f88913) (w 0x48e32c81228c37 0x184a14dc6890535 0x77c47c4659835e 0x1474107850283bf)) (q (w 0x1b0c26b86168d13 0x29462c3860491f3 0x291e15280dd148d 0x137a347c2a50d1d) (w 0x9f410f4a5389aa 0x1c0c25442838506 0x295626a8a248953 0x189a321c2390c85))) (q (q (w 0x4e21acc35b06b2 0x1e7a52bc11b02ea 0xb5a52cc7d7069a 0xd1c1cb4a5b8e5a) (w 0x10d423784d094bb 0x2986148821294bf 0x2892531c5070a02 0xbfc52e4a258aaa)) (q (w 0x299e1a6839294cb 0x6d4348862912ed 0x26e41e44a699192 0x10cc4f249b988a2) (w 0x1a7c336845293cb 0xa9c154861294d7 0x37c06d8634854f 0x29562a78a5494db))))) (q (q (q (q (w 0xb84171821112c1 0x3ea4b0c2f113ae 0x1a72537c03b017a 0x25ec27e8a718cd2) (w 0xbfc2e84a7383ee 0x29de17985d094eb 0x173428d85310775 0xa240d382508777)) (q (w 0x56c32680e68513 0x186616b82d30c32 0x49a326c6470e49 0x29e618f83170676) (w 0x29ee3fd85df101d 0x23d253ec5670bdd 0xb1a47ac1e3039e 0x23d647a881f05fe))) (q (q (w 0x168c0fb83b714b5 0x205446a4a5b8b52 0x1ddc0708a5a91ab 0x174417989930ff6) (w 0x17b421f881708b6 0x14b440e87b11026 0x235427585170a5e 0x208440f89731032)) (q (w 0x25ce47a87e50b76 0x208446a84450bd9 0x25cc47a87e50b76 0x16e438c882091ab) (w 0x206c2de87e5103e 0x19b437d48d591aa 0x25ce0bd80f491eb 0x2382221c44311a9)))) (q (q (q (w 0x110c2e648d585d6 0x296e23488128887 0x286e2298a1b01e9 0x17ba221c443103d) (w 0xd2c53fc815125e 0x149c40d85bd0fca 0x11942e84a818886 0x16e4293881a9507)) (q (w 0x207c2218a811042 0x2a06318868a8887 0x2932542c59709a1 0x38422f8a87876e) (w 0x2a2e23285cc9513 0x17b42f8838d1509 0x11942e6848d1506 0x2a363368692950b))) (q (q (w 0xc1c3d8851314b5 0x1f3252dc5cd0b9e 0x6ac0da8a190aea 0x28661a88a7c8aeb) (w 0x204c32b8a7d8f2e 0xadc349865508d2 0x23bc54288190886 0x1fec14e83090eee)) (q (w 0xbfc3f285751462 0x206c46d83070f62 0x2fc53e42b794b6 0xbfc3bb87e5056e) (w 0x296c40d88db0612 0x1ec418385ce856f 0xadc40e88130a22 0x2fc3cb42b79256)))))))) (q (q (q (q (q (q (q (w 0x15d623684950eee 0xf2407c84b508ad 0x1a7c33386550cda 0xedc07082d70d3a) (w 0x3da25ac4610b8e 0x205a40dc2d70d2e 0x1ec40fb8045096a 0x173c18483070eee)) (q (w 0xadc54288191026 0x1fec4c487e5053a 0x141a15bc92b1462 0xa7440d84b583da) (w 0x2fc49f879694b7 0xee40228a5b0aea 0x172407084691026 0x1f9451887fb0e92))) (q (q (w 0x1ddc2e684591312 0x173c18387b10612 0xade40b82b7103a 0x195a2bac18d072d) (w 0x273c40982bb0d1a 0x14cc29385310f62 0x1f943cb87cd017e 0xc841a58351069e)) (q (w 0xadc54288190886 0xade53f89930eee 0x22e2221c4690a41 0x187c35b4521853a) (w 0x22e624d86048f2f 0x12b2291c5230b9d 0x24fe302860702e2 0x114252dc3b709ed)))) (q (q (q (w 0x22c43bb4a7d8da2 0x28a60dd8a2894ff 0x24aa542c0bf0cad 0xe7c26f4a8f8a62) (w 0x239647287089523 0xbcc549c377071d 0x23d647a8456952b 0x28ea173c20f05cd)) (q (w 0x14bc2e74a97868e 0x6344eb838e8a5f 0x2a6e0b182e29533 0x29dc23284ad0c11) (w 0x208254dc2f31536 0x119440c82b70c1a 0xddc54d42b794ee 0x208a410c2b71046))) (q (q (w 0x208417982b71406 0x20864fb82b2856f 0x238a17bc2f71149 0x13ea4fbc4a1093a) (w 0x171c0fb89770782 0x29fc18487769537 0x29447f8a5e94ff 0xf541ed801d00ae)) (q (w 0x26ea52fc46f086a 0x16d427d4a9d8a36 0x1b5c350866905ae 0xedc22a85c70db6) (w 0x2a7e2e380e108be 0x29fc4098511102e 0x2a3c15b87fb03ee 0x204c45f881c9027))))) (q (q (q (q (w 0x1fec14e87e505fe 0xee425a47e5856e 0x204c40e84430e92 0x2a8453582d69543) (w 0x2a2c40c845d0fca 0x1fec40b85c901c2 0x18d215bca7f056e 0x279a3f2c1f303de)) (q (w 0x110c1dc82b71376 0x204c40e87491516 0xade409881d0a36 0xade15b88c30f61) (w 0xe5a3a4c5330b99 0x5cc1ca47b1831e 0x279e1838a829027 0x276a53fc3b708a1))) (q (q (w 0x157c2f74a8b8312 0x2a8e0c180929543 0x2a8a552c2fb0459 0x15b42fa4aa3831a) (w 0x6ec27445f5892e 0x2aa628a84ea954f 0x189a555c0bb0569 0x16242814aad8ce2)) (q (w 0x18443598046955f 0x1ace2c3891c8c23 0x207a47cc4d511f1 0x15844fe481f856e) (w 0x2ac6194831093fb 0xe124c3c411130d 0x1ea2559c08f0122 0x3ea55ac823065a)))) (q (q (q (w 0x24ba07dc04508c2 0x27ec4b8492f90ae 0x224fdc29f0bbe 0x1e6c1f84ab7804e) (w 0x2ae62c285088f37 0x164a0b3c16701d5 0x5943044abb8a86 0x2af6049893d072a)) (q (w 0x2afe21184210c09 0x2b061bc858d0c0d 0x1fc2561c36b071d 0x1992562c5bb0b72) (w 0x11bc4d24ac78692 0x76c1194ac98a6e 0x59e0b382e29597 0x8c2566c1d30465))) (q (q (w 0xb92567c22d0036 0x1812568c0310066 0xd343e54ad3895a 0x23d427b4ad58f2a) (w 0x2b5e2e383b701c2 0x13dc22b857b1171 0xe3c1bc8aa29173 0x19b43314ad9872e)) (q (w 0xedc56dc4550cc7 0x22a427b4add81c2 0x168455d859e95bf 0x101c054843c95c3) (w 0x224a054c59b0b3e 0xf2a571c39f0742 0x134c3934ae58852 0x143450847278a1a)))))) (q (q (q (q (q (w 0xd4424b85f29423 0xcf40b381ea892f 0x2b9e1b582e082cf 0x59a1dcc0350771) (w 0x1464283416786d6 0xe3c2ba89d68a33 0x8b40e288fc95d3 0x74c0254aeb959e)) (q (w 0x146610585188097 0x76e0e481db11f9 0xac615885a90575 0x187a15dc45b10c5) (w 0x3ec07c8015015a 0x49a00ac04508c2 0xc6405584130286 0x9c00d826704d2))) (q (q (w 0x1434270406d80da 0x216c1f840fb89a6 0x104e2888a9e84cf 0x16f41d081c309c9) (w 0x14407681128387 0xfc31a45a9810e 0x7dc20946358086 0x2a7e37785e88827)) (q (w 0xad415980c30cb1 0x38422e89728cb3 0x15962b285ee95db 0x257a052c0a500b5) (w 0x1a84324495f9116 0x1cc35f4aef92fe 0xef2578c34102aa 0xd429243bd806a)))) (q (q (q (w 0x2bce42b83f08a4b 0x28fa57ac7d307e1 0x159c5544a3f8ade 0x281e2b78a069553) (w 0x282a1d3c569074d 0x16e45124a0b8556 0xeee01a83ba944b 0x148252fc53114bd)) (q (w 0x1c47045218b7a 0x27e0be809e91c3 0x18420bec34d1529 0xbbc57446118732) (w 0x2ba62e28a4c952b 0x29ca251c4190945 0xac5364a738b8e 0x1f9601687e494db))) (q (q (w 0x2a624fbc41913ed 0x117c56b4a99869a 0x2b8e1cc8ae295af 0x2a6a534c29d14d1) (w 0x2afc55e4a9b8a22 0x265e2de8996957b 0x2352514c5bd1451 0x14408548d5800e)) (q (w 0x16142a44af7860a 0x291257cc2490ac2 0x13ea57dc5710ac2 0x171c0fb89971456) (w 0x1a843794afd89a6 0x2bf62878afc95ff 0x18a43348a9b09c9 0xb5c34c869d0dd6))))) (q (q (q (q (w 0x134c14e85c703ee 0x1c7254dc1bb0b7a 0x6bc30b471d8a26 0x119453b4b018372) (w 0x174e29885d29607 0x17d4582c55f143d 0x15b458245f58bde 0x2c1e0b48128960b)) (q (w 0x2c262b88561143d 0x9ba585c545062d 0x8a42cd4b0d8486 0x254c45a85e8961f) (w 0x287a4a9c5df0b76 0x12544074b118926 0x13b62ae84ec9627 0xcc42aa81bf12a5))) (q (q (w 0x2c56285859a92a7 0x2c5e3068ac11021 0x245c126c24d062d 0x20442c38ad29633) (w 0x123c40380870c1a 0x27c2569cb131622 0x1d1c4018811127a 0x2c444038ad30c1a)) (q (w 0x297a569cb13091e 0x11ca4cec99d0612 0xc1c1cb44738612 0x2c4e02287fe9623) (w 0x1c1a126c36d0499 0x10407c4707810a 0x157c2f9417f82fe 0x2c760b483929637)))) (q (q (q (w 0x4a258fcad302a2 0x24c56981511632 0x2c7c50f88030e8e 0x2c7e149859c9633) (w 0x2b4c0a88b1d0251 0x24c12586d8963b 0x200c58e8917024a 0x55403a81510e8e)) (q (w 0x201a03acb1915a6 0x2c142f9424b8c1a 0x200c48b83928be7 0x147c1854b198e8e) (w 0x168458f85930a36 0xfb420884090b3a 0xc4408b815300f6 0xa7c459868b0d46))) (q (q (w 0x34406380cf0fc6 0xd5c03a80b515a6 0x24f440885e1072e 0xcac40187470726) (w 0x1d658c87fb0f96 0x2b4c03a85f3101d 0x142c4ad880a80eb 0xfb62ce85a10b12)) (q (w 0x4844b38ae30ffd 0xfe426988e31016 0x167c28584e909c2 0x11dc1f685790a86) (w 0x1ff426e855512a6 0x16ec3e588010e8a 0x161c2ce4121901e 0x4821f6ca1f0aba))))))) (q (q (q (q (q (q (w 0x28c1f68809037e 0x8e408b815300e2 0xc3c188823b046e 0x1a2c34886a3113a) (w 0x29ec1ab829f1166 0x2b4c4f083930ff6 0xcc405a8075012a 0x28e2fa880f0f96)) (q (w 0x201c406846509a1 0x10ec12541218c1a 0x48603a8ad30242 0x203c3f180a31022) (w 0x287a051c0d10bea 0x1c4090880f1636 0x1d456980a302aa 0xcac0df89fa80e3))) (q (q (w 0x20444f081288243 0x21c051815100e2 0x2032038cad300ea 0x287a03ac07114ca) (w 0xd5c53340a38a92 0x1a8c0a981170622 0xa4c051424b8d16 0x119426581710126)) (q (w 0x8d43a388030a96 0x1a8c1c98357061e 0xa7c05a88b30d16 0x142440540a3864e) (w 0xa4c50788091452 0xeec0b88093051e 0x1d1c40184650996 0x1ebc30688070146)))) (q (q (q (w 0x1dc348889d1622 0x1d1c1c9893d1022 0x2d4459824b00de 0x1d43f1829f064e) (w 0x24c440787fb14f6 0x2034401807115a6 0x1ebc0dd88088147 0x20341598b11141e)) (q (w 0x24c3538293111a 0xe4c1ab81690622 0x5540a8806f022e 0x16ec14f83270146) (w 0x1fec53d80750fc6 0x24c440787471006 0xc5203acad300e2 0x245c03781531612))) (q (q (w 0x1c456987471006 0x1c60388a6700ea 0x166a03acb17101d 0x1ea051c59f080e) (w 0x17c403a424b8046 0xf3421e4075900e 0x13cc2d085cd0806 0x2b4c03a43cd8a4e)) (q (w 0x63c40187471546 0x1834407407180e2 0xfb61b6831a80eb 0x1026309866f0401) (w 0x432208c68d0561 0x30c15045f380b6 0x254e2488a1e8beb 0x268238dc35d0e35))))) (q (q (q (q (w 0x10342f8495b8086 0x2bfc4bd49a18bde 0x18343e24a0f853a 0x9d42b886f894f7) (w 0x1c03789168df3 0x9141a086f895a7 0xa744bf46f995a6 0xd0437c865a95a7)) (q (w 0x2bfe3758a288df3 0x1fb2573c2f315cd 0x1a3407a4b098b82 0xb9c07e82e0962f) (w 0x16bc16840fd841e 0x6ec3f942d185b2 0x15c413a42d990e6 0x15d448b838e85cf))) (q (q (w 0x181442d45758676 0x28a258cc4230842 0x167a58dc1bb12ae 0x2c7620e84230a66) (w 0xc3c58fc6870d31 0x42424c844e9643 0xe5c5458195020a 0x8b429a83b300b2)) (q (w 0x41604583eb0456 0x1ee4082830710ad 0x152c14f83271636 0x41642c884f0b72) (w 0x1fac16182ff10ad 0x9ac517856b020a 0x94c00281a5034e 0xfbc211881504aa)))) (q (q (q (w 0x1402082c41f0122 0x108c42b81098a36 0x215a12ac853083e 0xb5a591cac305e6) (w 0x27b2592c2a901b2 0xb0a593c4210846 0x28a43f58b2985fe 0x13ec1db88489657)) (q (w 0x2cac37486f5165b 0x7dc42b8531106e 0x142c42784d30f72 0x14cc42b4b2b8b8e) (w 0x2c8c4018b2b165f 0x152c134856b04d6 0x9a64e5810504aa 0x2122135c52b1395))) (q (q (w 0x200c41b877f0826 0x2b9c293899d08e6 0x1ee43068857109a 0x107c593885b04d6) (w 0x9a42bc83ef0512 0xfac42c810504aa 0x7dc596410587de 0x1ba437a8ae71006)) (q (w 0x229c382425589a6 0x28a445586e90bf6 0x7dc59487eb0b7a 0x216c2df8ae71006) (w 0x215c211842113da 0x107c2118a2f067a 0x1ee4597859e84d3 0x94414481a504d2)))))) (q (q (q (q (q (w 0x15bc503889b04a6 0xfbc20e8423020a 0x2a92082c54b0122 0xb5a128c52b03b2) (w 0x2c7442b40ad815a 0x2c0c40142538f72 0x28a437986950a42 0x9a41a387ea84d3)) (q (w 0x21342cf851b10a6 0xc8420e84230c1a 0x9ae57d854b1632 0x9a6134860d1099) (w 0x1ec40c785cb099d 0x200a144c41d0842 0x1bfc209838f05e6 0x21344c988490efe))) (q (q (w 0xccc40f879b0512 0x14c441b8269064e 0x10741f584230b3e 0x200a134cb1907de) (w 0x34442486650826 0x12c44c9877f0332 0x2132045c08f0116 0x14c441b808b08ca)) (q (w 0x299417f859f0ba2 0x9a43f5841d0846 0x9a60dd82208117 0x214a045c54b0115) (w 0x2bec135808b0212 0x94c20f84230ade 0xc740a287188117 0x28a2084c34b0be2)))) (q (q (q (w 0x2acc08487eb141e 0x146c429808f06ae 0x28a20a2c803157e 0x4242e387eb04aa) (w 0x20dc429850b011e 0x24410c88030a62 0xe3a048c21d0a36 0x2c6a084c34b05fe)) (q (w 0x4243f585bd0646 0x5140488815054a 0x146c42987d31006 0x178414f86308123) (w 0xc7c1a281268213 0x207c1b5808f062e 0x16f451486e90212 0x214c2df84d30fd6))) (q (q (w 0xb9407f80ea828b 0xb1401281e70346 0x137410e808f142e 0x5141a582ed0ba2) (w 0x146c55f885b0122 0x137404585791396 0x4142a583ef07d6 0x149c518408b84a6)) (q (w 0x2462938988811f 0x22c42785270b3d 0x22e42b841d0846 0x17ba07fc0d1158d) (w 0xa9438d4105867a 0x1074211859c828b 0x7dc168408b8116 0xa431986268433))))) (q (q (q (q (w 0x94e0da82b08053 0x26b202bc01d00ad 0x1a344cb425582f6 0x68c510426b81ee) (w 0xc7e55682008513 0x49a1a2c5f50561 0x1f9416b43eb8256 0x2e4060861e87df)) (q (w 0x107e17782e0883b 0x21ea210c3070a5d 0x12443cd44238a66 0x124c5224473892a) (w 0x28c2239c4730f4e 0x1752297c8050a36 0x14bc430456f8a62 0x218c2e085c30b7e))) (q (q (w 0x29c118452f8b82 0x17ee2488af28beb 0x207a00ec01d0765 0x22c1f84633864a) (w 0x1bfe29789b28d1b 0xdc404589ef07e1 0xbcc2f789a10dfe 0x17243ea471b8642)) (q (w 0x207c4a583230eff 0x1c6e17989050e36 0xebe06783af089d 0xebe1d784650959) (w 0x29142e3858f10f9 0x172436547b1901e 0x9d236cc6d90f73 0xfc4039824913de)))) (q (q (q (w 0xfc6045865b0db2 0x1e6c2e3858f0f45 0x1ec419983f10f2a 0x21921f8c6070642) (w 0x1e723cdc80f0b92 0x1bfa3d8c7950b92 0xdc44d943f187e2 0x1c6c29783f10fa7)) (q (w 0x940aa43f185e6 0x1fae03b826f13ea 0xeba401c2f30dfd 0xebe18d89f5024a) (w 0xebc1218aa313c5 0x22c304865b0db2 0xc3dc8746875f 0xccc3d8865b075e))) (q (q (w 0x1c6c19088030f36 0x14bc3e983f105e6 0xc9c3cd43af85e6 0xbcc38d83af103e) (w 0x1f841988884875f 0xcc43bf87ca87e3 0x1c6c17983af0f36 0x21fc2e28866875f)) (q (w 0x24e04580928db3 0x24da38dc08b122d 0x22c49e477f8116 0xe0604583808f37) (w 0x25823d8c08b13ad 0x22c55147b98116 0x20560458a988fa7 0x1be241bc08b1529))))))))) (q (q (q (q (q (q (q (q (w 0x22c56c46f98116 0x2136045894c9093 0x1c8a045c08b0ae9 0xeb4346457588ca) (w 0x1ffc2e48838875b 0x273c4f587aa909f 0x21f42e2886490a7 0x21662e2880490af)) (q (w 0x1f6a42dc4910d19 0x13aa455c7d50b8a 0x172443049058892 0x171c42c49179016) (w 0x217c2e2887290b3 0x24f62e2885c926f 0x17143dd494b90d6 0x143c41f494d8f82))) (q (q (w 0x14343e049618a26 0x217a4b0c9610f6a 0x21824c4c8090b92 0x20e24d6c83f08be) (w 0x272e41f89b38b8a 0x275e3ce85c50f45 0x1eba427c2f3109d 0x278e3dd82f30b92)) (q (w 0x26224f5c2f3100d 0x216448b498985e6 0x1c8c48bc2f310b3 0x245c234896893db) (w 0x18a425a822092d3 0x168c2d782b30d22 0x25a44c485130376 0x278c1d78803008a)))) (q (q (q (w 0x172c23483b9109e 0xebe18389ed122e 0x3e225ac1a30425 0x13fc303480382b6) (w 0xebc45f44ff85c2 0x245e2af8a06909f 0x252e4278a831295 0x12b2319c1670c65)) (q (w 0xdc41c886090306 0x207c0b3885892d3 0x3bc46e89d7064a 0x26264278321075e) (w 0x204440ac8151469 0xfc419985c70f52 0xc843b5888510fe 0x207c4b489d68ed7))) (q (q (w 0xc8442b83270666 0xebc29789890ed6 0x272a3b5c84f0962 0xebc2e8896988d2) (w 0x168c12a4989909e 0x25044eb42558b5e 0x11644a6804504aa 0x1dac42783af0ba2)) (q (w 0x26261d788a51312 0x22745128975126d 0xd3445588c90d22 0x11412a89d71526) (w 0x142c2d685af0b46 0x1dac4b484590b9e 0x262442b83af0ba2 0x213c42c852f0db2))))) (q (q (q (q (w 0x954452894c84ab 0xebc4a583af109e 0x15b4217859884ab 0x168e2e28862875f) (w 0x24bc44845ad90f6 0x1dae1078a208b5f 0x21ea427c45f10c5 0x20341bb85c51252)) (q (w 0x14bc44188630b92 0x161c346425584aa 0x20342e488628a5f 0x13be1d684ee90af) (w 0x20da49bc56309e1 0xc9c40b494b86a2 0x2d4227481790ca 0x14242928502929b))) (q (q (w 0x1e342e087808a4b 0x1e342df878692d3 0x16fc2e088609313 0x9544b446d98db2) (w 0x170443249cb85f2 0x272c51b888293af 0x1e342e187749397 0x272e4e586fe93c7)) (q (w 0x1e1a024c0490229 0x1dfa4f6c7810b8a 0x21b21c0cad10702 0x252447e45af8b5e) (w 0xbd41c0404b8096 0x31606288fc8703 0x25263ba85c90f01 0x17ba4f7c5170a0d)))) (q (q (q (w 0x157457943438686 0x158457949f58ad2 0x166a503c7dd0ae2 0x275c4424a0f8a3e) (w 0x1bfc17c896893af 0x170c40746ff84aa 0x13fc2e74969910a 0x1bfc4a482f306ee)) (q (w 0x9544f6899304aa 0x61404942559326 0x83c17044ff8322 0x25744e546ff91fa) (w 0x259a42bc25510ae 0x215c2d649498872 0xb418f425584aa 0xddc4b78380863f))) (q (q (w 0x95458487f88703 0x71c0eb88fc8b5b 0x73c0f188fc90af 0x32606488fc92bb) (w 0xd1658083450565 0x1e924b3c55f0d19 0x15b44b349cb88da 0x184c33781fc93db)) (q (w 0x71c0eb86e683fb 0x28be32386a6942f 0x2892294c5290751 0x2aaa51ac4d30a1e) (w 0x1a321a2c3450546 0x14a41d38a378aba 0x116c1db88f4874f 0x116c22845298e4e)))))) (q (q (q (q (q (w 0x18fc2db48f5876e 0x18fe06588fc8b6f 0xac21a1c84d0685 0x7cc207484d837e) (w 0x29162af8a38881f 0x141c28081a314c1 0x2996288884094c3 0x1c9a011c0230765)) (q (w 0x78c36343b383ee 0x7dc0a24a93839e 0x28160fb8a04952b 0x2202093c169024d) (w 0x14b41d441698b76 0xc5c093831c8753 0x2a662de8aa6824f 0x138e27185a709d1))) (q (q (w 0x1f921dec4f50779 0xff427144e98086 0xa0427c43f987f2 0x2a8e2b585a087fb) (w 0x1af2553c2a5103d 0x2aae3d581dd0396 0x7440e381d70e81 0x215c3e141d19556)) (q (w 0x1d0628887c283af 0x2aae0ee81cb11f9 0x284637a89111421 0x289a556c92f0bdd) (w 0x1940e0803d002e 0x16842af8592802f 0x744161403d8b3e 0x74602282228383)))) (q (q (q (w 0x7fe187819f03fd 0x1fb2111c1dd1355 0x128c22949ab8826 0x11bc1dd8a5e8947) (w 0x26864d089668777 0x15cc57a4a278bde 0x1b444de8a108ae7 0x1cc47e4a11876e)) (q (w 0x45c18c4a5f82aa 0xad615182b49567 0x1c12011c40b0045 0x954384440b84aa) (w 0x1c260c88af68e0b 0x1c9a4cecac91339 0x144454d47278b8a 0xece2e483b29537))) (q (q (w 0x1c52502c50f1409 0x954472471584aa 0x27ee19589fa91cb 0x2a1a55fc6f915e1) (w 0x16f458d4a878b8a 0x14a62e28528958f 0x23d21cdc39b11f1 0xe8400b48f58b8a)) (q (w 0x23e62e48aee802f 0x1b200ac3990029 0x171c502406d810e 0x5e05e8016940b) (w 0xa942f081ff0289 0x7fe0628a5e817b 0x3aa52fc92f0bd9 0x33c36e416382c6))))) (q (q (q (q (w 0x12606580489593 0x2b66290871313d1 0x226a274c03f09d1 0x32c227489b8abe) (w 0x83416f40cb8762 0x2bc606588fc95df 0x2172277c4ed09dd 0x1b1a57ac46108be)) (q (w 0x33c3734af781a6 0x2c262b885a095f7 0x1c5258cc0cf02a9 0x3845264b1b817e) (w 0x145c5308440963b 0x201c209886a94c3 0x20e2591c83b10ba 0x2bd441d8af508ba))) (q (q (w 0x2c9e06986e695eb 0x247a595c56909d5 0x10aa396c81f0e5a 0x1b22316c62d0d9a) (w 0x23f22a8c5590aa2 0x2654158455981a6 0x237c21f89648d9b 0x22464f68890932b)) (q (w 0x1e8a596c0bf0d99 0x2cbe3ce87950826 0x149c55489630759 0x29f653e868a9663) (w 0xf62296c52d1255 0xf6601b86eb142a 0x23414780eb1351 0x4f2495c2ed1442)))) (q (q (q (w 0x1b6c2284a15812e 0x2cd61da83d69667 0x266259bc0e110c5 0xb4c16a81fb03f2) (w 0x2cee00186dc9673 0x185c15081b312e1 0xa7c54088b28367 0xaac11c89588543)) (q (w 0xe6e1cd84e4967b 0x2cfe43188ad0f75 0x1d46414875111c5 0x1d42414c0e1162d) (w 0x10cc5844751908e 0x2c260f88a0a8867 0x15843ee41ad835a 0xbac39f4b4195e6))) (q (q (w 0x29c4509473f95a2 0x24ac10a4a1392f6 0xa862ef82a0842b 0xa1a495c5c91639) (w 0xa7c3fd4287846e 0xffc2f447fb853a 0x10e436243ff827a 0x29c620987e68d8b)) (q (w 0x2392568c65101f1 0x20a444c48e581c2 0x126c2bd8ad69053 0x2d0e0df80fa963b) (w 0x245c2f64b458aaa 0x2d1e249868c922f 0x2c763038b1d0c11 0x1a7c334866d1171))))))) (q (q (q (q (q (q (w 0xeb459548b98d3a 0x297e2fd8a5e9657 0x2d26269850d1639 0x226258ec4d31639) (w 0x16f443b4b17962e 0x15a42d04b4b8b76 0x106c3838580969b 0x55e0ab88028837)) (q (w 0xb82383c1bb0449 0x57438242e185d2 0x764295823282bb 0x200e37784e283b3) (w 0x874175873f124d 0x2a8e2958aa28e7f 0x982512c5131449 0x18c4518237052e))) (q (q (w 0x17a439486610d0a 0xca42dc85550bbe 0x228e0bd848504c3 0x9a2150c4d30541) (w 0x8545104b4f8136 0x90c1f6421585da 0x9d21f6c3410fa6 0xc8c1594b518492)) (q (w 0x25c25a9c29f037e 0x6d414e81f70cf2 0x2d5624f84568cf3 0x167a5abc6f90ee1) (w 0x19342f44b598872 0x2d6e2ef82a50c9b 0x246e2de891b0571 0xe7c04e82830c59)))) (q (q (q (w 0x3dc1e383c901be 0x1954335862909ee 0x1a2c34986910dea 0x143426986cd0562) (w 0x117c02281bb04aa 0xf042724b5d876e 0x16f42698afd12ee 0x227431485130376)) (q (w 0x1c5257ec9970d22 0x10e45704b5f86ba 0x2b7c5144b618112 0x2b7e12a84d30a1e) (w 0xd8c07184db0c69 0xb5c27d897706ca 0x229c37a862912f6 0x954159868b0d22))) (q (q (w 0xedc28881f7053a 0x192435082d686c7 0x74628881d08c6b 0xfbe1528a4707dd) (w 0x882324c5bd1181 0x230628887271362 0x247a576c0bf15d9 0x18525b1cb530e26)) (q (w 0x177c31846158942 0x134c0fb863496cb 0x2d9e0fa84fc8c6b 0x1e824dec9bd05c9) (w 0x150c2844b699282 0x17942f785f108e6 0x1e445b182b688e7 0x384239834f067a))))) (q (q (q (q (w 0x2da42de89410f3a 0x5c42574473817e 0x2c6e0708b1a96c7 0x39a5b5c7fb0565) (w 0x39e16b82d302b6 0x6fc1978a7d0571 0x22a407d42d38b7a 0x19b447a48a98e4e)) (q (w 0x2db624f8a7d8d3e 0x289454fc555153d 0xedc12a82d296df 0x6441cb4b71853e) (w 0x284e1db8a1296e7 0x256408d811d0ead 0x18023abc5e10622 0x64438d46d58daa))) (q (q (w 0x28d25bac397071e 0x42254fc5b9153e 0x2e415a410984aa 0x1bac39085b0856b) (w 0x2dde0bd8b2c8b63 0x1b1c58cc0731631 0x20740c7848f0df2 0xccc19387db0f46)) (q (w 0x2de643e83210662 0x2dee0ee81cb0d8d 0x2b8c24e811f08f5 0x98437680b709c6) (w 0x135c26a871f0e4a 0x15540db8b6f0bd2 0x21cc28588610b72 0x174c4ba8a31107e)))) (q (q (q (w 0x177c428882d0eba 0x986176817b090a 0x1f6c13088b10f0d 0xd241a3881d0f46) (w 0xc8417687c1066e 0xd2c17688a510fa 0x11ee541886a84c3 0x1b1a130c2ed04c2)) (q (w 0xb1401280cd0512 0x98617682610586 0x21aa24ec9ed0bd9 0x6dc4514a839122) (w 0x986130887a9147 0x2a4e4398a930585 0x190a5bec0d30581 0x3d4506874d09ae))) (q (q (w 0x190e394862f0e4a 0x135c0f782390c89 0xd6408d831089af 0x2dc30986170c72) (w 0x1a8c45385ab0c86 0x1f922d5c71f09ae 0x26443c34643816e 0x20741b8887e8e9b)) (q (w 0xb024c8c5df0bb2 0xb065bd89c515ee 0x16c42d5865114dd 0x6dc3d184850bd2) (w 0xe5c3e081730fa6 0x20b43af875d0846 0x142c2aa85b910a2 0x116404a832b054a)))))) (q (q (q (q (q (w 0x29d42e7879b103a 0x183443f837106f2 0x984405875f1322 0x1f6c43d874d071e) (w 0x289c43e42c18582 0x21ec23d82c10847 0x29bc32142c19526 0xb5c52388a302fe)) (q (w 0x1ca445384d70c5e 0x15540db85e90e3e 0x5ec2ef82a50b72 0x25d443944d7890a) (w 0x2164070845d09ae 0x2144416875d10c2 0x11ec40588a50f82 0xd243d1832104c2))) (q (q (w 0xd2c43e83470fb6 0x21ec1608337103a 0x1e1c458887a84c3 0x264c43d426184c2) (w 0x3740ba80f48583 0x11ee070886081eb 0x21ea26bc34b144d 0x21f2130c26105fe)) (q (w 0x11459645ab928e 0x240443e464388c2 0x269c0da85bb0fb6 0x9843f984610c86) (w 0x1e1c022817b017e 0x28c4405829d0e16 0x21ec13087f30a4e 0x1f04210887a8e53)))) (q (q (q (w 0x14b441f47298e52 0x1ca6439887b0e52 0xf323a6c29f0625 0x1f6c2b5834d11a2) (w 0x6ac21087c11192 0x286443e85bb0566 0x149c518880b053a 0x1f921e6c2610fe6)) (q (w 0x3dc16b80c10172 0x186c14e825502fe 0x1f04022847b88f6 0x20b441f842108c2) (w 0x1e1c13087f310a2 0x14b42938a311016 0x1a2c34988a70caa 0x21cc258887b079a))) (q (q (w 0x1c2a1e6c7290f46 0x21cc1e6887b0a4e 0x9dc0f086c6879b 0x1b1a0f0c56b0df2) (w 0x207437c81e100e6 0xcc419387a30fb6 0xc8413087f30666 0x1e8c192881c83c3)) (q (w 0x21f42b38a19020a 0x78613087f303c2 0xf32363c04d1595 0x1b120f0c87303c2) (w 0x22429a859f1576 0x230c43d43cd8872 0xa34051868c8d8b 0x2dd2146c317049a))))) (q (q (q (q (w 0x2a3c43d4729860a 0x21f41a187da90b3 0x6ec3218333065e 0x1fcc0f086c50f82) (w 0x1634054487384c2 0x1e1c18484ff0a72 0x5cc42c883f10e6 0x1d7c1b8838f0726)) (q (w 0x1b140f084dd0962 0x183421148738f46 0x20fa211c87310fe 0x18944644873951e) (w 0x21644b085b38b66 0x1b143e081bb0b7a 0x155424282610fe6 0x264c3c3485983c2))) (q (q (w 0x21f442c87da9147 0x108c190833d0672 0x18342d544238f46 0x6242d5c9e110fe) (w 0x14c457048598846 0xe4c4f0836b0616 0x2240c68439072e 0xc2a21cc33b04c2)) (q (w 0xe4413081eb151e 0x1c6c04981250fa6 0x1d7c36288590872 0xa320f5c4230676) (w 0xcec0f5887b0a62 0x108c42c84390e36 0x1a320f5c75f0d8a 0xfb4121814105ce)))) (q (q (q (w 0x1944445899b0fb6 0x202c43080e101f2 0x21f4126887b05e6 0x1e1c2308045128e) (w 0x6ec0b981890fa6 0xcec13087f303c2 0x1b143e081eb107e 0x16ac3af84230116)) (q (w 0x543c341eb8846 0xe7c23f86c91326 0x2a640d885e9096e 0x20b43ae855514aa) (w 0x9843f985bd10a2 0x78436287c10a26 0x5f423d880a802b 0x9843f98851105a))) (q (q (w 0x1a2c45386c50f82 0x5f63c386930caa 0x1140be860d10fd 0x543ed878708c2) (w 0x1a4444e888d0e4a 0x16f415986930caa 0x1b143e081bb053e 0x1fcc19385df03c2)) (q (w 0xc241cb417d84c2 0x1f6c1a6817d0312 0x1a4c32a85df002a 0x22343928691113a) (w 0xa7c2de83270566 0x1f040dd81eb103a 0x9843f981e10d8a 0x21ec4a0887d10e6)))))))) (q (q (q (q (q (q (q (w 0x195454288a2802b 0xc942de82b30d26 0x207414f80150f46 0x1b143e081bb03d6) (w 0x21ec13087f303c2 0x2184576880a82fb 0x14c449a8a310f0e 0x195443d817d107e)) (q (w 0xc942de82b30d26 0x207414f80150f46 0x1b143e081bb03d6 0x5613087f303c2) (w 0x5f614f83270565 0x20520f0c33d0be1 0x4fc1f641eb85e6 0x13fc0818912827f))) (q (q (w 0x9361218a788207 0x1592146c1d31619 0x2641e442e7869e 0x112422681148847) (w 0x11ee00a8a828873 0x26b41598a8d08a5 0xf3c24d829d01c2 0x2c0c26884cb1016)) (q (w 0x21f42dd8255031e 0x1734430844f08f6 0x2fc3d1848f08ca 0x1fcc05a801510d6) (w 0xb621e7c78704c2 0x21ac23283cf11be 0x270216cc261002a 0x1a4c32a8861135a)))) (q (q (q (w 0x202c41f8899008a 0x544358b030776 0x11ec43e85bb0f0e 0xb6410e82610fe6) (w 0x21ac13087f316f2 0x1f0200ac47b002a 0x5643d80151186 0xc62130c2930b25)) (q (w 0x16ca16cc60911ce 0x521ddc5550b76 0x16ec3fa40158582 0xc417982e48583) (w 0xb963a387630066 0x3e21e7c04513fd 0x14ac2d04135826a 0x12de2af85ec88f7))) (q (q (w 0xcc01783070461 0x1d4a2b2c7630a66 0xb940038b3b0826 0x16ce4f387628b57) (w 0x1d8c01a803313dd 0x1d1e46d80148d8b 0x5228dc51b0029 0x222400a45158a2a)) (q (w 0x85e27a82168ea7 0x522c9c4f50b25 0x140400a45898b12 0x141e28380148a03) (w 0x52281c5030029 0x142400a45058a0a 0x86e27a821a8a13 0x52357c4f50d5d))))) (q (q (q (q (w 0x13d429c451d8a3a 0x147e28f80148a73 0x5228bc5170029 0x161400a420b8416) (w 0x163e2c780148b0b 0x522c8c5910029 0x83c00a458b8b16 0x8161028014841f)) (q (w 0x52104c2090029 0x23bc00a42118422 0x1d7e4dd80148ebb 0x52391c7230029) (w 0x1ee400a46898d12 0x1e8e53180148f0f 0x523dcca9d0029 0x2aa400a45238a46))) (q (q (w 0x1f6e49480148f83 0x52221c4430029 0xeac00a47f3930a 0x202e55c80148757) (w 0x5240acaf90029 0x149400a40fd81fa 0x1bfe37f80148a4b 0x2622355c6ab0029)) (q (w 0x13d436c481d89ea 0x20b650780148db3 0x22aa41fc9490029 0x13d44b0485189ea) (w 0x21864c5801490b3 0x523b5c76b0029 0x146400a486b917e 0x15d62ba80148a33)))) (q (q (q (w 0x5201ec4f50079 0x2cc400a487392c6 0x21f6530801490f7 0x2c8a43fc4f5165d) (w 0x2abc00a488989ea 0x85627a82149147 0x2d82239c4730029 0x13d41e648ab89ea)) (q (w 0x98627a8260879b 0x563ad86c50029 0x1af417284130ae9 0xc401785830dba) (w 0xd43b1899d0d62 0xc36580070006 0x1b2a017c5b3000e 0xc01786e708b6))) (q (q (w 0x264c36e4031800e 0x1afc3dc841309eb 0x1af41728763006a 0x15d600380030d96) (w 0xc017860d0dcd 0x9aa017c575000e 0x21ac17f874308e6 0x104c070887b002a)) (q (w 0xb9401a8033008a 0xc436587630d7a 0x1c001802f0dc6 0x1c001876309ea) (w 0x1ee44c985aa802b 0x1d8c01a80150d7e 0x5600380030d7a 0x1d8c00a8a8f0d61)))))) (q (q (q (q (q (w 0xe2b28003000e 0xccc44c40078012 0x25ca00ac0bf0013 0x1c43ca402f817e) (w 0x90c03680928063 0x50c3f58277062a 0x10142068073024a 0x94a019c0030682)) (q (w 0xca43ab4035865e 0x24e001809280db 0x1dfa0a1c0030e35 0xc3cd42538006) (w 0xc5600187b085cb 0x1f4a1a0c0030f0d 0xc41b44058006 0x13d60018abc88e7))) (q (q (w 0x21222b2c003110d 0xc04545758006 0x13fe00184fe8117 0x23b22c1c003124d) (w 0xc5ba45ab8006 0x1ac60018ab68b67 0x233a1f6c00307d9 0xc39446bd8006)) (q (w 0x7ae00181ea8d8b 0x40a09fc003027d 0xc4a541038006 0x1b2e17e88d88007) (w 0x1b7612286f9024d 0x9a413d809b0051 0xb5c4f4815b12f2 0xa60fb829d04aa)))) (q (q (q (w 0x17841af857f0da9 0x1b562de8b4286bf 0x251c1b8833d05b1 0x150c49f471b90e2) (w 0x1ca62f785f110b6 0x115443483b70e8d 0x1c5434f85bd0cda 0x11a40708ad31076)) (q (w 0x1744403845910ba 0x9541ab838706ee 0x15ec50287da8e87 0x2d2441d47478c0e) (w 0xc1c47b852310ba 0x1e0c40387470f7a 0x20ec5b887da8e8f 0x29dc22c885d08d2))) (q (q (w 0x192434586f50e8e 0x1d0c14f899510d2 0x25043cf80bf0e52 0x1d1e24d87830646) (w 0x1e7c30480bf0e85 0x1e0c4a087290e8e 0x1c6c15b87d70646 0x241c438886f1326)) (q (w 0x27ac4ba471b90de 0x114348862912ee 0x10843de81b5006a 0x2d7442e4729817e) (w 0x1d1e3aa884b0e87 0x21a43a388c30f79 0x1ca605f832f0e52 0xeaa291c3070a45))))) (q (q (q (q (w 0x144c11081ed0a36 0x6fc15886910c52 0x1d7428b89048e8f 0x1143a388690ac6) (w 0x2fc39485230f7a 0x1e7c19789930f06 0x20ec17387d71282 0x2a8419e881e8e53)) (q (w 0xea23a3cad906ba 0x14dc4d243a98ac6 0xea443487470f7a 0x11a42218a77100e) (w 0x1f5c4a0879f065e 0x1ca425b43a985ce 0x38448f43a98752 0x21ac42e89eb096f))) (q (q (w 0x16f45a9868b114e 0x78415b89930f06 0xea442d89310fae 0x197e32f8ac68e53) (w 0x1f5c191829f0e52 0x216c0f082b71262 0x12dc40347298752 0x2d4c34588a705ee)) (q (w 0xadc3c1885d0b7a 0x216c49887d703c2 0x264c39487bd0752 0xea442d896510d2) (w 0xae21d4c86f0e36 0xbc41cb44b7864a 0x1ca61788a028e37 0xe523a3c32f1099)))) (q (q (q (w 0x14418a4757862a 0xdcc27f475b90c2 0x2bea38dc71b071e 0x71437347638df2) (w 0xc94159477f83a6 0x259c2f64787853e 0x6441b982528f37 0xc54129437389fe)) (q (w 0x2cf4036425380a2 0x1f4e2c2859a8f63 0x41241bc51f0abe 0x1522424c33d1342) (w 0x13fc1ca484d8b0a 0xea61d4886c90b7 0x21c63738a1716f9 0x21bc1d484d70fdd))) (q (q (w 0xbfc14481e68753 0xd2c5948719004a 0x1c6618187828513 0xc04437c8890f79) (w 0x237c234897505da 0x145c35e84408603 0x21aa180c8df0602 0x14cc437444185fe)) (q (w 0x110447885d50a62 0x68c593451785fe 0xb0e16282c31442 0x1ba40f686d11379) (w 0x15540db8a351152 0xea42dc83470fae 0xbb416183b7127a 0x21a422c80ef1112))))))) (q (q (q (q (q (q (w 0x1104234883b0602 0x1ef2161c51710ba 0xe3a161c2c3115a 0x177c40f833706e2) (w 0xbe440342ed85fe 0xb0e16187188603 0x63419d8afb02a9 0x1e7c0a1806f0df2)) (q (w 0x145e18289be8883 0x11a443580fb1075 0x16ec29983070baa 0x7b428347198752) (w 0x1141dc826910df 0x146c221883b0a26 0x227438c87bd146a 0x6fc46386910c52))) (q (q (w 0xa741d488690aaa 0x1b0428347198f06 0x25dc42e83b901c2 0x1e0c296883b008a) (w 0x1a4445386290f7a 0x1ef40da83830d16 0xea419885bb04aa 0x1c642938421053a)) (q (w 0x1b0238cc9210d83 0x28d443446c18e16 0x227436085270a36 0x1c643de83830d22) (w 0x21b41d483310b76 0xc5443046c18fae 0x1c6610582ef00a6 0x2bd2430c40513c1)))) (q (q (q (w 0x221e22c85cd0a62 0x2172454ca77100d 0x28d441d86e91422 0x14c42e588690f7a) (w 0x95429385330a36 0x28c443645cb8752 0x21b444388a90b96 0x1b043eb88070f06)) (q (w 0x172c36083008b97 0x172e2dd8b448603 0xd02180c30110d9 0x3342c146c18322) (w 0x14741dc47d785fa 0x22a61528b64910f 0x22fe16383870591 0x71c102851f1549))) (q (q (w 0x1fbc161886c838f 0xb1a180c301040b 0x218416c48c785d2 0xbac16342d99582) (w 0xc041a68a8a90c3 0x23664bf885c919f 0xc9c18786a70d36 0x10141cb82fb0fde)) (q (w 0x233c3c182350516 0x201c15283a90bbe 0xd5c180834d08e6 0x8ac29b80588517) (w 0xe5c202828f045a 0x1cc037886d060e 0xc041a688cf04de 0xa2e180877f0516))))) (q (q (q (q (w 0xa2c1c7830710d9 0x2d1a145c301069a 0x1cc58c826f0492 0x1be41a686e703a6) (w 0xa3437344738602 0xd3420283ed0282 0x206423983010df2 0xce4588428b8516)) (q (w 0xce4362428d8602 0xd5c46c43ed8602 0x226434588a7071e 0xc1c1f68783017e) (w 0xce4403829d10da 0x1e7c19985bb0602 0x2b0a1f6c3a90516 0xfb4180833905de))) (q (q (w 0x1fbc17d887087db 0xfb6180833907da 0x91448c80a10519 0x271c002828b038a) (w 0x21b4180833907da 0x2861a388ae800b 0x1e0c29180bf0541 0x21a4145879f1326)) (q (w 0x9541d48421158a 0x206443682c30fde 0x1d6c3a94005800a 0x81c0808912848b) (w 0x1443ab410189fe 0x7dc57388068517 0xa3600287bd03da 0x1012150c3b910f9)))) (q (q (q (w 0x93658c8183049a 0x21b2111c0d30445 0x1d8c40c43ed951e 0xea419983270f3e) (w 0x1d0c3c144738602 0x2bf4403886d05f2 0x1ef4425875508e6 0xfb441d8869000a)) (q (w 0x1a2a102c205016a 0xa3440c817d1422 0x217457a89eb1182 0x6ec12a83a90b72) (w 0xb2c43482c30fde 0x143de804510da 0xfb417c87831076 0xc24088428d90da))) (q (q (w 0x23043c1803708da 0x2a6c06a885d0826 0x6ec146880703ee 0x81443682c30fde) (w 0x1ef443483ed1076 0x237c4364205800a 0x28c4444428d840a 0x1ef4146846d0f06)) (q (w 0x8144368527000a 0x816102886d0a5a 0x1fcc27581cd0d61 0x814180856b0a2a) (w 0x3dc07089ea851b 0x21740838783008a 0x173c391883b08b2 0x143de851b0886)))))) (q (q (q (q (q (w 0x1a4c32a80b5040a 0x1fbc0dd84730562 0x1ef405a886d0586 0x41e1468869000a) (w 0x21b428d89eb0b9d 0x110458343a9840a 0x29640838a6702a2 0x1e7c5a3830104ae)) (q (w 0x21a422c826b017e 0x143de8045051a 0x21741d480e11076 0x11b43c182c30fde) (w 0x110c39183b910e6 0x41e102886d0a36 0x41c202858b0151 0x38413580bf0f3e))) (q (q (w 0x11b43c180450752 0x1c8c41d845910ba 0xb0c28d84430fde 0x81400287bd10da) (w 0x2cb2002c28d10d2 0x16ca054c1bb0666 0x110c1dc41078672 0x1f7454787d0840b)) (q (w 0xb0e1978648851b 0x26e2180c8910009 0x105c20a80450a22 0x230c3db43a98832) (w 0x264c3be43ed90aa 0x110642a82550752 0x21542208a8f1069 0x21521f6c3ed108e)))) (q (q (q (w 0x11061f68459128a 0x2154458830910a9 0x1df422f884688e7 0xfb4220883508e6) (w 0x14845158a0487db 0x11ce58180048883 0x1c8a29bc3ed0a45 0x146a2b5c46d07da)) (q (w 0x11bc00246e787da 0x1b9e37385ce88df 0xe8a1f6c3ed0885 0x3040f785130f2e) (w 0xb5c1e283c90172 0x18bc350866701ee 0x38422b86db0dae 0x105c20a825508be))) (q (q (w 0x209c1ef874f0832 0x20d40228801053a 0x1df429b87b707da 0x1b9c17988470ad6) (w 0x816102875e878b 0x10121f6c33d0d89 0x1220ac9e11582 0x63c002441788c6)) (q (w 0x10662328004831f 0x12231c48d0009 0x62c002446588ce 0x119e24780048317) (w 0x12216c42d0009 0x10c4002448b8916 0x123625580048863 0x12247c4bd0009))))) (q (q (q (q (w 0x10d400244ab897e 0x10de21b8004886b 0x1225ec4c30009 0x131c002443b8876) (w 0x130e2628004897f 0x12260c4c10009 0x654002447188e2 0x61e0c38004832b)) (q (w 0x120cbc1970009 0x134400241938326 0x131e2648004898b 0x12264c4cb0009) (w 0x133c00244cb899a 0x12b625884ac800b 0x126221ec4b10879 0x12c40cc44998962))) (q (q (w 0x12c629588fa8333 0xe5a266c5bd16a5 0x16ec0be44cf85de 0x13460c889cc82fb) (w 0x2d5228bc5350a2d 0x171453f45378b82 0x1b9e178871a8ad7 0x91216cc37105b1)) (q (w 0xc140804245860a 0x1c6e2e28b328203 0x7f22d8c5b90b61 0x14441e741fd805a) (w 0x1d0e2dc8b6e879f 0xd7a1ddc1b50775 0x171c31a435f8b8a 0x2f61ae80bc8c6b)))) (q (q (q (w 0x1ec23a7c5c71671 0x162c2cf47538652 0x5940cb87558126 0x17c23adc4c7098a) (w 0x1d8e1a5875f88c6 0x16823bfc6d10ad5 0x106453a4783886a 0x1e7e2c2868c8f2f)) (q (w 0x1d423d8c48b0989 0x20c040807f0b8a 0xea41f283e307be 0x1edc4358459108e) (w 0xbfc53a877d106a 0x1fa41818a8f115a 0xf5203fc855078a 0x65c0024081886a))) (q (q (w 0x61c0494083886e 0xb5c50087768607 0x23a41e743a9828a 0xd740fb8766878b) (w 0x65c18a43df854a 0xf9603f899887c7 0x189a26cc07f09b1 0x1fc361462780fe)) (q (w 0x21603f80848d87 0x18f231cc07f0c71 0x1fc310463d80fe 0x1b2603f86c88c43) (w 0xfa2352c07f0d49 0x1fc24443e980fe 0x1d4603f88e28913 0x29223b3c07f1479)))))))))) (q (q (q (q (q (q (w 0x1fc0c0477d80fe 0xd6603f83588303 0xd9a3dbc07f14d9 0x1fc3f2436780fe) (w 0x1f9603f8ae28f7b 0x1d3a274c07f09d1 0x1fc1cd474f80fe 0x18b603f862c8737)) (q (w 0x15423f4c07f1125 0x1fc036455180fe 0xfbe03f83ee80db 0xd8a18fc07f063d) (w 0x1fc014436380fe 0x1fe03f87528053 0x1dd43c0832506c5 0x1dec39c87790eda))) (q (q (w 0x173620c85cc8ea7 0x1fbe2f882e712a5 0x1fce02386b50d85 0x1d52400c1970725) (w 0x2a7a3aac197030e 0xbf408748078bbe 0x12bc0024819819a 0x1af416348278876)) (q (w 0x65c0a14835819a 0xce441dc397071e 0x16ec1998828908f 0x215629a87829097) (w 0x1c6a42ec5df116d 0xf144f448698d2a 0x7ae1a681ea878b 0x12fe21d84bf0ead)))) (q (q (q (w 0x9a23abc89f0b95 0x21b614e825511d6 0x21c619d818f0725 0xf541ed88ab00ad) (w 0x24a1eac43500af 0x23421edc187032e 0x47c3f448898a4e 0x1a8c03f4891823a)) (q (w 0xc540cb84ce9127 0x227e4fb856a899f 0x1c9a2bac3490ae9 0x1d3a455c21f1362) (w 0xcdc16c48b7812a 0x23460a18316919f 0x236617483371585 0x25e23c1c5310f05))) (q (q (w 0x17b246dc41b169e 0x10d41ee48e388c6 0xd5c4f448e78a6a 0x23ae20c872291d3) (w 0x2822476c2551345 0x124c13341bd837a 0xdb412686be91df 0x1be419c8abf080a)) (q (w 0x2ac049424d91de 0x6413b8243080e 0x49435f80250fd6 0x99c37c807702a6) (w 0xce4477824d027e 0xce42b08b50824b 0x1be409286bf00e6 0x4fe3128520824b))))) (q (q (q (q (w 0x1ea2126c61b0f79 0xccc1f88823024a 0xd9a092c5e5064e 0x3d407b8b170132) (w 0x2fc44c86930caa 0xf3a04cc2cf0502 0x3d60db8a351302 0x99e17784cf071d)) (q (w 0x452140c1950729 0x114a167c05508d6 0x103434642cd859a 0x1db45ab8ac887e3) (w 0x10d42cc44078eee 0x133e23889f288d7 0x277a2ccc3390725 0x12bc26546bf86ae))) (q (q (w 0x10d426247bd8876 0x245a477c4170fd7 0x40414548f188c6 0xe52145c2f50456) (w 0x25bc04948f785ea 0x13408580e905ba 0x81c101863f11fa 0xa2c17c810105ea)) (q (w 0x1b659e806c81d3 0x89c028831505bd 0x18fa080c0e905ea 0x13fc080810b122a) (w 0x44c23682f51226 0xbd448984ff0202 0x13140a5801e8203 0x99c299843b0096)))) (q (q (q (w 0x40447b82dd0462 0x7f2025c2f5022a 0x1e942bf82d30546 0x19a406381c309ee) (w 0x1b5c26985290dd6 0x1f7443a850b0da6 0x72449d849f0a6e 0xedc3fa819b038a)) (q (w 0xaec0eb88fd1106 0xb2c10e882f10c6 0x2d408080d505ea 0x91436c80e9004a) (w 0xbd408a87290bae 0xc5447b404b8096 0x12e12983730096 0x25403f410b88da))) (q (q (w 0x207c1ab8315053e 0xc1f683951396 0x1aa437585cb1102 0xbd429b86db0da6) (w 0xedc3b0882f0206 0x119410e81d70fea 0x116443181db10ea 0x12c122810101aa)) (q (w 0x3a40e987dd0016 0xe0444141138216 0x18da089c10b0226 0x207c15180bb023a) (w 0xc1f681fd1396 0x70c27b88810afe 0x1b5c37586690b96 0x127c29b85290da6)))))) (q (w 0x7143ee87291106 0x119408988fd0336 0x76c43a84d30a1a 0x168c0eb83b70fea) (w 0x40c085882f10c6 0x40406a804b08b2 0x3a412282cb043a 0x97))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,139100503220381),(2,999917878492004448),(3,1327236),(4,93091900318792670742028308),(10,93091900318792670742028313),(11,2353017036080757964170407656497157),(14,1026932878649893001),(15,36724304899071363026640867611106287761),(17,125357748953229),(20,28319894875150207070679122471971175489453024133124),(23,84628386437720248095547414),(24,103366307266588),(25,66800715541046731430125701),(26,11363433064927097757716),(30,9372085527707485847655),(35,1459208065542299652),(36,7969822190145161535621),(37,100616656592969),(39,1044945627757355141),(41,905324691513983121),(43,5152306508795421714187181656047719),(44,900803498022609028),(45,900812294115631236),(46,900812294652502148),(49,742796666782169733297973993489),(53,212522434562944746281378621978594027842483066687766532),(54,3501389870579092293152167733091095137983971332),(56,103366308110390),(58,1135007170179113014),(63,427415755685924351888863206407067406483460),(64,8560262138234951729248),(65,999917878022119520),(66,1823983139865886726),(69,12550865053),(71,16711983287),(72,16711983285),(73,11678236816),(76,1405104853148466467373238082183886896894255110),(79,1062181872851422762905601449992),(80,104465752760489),(81,15973810381),(82,900812295256481924),(84,2535551290942718020867769944449032),(86,93696104699460626340290579),(89,15975105562108967944211),(94,52178487109482210287288256334559297576),(98,1116981778567078037),(100,1116992224263086229),(101,1031445275443667077),(115,6288235307460345269194200354848786),(116,100616656683161),(117,10604445847),(118,12215107735),(122,309516143387771241327747211289),(125,107598678076772488548261924),(126,7010586996361904955494),(127,12282405021),(130,16980476091),(131,102816686645401),(132,15237582625815017250869),(144,37782658384515667086123034),(145,14499546182396724600850),(146,1143983582973763637),(147,103366643761308),(154,693274532771876569179268227080),(159,20771378191898561837303293966025039908),(161,12819325072),(162,1396185707433091110),(171,10330573032681254363144),(174,11437409201753074081823),(176,124825059142337090847719446),(177,10805772439),(179,1139513522411462808),(180,138555109056565),(190,1387177408666705956),(191,84628386437713650757320721),(192,29015916919841163728519174),(195,10805829728),(197,88521223381088),(199,10805813344),(201,88520954880096),(202,10805780576),(203,10805715040),(204,5940563246247708852321),(208,130869835760325128897200163),(214,15237474508084322050083),(216,107598678076773038303813667),(217,8052879221495280024446808461721604),(222,89464348029135995418124293),(224,846777897162473512),(225,107598235323386771469148165),(227,99517145047142),(232,89464311009550906924777497),(235,136351589900328),(236,1031425481885687944),(237,136354811158693),(239,125906430894253),(240,16980345019),(242,1026919682631073957),(245,136901479997597),(255,614084757342382404476081512601),(256,10847144912193109418018),(258,140204444549222),(260,96218610196582),(261,100616656707686),(263,100616522457190),(264,100617059360870),(265,819750800968704162),(266,75262384594585546225025127),(267,819747502366670951),(268,11437445230550092947478),(269,819750800901554279),(273,102816485318789),(293,918842637422821517),(294,3122236371975499292792537209709830143224119300),(296,125906229469350),(298,974901),(304,1144045712696664167),(306,591770401612141241859758727209),(307,103366375317600),(308,89464348029142592689324040),(309,2048741264040418498981349084528648),(320,104465953923168),(321,10920972448372451778596),(323,1022571720197425513278413840422),(324,626472923923212985625793069208),(326,11543314476),(333,1819481190579929104),(336,75264081857187507617464422),(339,14499438109751106387972),(344,1387141674136010772),(346,11363716799950764580883),(347,16711630906),(349,136345952133193),(352,136351522463861),(353,11363649242107862163485),(358,846786653651262990049243226163),(359,7416419872882147139732),(360,1396149973036613654),(364,17114300603),(368,104465887043750),(370,17114325136),(371,16980467885),(374,1148554806324863099),(379,16711606441),(380,16711606425),(384,2072672),(385,95668317323360),(394,12819292304),(399,30829600855720030204313616),(416,100615582777446),(417,16980074669),(418,8052879218775196961843489800429574),(428,14610105065593773359110),(431,314467903286725916983684456495),(433,1416255228240521081060069900640596089167446022),(435,38083487868848175575072774),(441,100616656658585),(446,846779546565206189),(449,93091568025197764837482537),(461,484581366410975943123347069784183116185604),(465,1459221259950268420),(466,12913153249393756520478),(467,1876169),(468,767579045015930071129338036262),(469,129208186880102),(470,15705350341),(471,1139541563179376841),(473,108202661339699891323461673),(476,1638599),(477,309516445619311716127276900393),(478,1630311),(482,255037713276640295870957649945),(486,1144024817613283431),(487,89464311009554755215458329),(490,5152306508795163446242857091653728),(492,567629540017501305747884774023191157047305),(493,11678261344),(495,314468205850091591984893730852),(497,105015642693728),(498,163424709612943488351884935172),(500,1824016129241743426),(501,10604470301),(503,421969742433686649593598532539770254524420),(504,15906717917),(508,13134550210374026240036),(510,886400735498763035597200678959),(511,517276387849280121866105240771376858767380),(512,126941195970631135958433804),(514,11678261405),(515,5608481266640972120088),(516,2068969203979851894350259825983492),(517,1396149973036736550),(519,2251609940124593074092594436579367),(520,1265544484197007380),(521,3800421132487614603289),(522,17114292381),(523,14564270176),(524,16711884896),(525,38085258972452033805811718),(526,123615100264523036400721926),(527,104465886945446),(528,16711983273),(529,812120101089506725772310880273),(533,1513262256791060496),(534,114912724066400),(536,14027432032),(537,127557107556497),(538,14027399264),(539,114912455172192),(540,8154348190872022229128),(541,14026940512),(542,941364485729419361),(544,33249260523578037876727849),(545,16711753830),(561,16980353120),(562,14563876960),(563,14832345184),(565,1071986469257158752),(567,136903761928288),(568,119310501748832),(569,16711606368),(573,129757741711529),(580,32040076413534073833144348),(581,14832738400),(582,140202699120736),(583,122610379268192),(587,139104060285085),(588,1135028615823720545),(590,2072796),(593,3813600311999395485091287276325446339843457030),(594,74960337611632823126720664),(595,12913288357382577635358),(596,1765472083938951214),(597,122610378874976),(598,14966571105),(599,17047478430),(600,125907236135081),(602,819750800968704165),(603,762606125225517592552111579156),(606,122609573568608),(607,977396030454030432),(608,122610110832736),(609,121510061940832),(610,990910679237263456),(611,999920078052524128),(612,999920078052130912),(613,999920077515260000),(614,1387164214527172653),(615,60755311598650549368684640),(616,936841641494454412),(619,2072757),(620,31133492715769044853112836),(625,13134568226422339960868),(628,180759195041015678651917811721),(630,129208187396260),(631,15571132580),(634,140200081997968),(639,11678261401),(640,130857454583910),(641,130857454321766),(642,1071984267951915110),(643,127556637737062),(644,130855172620390),(650,15638241382),(651,110512261349529),(652,1031433178601300070),(653,16712015974),(654,15638012006),(655,15637749862),(656,11363649245956488470569),(657,16711491686),(658,130853226463334),(660,255046177048825342514161827862),(662,16711983305),(663,17114718412),(667,103367843486943064869093398),(668,9150634524630863642727),(672,130568490019389275818967082),(680,15053106174029839482925),(684,136351589875861),(690,12148088997),(693,12618036868861905264713),(695,136903694819512),(697,9335119983066949713964),(698,140200082055325),(704,1648386740300103726),(705,101167217844372),(706,16040943718),(708,17114718310),(709,16040452198),(711,140203773485158),(712,140203772993638),(713,1144045712696524903),(716,104466155413664),(724,65288783480757152201777297),(725,125906699329684),(726,17047126135),(727,16980574304),(728,1032479775680835256241600561188),(729,103366643875993),(731,2474746160557239697332207651946531),(741,107599010095646715792498733),(742,16712007776),(745,16711753912),(761,4381495701185263034733794614706308),(762,8560230603689764896913),(765,139104865829085),(776,22972247214591635689095172),(777,14499438098204019703812),(778,132045344773406355543796603069479772012548),(779,14647012050793696116740),(780,3456776133339972999802994985281808532812906500),(781,84628386437721347741392904),(782,128450877253388956818538501),(783,15089733908562725355524),(784,1841997538375368710),(785,15385134061507276718130),(786,765084727195193116863389728804),(787,1783450743219552262),(788,3481897),(789,3514653),(790,29017208385589903601303558),(791,3547417),(792,15237560108917600305202),(793,76471347316686719201746973),(794,302092432234885784307910385686),(796,1765436344710070278),(797,15237235799160585879571),(798,1805968741356404742),(799,136350314733717),(800,103366241058973),(801,1967574488935790530401647559155737),(802,124825206662251983023669283),(803,15532708014096953131058),(804,11363649245956354228269),(806,2535603293493636245479785067151410),(810,3514649),(811,84628386370159656615223316),(812,534975058430475924070153993122502391513094),(813,855787295844180131),(814,3416349),(815,626464154598965399439003762729),(816,3547421),(817,12655015938598263078962),(818,103366375415956),(819,3481929),(820,3481959),(821,3514697),(822,3514711),(824,3252519),(825,3350823),(828,309516445692932055387276156969),(830,3547433),(833,3481901),(834,3547437),(835,3416379),(836,1071967224515027046),(838,1917132),(839,11437512782895236112425),(842,3547445),(843,2547993),(845,3449143),(848,3547447),(849,3383611),(850,1769972933713297474),(852,3547451),(853,140203504681062),(855,100067035111527),(856,13221798050),(857,17114685623),(858,3252549),(861,19275915559573569796012425065751937032),(862,15369412773),(863,12616982561),(864,100616119722086),(865,1783483732595408962),(866,103366643753113),(867,8560320675682312200325),(868,1837526928123854914),(869,16980025497),(870,217895582757038166813528195080),(872,3383639),(874,107598382906348209667743789),(878,103366643785891),(879,139104060407981),(881,138549337817212),(883,12617965721),(885,3416421),(886,3449189),(887,3121509),(890,3383655),(892,102815948365981),(895,9150440845656489754726),(898,1396149973036736534),(899,89464348029142593159110664),(900,761192459732680849),(901,16712007833),(902,13245311748956968730674),(903,8412471988114417819676),(904,55617303037778584380014728),(905,2548021),(906,35061136435335603819823124),(907,12215083159),(908,110513200898150),(909,15938450802129624555590),(910,89464237222574612355031048),(912,3416445),(913,16711876710),(915,13208332683068834390054),(916,140200014774425),(917,3383679),(918,460552082362762192734887796758),(925,314463368523481624088825462792),(927,100617462030484),(928,1116985073611890761),(929,2535603288355037357259617449910313),(931,11363649242107526488084),(932,16711876777),(934,94905178115550792137392154),(935,6287802012729674287392267459231748),(936,262470491963644309505084358662),(937,2230322271339209915892420367058158907954593816),(938,1044949473564606560),(939,93394131715174822989701165),(941,8560280160880468738144),(942,136904567357542),(943,16980082784),(945,16980025440),(947,14462819345579271913478),(949,828762947690102886),(958,51509978324425546537373823031492870148),(959,15237474527328661594185),(961,136905036996704),(963,11363716799401008857117),(971,16711589984),(973,16980345036),(975,16040689766),(977,8560181062994285052006),(984,972891882479943776),(987,215421515808933400127878594564),(988,140204444270694),(990,9371936869334008340576),(992,139103590449254),(1001,129758144561254),(1003,12148088985),(1005,17114316902),(1010,262473817026188621641226010630),(1012,262470491963644302907209203716),(1013,990910678767501408),(1015,1139514072032976950),(1017,32039854976034099578814468),(1021,102266795630643),(1024,104466222293088),(1025,14056905430107817541668),(1027,309516143387856812470385877033),(1029,129205905178726),(1033,12752191521),(1034,129205167038566),(1035,1135009366450610229),(1036,972877036053012630),(1037,2393542227302386202213211216969736),(1038,1143997876222615576),(1039,1523770),(1040,7221300425027028199148617258672164),(1043,9371918854935498858592),(1044,2352977417766858429740411802296340),(1046,130857722781798),(1050,125906430894233),(1051,139103992881254),(1053,103366643875936),(1055,140201222611046),(1059,102816686645344),(1060,2072763),(1061,2535519104199538987096455640195092),(1062,129758144053350),(1063,136345415131161),(1064,94565986787372),(1065,1026915284315185189),(1066,129755862343776),(1067,136351589933221),(1068,900812291498106981),(1069,104465954095257),(1070,309520072655024977047137460244),(1072,824258248953856148),(1076,11400551759997074858054),(1077,16711614566),(1078,257522055577684927996519170056),(1079,127556637212711),(1080,104466155282528),(1081,129208187142246),(1085,1139547610291945574),(1086,75264081857186408105836646),(1087,55011880640527521374502937),(1091,15637995622),(1092,9187509976387728736401),(1093,3416373),(1094,3449141),(1095,16980476085),(1096,2150123604822501335320604474130436),(1097,562167572986615983420359550950047618220036),(1098,11437661434119002185778),(1099,1148539964193185864),(1100,11363716799950899027988),(1101,16980484196),(1102,3481957),(1103,3813571725788089092477206226161504502144958470),(1104,93393799696301145501483044),(1105,140203303157862),(1106,16711614633),(1107,3383607),(1108,124826203092717423957598263),(1109,2109625644956453519954519305535524),(1110,16711590057),(1111,104466222588073),(1112,16711614617),(1113,1387177408666705940),(1114,3121461),(1115,6287906010875685696251216376569860),(1116,51678910642772820878224011584212615190),(1117,17114579127),(1118,136904567005348),(1119,105015508500628),(1120,255046176679795860156679749640),(1121,2039977),(1122,136902620020776),(1123,100617461989524),(1124,93091568025196665124528169),(1125,104464947339417),(1126,101167217803417),(1127,17114292405),(1128,103366643761296),(1129,886400735498763035597200613417),(1130,824258248953847960),(1131,3137847),(1132,12550856885),(1133,1814569014919189589558583652542150172024387849732118265862),(1134,16980082845),(1135,16711983320),(1136,828762948092846232),(1137,16980476000),(1138,217903743338447538825491324948),(1139,7969898771131109802080),(1140,11437841569857290018857),(1141,16710942816),(1142,1396146124611698710),(1143,120959769247840),(1144,16979329068),(1145,16980345013),(1146,12618036870511575359561),(1148,302092432050355297024657997849),(1150,16644325508),(1151,15571067088),(1152,16980418733),(1153,703187724824866011978448142348),(1155,2072749),(1156,14905446618409539559458),(1157,1135009364772757533),(1158,846777897163497635),(1159,574473093789347043043536076932),(1160,101167351906343),(1163,16980344876),(1165,2109620692288900978903601092263956),(1166,17114710199),(1167,1396185707433091094),(1169,11363716797201985601556),(1170,140200082071702),(1173,15237406969484752117785),(1174,846776247359135892),(1175,16980574445),(1177,16711876761),(1179,1139539913710534820),(1180,16711753897),(1181,1044936279962443912),(1184,2072733),(1185,86321864343576),(1186,16711876809),(1190,120960776175637),(1191,2251510887994791519974630409420804),(1192,8560149538896874905736),(1194,1117018063993380901),(1195,13171497719174300844068),(1196,94905362591999278646181930),(1197,812120101421584147896101838865),(1198,136354811256997),(1199,15385327715187983556658),(1202,16980418780),(1204,1144052856032034935),(1205,127558718136453),(1206,102816686710948),(1207,104464947290257),(1208,11363757328498919055396),(1210,16711983288),(1211,89464311009554755215458312),(1212,89464311135655545251635236),(1213,11437445230550093021225),(1214,11363716799401008930857),(1215,11437373172956055093273),(1217,6369149558818104308601549350199346),(1219,125907840041101),(1222,14966800539),(1223,12349341759),(1225,2039961),(1226,16980582629),(1227,11363649243207575085076),(1229,11363757329598632009764),(1231,855785096552505513),(1235,2352977409606350870395089460559880),(1236,1121500773102297238),(1237,54405462240730509887217689),(1239,846776247090708628),(1241,109959149576264),(1242,92369782481033),(1243,16980345037),(1248,84628054391824420939399176),(1249,103367511445551387431854150),(1252,107598678076774687773073444),(1255,1026913077574344741),(1256,2535588435190407518493646237638692),(1257,11437841569857289994281),(1258,851283146124476444),(1259,139654889177207),(1260,1062977070777532485),(1261,103365435719833),(1262,140203504828589),(1263,12752224289),(1265,1144014371111755800),(1266,130855642439825),(1268,11437445230550093045801),(1270,2072813),(1272,17114685630),(1274,16644940005),(1276,2580789),(1277,37781219524963819787157530),(1278,1058449278136254627),(1281,140200082071712),(1282,13208364209366676987945),(1283,16644939820),(1285,124825391170226766032961571),(1289,255046176679795871702692806697),(1290,703177749821777115434740514833),(1292,16980418717),(1293,292182262275129476396125175828),(1294,10367601645863750524950),(1295,128656552149046),(1296,101167352037528),(1297,101167351922727),(1298,107599010086637867270250537),(1299,2072764),(1300,13134568225872584024105),(1302,15680200863405396230152),(1303,11621998270470528188466),(1304,16712007863),(1305,1121523862107242540),(1306,13134644787066249257001),(1307,15906676940),(1308,128656552034344),(1309,103366375415972),(1311,139104126533676),(1312,84628054184644544429195281),(1313,89464347776934416151093256),(1314,1139541011544211496),(1315,11437512782895235981337),(1317,103366375415968),(1318,15237542078024470020118),(1319,777463219196383572383053897751),(1320,17114685662),(1321,107598678076774687773073476),(1322,107598678072269438676475945),(1323,703177749821822150881258446868),(1325,886400735498763035597200875593),(1326,101167217877152),(1327,16980574442),(1330,1117002665797935145),(1331,104465215783069),(1332,2353014551736796622497457537097736),(1333,11474406290286323621910),(1336,495230421176455890864320094233),(1337,272378244514438206082985115689),(1338,16711876789),(1339,16711876791),(1341,1134999473597718568),(1342,11474338737941583159369),(1344,11400637341586013569074),(1346,84628386370166254490329113),(1347,15237474524030059487254),(1348,124825944770730453016961049),(1351,2040009),(1352,881448370804924729788667109449),(1354,11437553339481406758953),(1355,100617462063268),(1356,107598382910851808959569961),(1357,31133566426172603503026198),(1359,309521885859327508242703425577),(1361,125908041441449),(1363,12482699315),(1365,136351589965989),(1366,16980574396),(1368,777463219196379063835288641562),(1369,104466222637083),(1370,9371783744745506840637),(1376,2089135),(1379,32644797613770723155132457),(1382,8560118007651766435973),(1383,1044936279962468485),(1384,15348087403687419494408),(1385,11437373172956055117849),(1386,851280388755390492),(1387,2231322579063310946032723608133657),(1388,31133566376635756515336233),(1389,2474746160557239868493734651248662),(1390,166077403523370356972868296464043499470873),(1391,33249445000048515221987369),(1394,812120101421584147895967424520),(1395,136901748514982),(1396,15237474524030059462678),(1397,9150629996840168530086),(1398,84628386433217749590450201),(1399,7010591510958125113494),(1400,9150616505835381342361),(1401,16644915404),(1406,31133566426172603503026196),(1407,15385071002865149321257),(1408,119988322805682997972582406),(1410,139104127205430),(1412,124825391170226766234288163),(1413,1067482317055295675),(1415,1071986466102780069),(1417,7379517314305567694857),(1418,15973843049),(1421,287228385538451353318900080665),(1422,5172484897581976196781949474758681),(1423,2580791),(1424,93998483759847569669636138),(1426,11437512780695071825939),(1428,136901815607460),(1429,128658431582413),(1434,7969930299079092404295),(1435,136343133036567),(1438,94905362591999278646140963),(1439,12147408936),(1440,136355348316204),(1445,138553766879285),(1446,127558718456013),(1448,8707921652069984215180),(1452,130857454608529),(1453,2535593389368563859685794977898551),(1455,314471831041130445533731799060),(1457,17047478463),(1459,886400735498763035595321499689),(1460,139103522553884),(1461,93094151118840774288384036),(1462,11474446827631376261193),(1465,103366442295441),(1467,240186966203243294590826127368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a080c29f096d 0xdcc16741038346 0x42e025884105ea 0x210408581030c7d) (w 0x12e17c80e90096 0x452074c1090d15 0x1312081c19508ca 0x134566401f803e)) (q (w 0x42e3018896809b 0x1d42089c43b0155 0x1b220a5c11f0236 0x52426241c58ce6) (w 0x1440558115003e 0x72c003401f8326 0xee4284414983ba 0x228c2c4851d0327))) (q (q (w 0x74e02587c28393 0x7a20d0c2390341 0x2b3c47083b90a32 0x74c1778719045a) (w 0x7a63e1851f0416 0x7a417581d70459 0x7a63e1851f0416 0x147c0f482ef15d5)) (q (w 0x21820f4c7c30416 0x74c46a41fd8ab2 0x75c3e181fd0f86 0xb7c0b1839483fb) (w 0x89e30688828417 0x167c2d0854304c1 0xdd40cb8826848b 0x10fc1138377062a)))) (q (q (q (w 0x65c3de425386ee 0xc541bb8253044e 0x94e3e1841f06ea 0xae400b88930d15) (w 0x134c2de81bf0a1a 0x1682130c0bf053e 0x21d429585670bea 0xc841a787dd04c2)) (q (w 0xc55688410f4a 0x254441881f00a6 0xd5c18a837706d6 0x1fd41778761105e) (w 0x65c1ca40039102 0x94c001841e80a7 0x1f0c0f481d30f12 0x6fc48d400383fa))) (q (q (w 0x1a444842538646 0x14c181839484c3 0xa2e0b182e280a7 0x2ab4151c60d1101) (w 0xc52133c88304ce 0x89c02942cf879a 0x1c9a113c2ef059e 0x134c12a82d38e1a)) (q (w 0x218c14f85d90b7a 0xf6c1ca836b103e 0x89c420860d03da 0x89e441820705de) (w 0x9741ab8813026d 0xfec44883131562 0x1b5400b82530a9e 0x1a8c14f84d30a1a))))) (q (q (q (q (w 0x2274349862b0d16 0x16f40df81010d22 0x1941304137817e 0x11f409e813904a7) (w 0x24bc57985ed0a76 0xf4029842f02f6 0x4dc4208535059e 0x1a2c3498a0b0c56)) (q (w 0x2fc0df85e10202 0xcf43d287dd103e 0x89c4408351069e 0x21d42de82670642) (w 0x7b41778761105e 0x4de44187f5040e 0x4dc295896b11f9 0x7a400182030f12))) (q (q (w 0x280a09bc7c303a6 0x22ec09b41d38516 0x89e0b789248407 0x81c09b80930406) (w 0x80e3e1800305de 0x14c30480870959 0xbbc09b83770406 0x7f43e18003040e)) (q (w 0x150435489588007 0x193209bc57d0476 0x7f6517831108ee 0x24340eb8559135d) (w 0x1b20ebc7c305f6 0x4cc2f4406d854a 0x1a14392831304c6 0x1ba437986ed0d46)))) (q (q (q (w 0xcac2ef85b909c2 0x1dc44c987dc8267 0x81e0b884ac8407 0x1f7212ec2f31405) (w 0x104c3e8426188e6 0x80c3ee851b0a62 0x1f7413087cb0b9a 0x14cc20c85d484c3)) (q (w 0x9843d58267860e 0x15ca130c7d50fba 0xd44145c5ef0ac6 0xbae04787dc859f) (w 0x276217ac5270fb9 0x6e41f28ae5147e 0x74413d81ab035e 0x7dc4f489771036))) (q (q (w 0xa7412a84dd0a22 0x1f020e8c461008a 0x7443ae89650892 0x194c45386290cce) (w 0x1f3c3e88a850c9e 0x80c05f87dd04c2 0x14b43d587cb05ea 0xbac3ee82cf0f22)) (q (w 0x1f241a5828a83a3 0x7463ee842103a2 0x20a41ab8321071d 0x1f642de845d11ca) (w 0x2fc130817b03a2 0x1f543ee83070406 0x195457687d48517 0xa2c3d589970d26)))))) (q (q (q (q (q (w 0x7443ec8261017e 0x25043c8428b8406 0xbdc3e5428b8516 0x190a167c7dd0516) (w 0x5ec29887d10c66 0x28cc13080ef0f22 0x1f7414587cb05e6 0xb3c3d581d110a6)) (q (w 0xb120e8c9410406 0xbfc53a85f10896 0x7443e4834b0fba 0xa2e1df828c83a3) (w 0x23b2102c51b0409 0xa7c56d428d83ee 0x7b457387cd0bbe 0x134c20988c10f96))) (q (q (w 0x98422e87dd076e 0x7443ef85bb04aa 0xb3e0dd8203008a 0x28cc175c86f10d9) (w 0x11428982cf0a36 0x1f4410187d50fba 0x230c3ee42cf8772 0xbe643e875c85eb)) (q (w 0x28c451983038826 0xbd43d587d50406 0x149c14583b90fa2 0xa2c16787d90fba) (w 0xc52167c2f50f56 0xe8416f87b7012a 0x1aec0f681f103ea 0x214c1db88c109a6)))) (q (q (q (w 0xbcc285851b0fb2 0x3843e58a31011e 0x1f4402282cf01aa 0x16ec17a87ab0516) (w 0x1f740e887df0f9e 0x98410187d508ba 0xddc30687e08517 0x74613081d10fbe)) (q (w 0x293435c84b30791 0xb8406a81ed0a52 0x23c3ec81d11352 0xedc28884130f96) (w 0x80c3ea845d008a 0xbfc435885104c2 0x7463ee828b0f92 0xbfc0e885d30fa1))) (q (q (w 0x74614587c90fba 0x1f240e888ad0f55 0xf2a0e8c7dd0516 0x23ba101c3fb07ee) (w 0x10ec2654261832a 0xb3e1a586648517 0x2b216fc0e111d9 0x4c11040ad8552)) (q (w 0x81c3034013801a 0x20620b8080840f 0x1812154c5350b35 0xdc430342e1840e) (w 0xdce0df84e285eb 0x1e221c0c0031019 0x58c57743cb88c2 0x83c344819282c7))))) (q (q (q (q (w 0x43c0528110879b 0x2ac459e8890814b 0x2032087c3290bc2 0x81c528411183d2) (w 0xa141fe41e98b0e 0x153c2ab86a4840f 0x185c072862687cb 0x18c423c856a87db)) (q (w 0x2da443b43f78da2 0xff605f874687f7 0x74220fc4190ba1 0xa943114421869e) (w 0xa9c3b3442f8bbe 0x18bc33e817f037a 0xb5c10c82cd0db6 0x127c22e80e103ee))) (q (q (w 0x25143f342198a1e 0x10ce21981d0859b 0x114a19cc33903a1 0x12444db444988be) (w 0x1f9c23482cc88f3 0x104c53b87e2896f 0x26ac3f145178fda 0x81228cc77305e6)) (q (w 0x1eb43f6846914e2 0x1f8c18487731186 0xe843db454185e6 0xf24259856a8ae7) (w 0x13dc37d866b0cda 0xedc3f1891d0af6 0x1fb420980450b8a 0x1dcc45284190f5a)))) (q (q (q (w 0x1434269845908da 0x25d43f884690fce 0x1462236c54110d6 0x11b416687231266) (w 0x1d2423685d10f5a 0x89c25642cd88da 0x19b42b542279176 0x235c300446d8df6)) (q (w 0x12ce2f0835d152a 0x237a28cc0d51221 0x104c15045418832 0x237c3f184b7077e) (w 0xa863f6808f0f5a 0xa842bfc70b0ee5 0x10f2150c8c30a4e 0x7b42cf80a30bea))) (q (q (w 0x1eb4294857b060e 0x127c20980e115ae 0x134c25b850d077e 0x28c43f182a10fe2) (w 0x168e3f682cd0ff2 0x1fb420982670f59 0x28c43f184b70b46 0x12e407c457f8afe)) (q (w 0x199c1e486db0c5e 0xbcc28c804508c2 0x19a439383b70a1a 0x1f8c15087f10dae) (w 0x15fc29987ad0826 0x15ac25b89930ee6 0x118416687f9093e 0x1fb44c98773096e))))))) (q (q (q (q (q (q (w 0xa8420c85168543 0x14cc3d689930ee6 0x1fda150c4b70afe 0x5ec3c989410c1a) (w 0x127c0708a1d01f2 0x1c8c22c84190fda 0x146c51887e30b86 0x21ac1848773008a)) (q (w 0x1fe415085230f5a 0x1d7a150c4b7059a 0xd744ac44b7867a 0x27421144b9854a) (w 0x108e1828280813b 0x86a28bcb130f5d 0x224053821b9276 0x28c28cc43d0bea))) (q (q (w 0x148e2bd80a38b3e 0x92a0eac1d503a1 0x5ac0a8814f069a 0x113c20184af010e) (w 0x63c23384c9098a 0x5fc126414f8832 0x287443680c10172 0xa8440780e104d6)) (q (w 0x11441882ff05e6 0x104c435416b8a26 0x23c181880e8497 0x21941df83b90f8a) (w 0x21b41ec8698849b 0xa8410c8b4b0607 0x15bc02b82ff086a 0x6dc28784d30a62)))) (q (q (q (w 0x110c43b83bd03ee 0x20c43b280e10a5a 0x275c43280ef0f8a 0x15e42184690bee) (w 0x11a402b8a77101d 0x93612680579086 0x6dc4358a231181 0x15c022824d10ee)) (q (w 0x3bc3e282f310ca 0x127c0b5824a849b 0x25a4407846110ca 0x15e02b88770bee) (w 0x10420b5c24d0f8a 0x742125caed017e 0x15542f441cd839a 0x2bca126c5b90bb2))) (q (q (w 0x2c7c18843d98b0a 0xa941ae832b123e 0x2c6c43144118bb2 0x15fe495868a8ad7) (w 0x286a2d1c3ad0f81 0x5ec12a849f01c2 0x1e6441c85d7817e 0x17d64f281d08be3)) (q (w 0x188e21a851d0ea9 0x6620e9c37703a5 0x1e22319c089011a 0x198c228463785ee) (w 0x194e2de829f0c9b 0x1ddc14485e10ee6 0x1e040b383b7093e 0x134c298877b08b2))))) (q (q (q (q (w 0x20743c6808f0f0a 0xbcc2e88a31044e 0x1e2448383010c6e 0x18dc179886a8c6f) (w 0x7b428246378f12 0x2b605686188a0b 0x74230cc90103a1 0x21414d43438686)) (q (w 0x198e17e88348537 0x19f44cb80130051 0x6ec37e86950d42 0x2b2009c1f7140a) (w 0xa7415988990372 0x65417e8394815b 0x199e52e81d08ccb 0xaca339c19505fa))) (q (q (w 0x2b614e80ad035e 0x17a412d8259043d 0x1a1c3908629061e 0x7dc4bd86990d3a) (w 0x96e19585df054a 0x1a263b680e10f39 0x217a36ac2990835 0x1fba36cc865146a)) (q (w 0x9bc0e8434f869e 0x5760af815c84df 0x190a0afc24303a1 0x114534424382f6) (w 0x2fc2dd87148e17 0x1c66306841e8e1b 0x2dc05986db08a9 0x23b2059c2ad023a)))) (q (q (q (w 0x74205bc68b114e 0xd5c4384107820e 0x7d410382868eab 0xa0e37a8283052e) (w 0x742143c0411485 0xd4c0e84347868e 0xd361a681d086a7 0x7420eec1dd03a1)) (q (w 0xcfc0e841cb8396 0x9b613681d0867f 0x7422b8c57103a1 0x95c1aa45618ac2) (w 0x9de13b81d086ab 0x792138c27103a1 0x15dc0e841e584ae 0x1de03b81d08aef))) (q (q (w 0x74213ac27503a1 0x95c127427384e6 0x1ee12b807a849f 0x7420f3c25703cd) (w 0x95c2bc407380e6 0x91e12381d08af3 0x1f2124c24903a1 0x9040e8407d84ae)) (q (w 0x1be03781d08483 0x7423b2c257121d 0x1b7c0e8437d86fa 0x1dc64ee81d08dbf) (w 0x7420efc1df03a1 0x2a5c0e8477394ce 0x1e464fe81d08eef 0x74232dc65b03a1)))))) (q (q (q (q (q (w 0x22f40e846f98df2 0x1eae55581d08f27 0x7420ffc1ff03a1 0x241c0e844b18962) (w 0x1ef649681d08f5b 0x7423e0caa303a1 0xcc0e847c996a2 0x1f2e40a81d08067)) (q (w 0x742173c2e703a1 0x95c14440a18142 0x1b7636e81d08513 0x742111c22303a1) (w 0x7ac0e847cd9112 0x1f3e42381d083d7 0x74200fc257003d 0x5240e8404d809a))) (q (q (w 0x95e2cc81d08293 0x1a0e8c34f03a1 0x219a111c2230dba 0x1e34408851b0826) (w 0x1666070873a869f 0x1ef416481dd000d 0x1ef62fa868c8e77 0x1f4643284131085)) (q (w 0x10be2dc84d3085d 0x1392111c33f0445 0x21fc3b6433f8b72 0x1f443c547d58f32) (w 0x77416447d1901e 0xd1c59441dd81a6 0x104c42f47d98292 0x13b629584ec8fbb)))) (q (q (q (w 0xe52123c2470a91 0x5fc1f74245848a 0x1a2c34988a70caa 0x9ac0be80c10172) (w 0x2cac50f426b8376 0x20440f4808f0a4e 0x256c44f408f811e 0x1bec2a6866b0cda)) (q (w 0x134c12a84f715be 0x2b5401841e9876e 0xc9c5638b770aaa 0x15ec17a881f0ff6) (w 0x1aec0fa839f03d2 0x145c26983b71182 0x8143ba87ff10b2 0x1ff42dd8993151e))) (q (q (w 0x7a63d781bb0e8a 0x145e19083330061 0x1ffc402846103d1 0x20444c98a8f0eea) (w 0x7a6461808f1012 0xa7c56347df85ee 0x7ac04585551046 0x11840228b770f52)) (q (w 0x1f860dd812505e6 0xbcc3f088b10f19 0x174c179886b108a 0x1f8617987c710f2) (w 0x280a0e9c2f303a5 0x24740e9858d09fe 0x7a417987df0fc2 0x384386408f811e))))) (q (q (q (q (w 0x7a63b7878f0f76 0xee23efc0bf1095 0x23e23f0c7b9107e 0x264c3b747e7853a) (w 0x16ec26987e70fdb 0x1f841ab85f7011e 0xdc440f85df05ca 0x67430a47e78f76)) (q (w 0xc3c18884571386 0x2e4343866d16d6 0x1a6434f868b0182 0x2b4c495812b0e2a) (w 0xc243b781e901c2 0xedc3f387bf12ea 0x16ec12a87b508b6 0x17dc047829d0596))) (q (q (w 0x177c17287e106ae 0x1cf41b8881f064e 0x67654787b30f76 0xb944ba83870f99) (w 0x29cc13f862683d3 0x2c041db85110942 0x20ac3ac883d14fa 0x6ac54781e910be)) (q (w 0x2dac1878311015e 0x222c34383831132 0x67456c89e90d32 0x2543f085df064e) (w 0xd5c1b882e5103e 0x23c14e82cb0b76 0xc2442d40af8bee 0x7a6547883c833b)))) (q (q (q (w 0x1e1442f82050826 0x676560819c840b 0x264c1bb82051011 0x81446187be840b) (w 0xbcc1138052840b 0x1f743c242279582 0x89c0f484579012 0x1efc10289930fb6)) (q (w 0x216458e41e99186 0x22e45694205877e 0x38422f820506ae 0x216426983b704aa) (w 0x1ee43dd87ed077e 0x74a102c3bf0772 0x8143d782279326 0x86c11842059186))) (q (q (w 0x5d40bc87508437 0x2b1c36683f70a9e 0x1d1c19787fb0d16 0x23040fa825505b2) (w 0x117c02286bb073e 0x6ec26985130b7a 0xa6c5164231876e 0xac40ba81790d22)) (q (w 0x74440785170152 0x1ff428980310462 0x23040fa845f0e8a 0x1eda054c1bb008a) (w 0x195433580f7013a 0xc8415886cd0d26 0x7d40f887fd0152 0x11435d83a11182)))))))) (q (q (q (q (q (q (q (w 0x134c28985bd08be 0x2b1a054c3b70376 0xc8440787fb0aaa 0xc456a8351082a) (w 0x1dd405480bf0f2a 0xee410287b9100a 0x8c618482f3077e 0x250420a88170a41)) (q (w 0x2fc33b87d51116 0x6ec1e780e105b3 0x2bf454d830905e6 0xefc1dc87b90462) (w 0x133414d43f7840a 0x9ec021869506ce 0x22ac46080e50dfa 0xfdc3c083b31426))) (q (q (w 0xa740fb8a9b0056 0x6ec2fb83090462 0xee410287b90a26 0xc8429040e5877e) (w 0x1bf41ab8695071e 0x8c614e83b31426 0x264c3c082d9079d 0x6ec1658afd0462)) (q (w 0xefc1dc82050f72 0x2fc3ea423181ca 0x20143e880a91282 0x3bc20f81d3011e) (w 0xee410287b90bee 0x2a611880e5077e 0x2a411881d30ee9 0x28dc2cd40a99326)))) (q (q (q (w 0x14bc05481e90a4e 0x168420184ea81cb 0x149c07282058ad2 0x2a7a054c0a903d2) (w 0x1f443ea82ed090a 0x1f643e8832b0fb2 0x2ba438f85e881cb 0x16e42aa832b090a)) (q (w 0x1e3c1db80e105da 0x2cfc3d7876f0f8a 0x22b41df81d301ca 0xbfc53a845910d6) (w 0xb343ec88cf103e 0x7a4447841f0152 0xb3417f85750122 0x107a048c9930152))) (q (q (w 0x173c048859505c2 0x24605482cd05fe 0x1a62054c53116b1 0xbfc4bd82cd15fe) (w 0x152c0f487b5083e 0x167429385330a36 0xb84152843b0b3e 0xd5c17280a90ffe)) (q (w 0xbd448e8607103e 0xb7c16640a98122 0x39618482ff0ef6 0x20e437e86a1083e) (w 0x7dc2bd81e9140a 0x2b041ed825d0ffe 0x150405485890122 0x2bc4be877283a7))))) (q (q (q (q (w 0x207c4ca88430b76 0x7a43ea8415080a 0x19a432a8a0515da 0x1a6434e869f1116) (w 0x15ec560883901ca 0xc243bd81d3043a 0x1ffc0fb82ff059a 0x2a42c4809105e6)) (q (w 0x244085819c815f 0xcdc15b40e58152 0xd5c1f782cd071e 0xb4459281bd11da) (w 0x1a8433e877b01c2 0x7dc50286fd01ca 0x20e44d982270ffe 0x13d40f4809510b2))) (q (q (w 0x24441280af12ea 0x2a42c4857b1582 0x2312054ca8f043a 0x24604880a9151e) (w 0x296a054c4310f61 0x143c00940af8a22 0x39622b883c8027 0x3840fb80b70a41)) (q (w 0x42e3ff883d1072 0x1eba0cec3b710d1 0xfc00686951246 0xe840e186bb0de6) (w 0xd0c15b400d8b7a 0x7360e6879283a7 0xc9c19587d90541 0x89e01b870683d3)))) (q (q (q (w 0xd3a118c3370b65 0x1eb43e389930512 0x2dda12ec091108a 0x6dc12e82a1065e) (w 0x1eb43d48845008a 0x21e454787c708b2 0x22942e785d11282 0x2443c6888512ea)) (q (w 0xcbc321425d9326 0x1784326427b82f6 0x134c2de8255053e 0x59c15b42cd876e) (w 0x1f543ce849f059a 0x13740b5894104f6 0x6ec23083bf043a 0xb463d687a6859b))) (q (q (w 0x207c038835d0789 0x1c604581eb069a 0xadc1b583430fa1 0x190c1908325071e) (w 0xb3403882d102f6 0x9744c981bb10d6 0x6940934071877e 0x25b4162802503ce)) (q (w 0x1f42012c21d066e 0xa841df899309ae 0x15ca093c07110d6 0x1bec33583c712b6) (w 0x66c0f687270a52 0x118410e82151442 0xd7c1db8513008a 0x20c4432849f076e)))))) (q (q (q (q (q (w 0x9440f81270512 0x87426e825d1326 0x21ac15087d908c2 0x1e9a093c12b00e2) (w 0x1f520f5c7d101fe 0x7ac1a588dd0512 0xa843ec886b024e 0x13744c983bf00e2)) (q (w 0x174c3cc4071843a 0x87412e816b1282 0x49e03884dd0fb2 0x1a1c31481bd00fd) (w 0xa9434c869d0532 0x7dc10c835d07be 0x7ae2df850f036e 0x207c0f582890ffd))) (q (q (w 0x20944218839004a 0x4ac2e785310e96 0x264c3ec886b024e 0x1c410e84dd04ba) (w 0xa0c35a8626804b 0x207c06f8557008e 0x59c0178a2909ca 0x18a444e803b0082)) (q (w 0x1a445bb810b0caa 0x1d1c197868b0d26 0x134c2de81bb09ba 0x20e422e874b0a1e) (w 0x25043cc402f817e 0x264c42187ad005e 0x942d682a100e2 0x962e9886b0122)))) (q (q (q (w 0xa842de86370ea5 0x174c424881f09ae 0x250443587ad036e 0x9744c980250f16) (w 0x264c452876e804b 0x148c56b402f804a 0x127c40788430a1a 0x219429982f71272)) (q (w 0xbc012825d0f8a 0xf201dc86b09a6 0x11e428c82450c66 0x1d2417b84691282) (w 0x21ac4c980910a66 0xd2c52285ee807b 0x25043c78aed0542 0x1e3c57682a08083))) (q (q (w 0x12442b6849711e6 0x14dc36d862f0082 0xa82020c45d01c2 0x16fc26988f30ca6) (w 0x11741db849f0bc2 0x6fc0ce8100808f 0xb9c15085bd017e 0x11c2258a39059e)) (q (w 0x250440f878f08f2 0x1043d78a7702ce 0x21ac4c987b5076e 0xf43dd849f08ba) (w 0x94017803b0ba6 0x25d43df402584ba 0xee0da827a805f 0x1eb42f7834b0542))))) (q (q (q (q (w 0x25d43c283fb107a 0xf401789931136 0x392020c469004a 0x17542b78a770a4e) (w 0x264c01e802f0082 0x21da017c02510d6 0x1064012802f12ea 0xbe38c80258ba2)) (q (w 0xf62e98091108a 0x2ad424285df0e85 0x3fc46c87a9103e 0xd3c04782a10fb2) (w 0x230c26987c70826 0x94433886b0b9e 0x21e44c9878d007a 0x9620f809112ea))) (q (q (w 0x9201ec197072d 0x11bc1ea4025805e 0x101c0a7876c805f 0xc043c581e90666) (w 0x9404882ff0542 0xf043bd40419326 0x1e0c27d826909ca 0x152c37a8629113a)) (q (w 0x1484563868b0d22 0xc043c585bb13c6 0xbcc3ba81f7053a 0x134c17f82a10376) (w 0x1dbc20c87230a1e 0x264c0128091060e 0x1e2c1988040808f 0x264c17f82a10602)))) (q (q (q (w 0x1e12020c047004a 0x264c20c804111be 0x11e0fa81808083 0xbe4c98091005d) (w 0x115a038c7d10f89 0x23e198810b146a 0x28d441e83cf1011 0x266a093c89d0c52)) (q (w 0x1ebc22f83b70afe 0x11420a7c7b50f76 0x2bc22f83b70bf2 0x29a426986f5100a) (w 0x115c1a786e90dae 0x42c0478127008a 0x2442e68531029e 0x2d2c12a80411326))) (q (q (w 0x15044e783310bca 0xa82047c02505e6 0x99c012808f05fe 0x49e3108550811f) (w 0x2112047c08f11d5 0x53e40887c70826 0x1042098b0511c5 0x1f520b3c02505e6)) (q (w 0x59c085832f1282 0x150417f82a10082 0x99c475808f00e2 0x42e4c9802505e6) (w 0xcbc05f8b5f103d 0x2504231878f03c2 0x1efc3d785bd01c2 0x244038814f0216))))))) (q (q (q (q (q (q (w 0xbcc04780411326 0x150401282ff0542 0x1eea047c8eb04ce 0xea2085c08f04ce) (w 0x1bac36c8867096e 0xf3c33a8677114e 0x264c048829d03ee 0xa844e782550082)) (q (w 0x99c2a0802505fe 0x2014085808f11d6 0x20e4047802505e6 0xef4017408f811e) (w 0x23ac0478531005f 0x2d8c3b9408f84ce 0x1eda085c18f0992 0x7c400684551482))) (q (q (w 0xedc368865503ea 0x1a2c34988c108be 0x2bf415887fd100a 0x42c006c7d5017e) (w 0x95413389930122 0x11420c802505e6 0x6ec47584d30082 0x42e04787d90542)) (q (w 0xadc3ea87550789 0x59e0f483330a2e 0x59c08584670019 0x11422b84d30376) (w 0x1f6415082550082 0x23ac04787ad00e2 0x264c01282f304ce 0xa740708634801b)))) (q (q (q (w 0x21143ff88390bb2 0x104048800d107a 0x1c43ec82a11696 0x99c475808f0f5a) (w 0x364c9802505e6 0xa74085c45f15b9 0x1ed43dd85d909a6 0x343e387bf0f5e)) (q (w 0x2d2c12a80410122 0x1eb403887d90542 0xbcc13388eb011e 0x1efa006c993004a) (w 0x23ac006885901ca 0x9417982671326 0x1061ae881e801b 0x23aa006c5410019))) (q (q (w 0x99c0068531005e 0x175c4a0878e801b 0x2443e382ff0542 0x343da84610f5e) (w 0x264c17987bb0ede 0x29ec0128307151e 0xc1c04887c7001a 0x2754018402f804a)) (q (w 0xc0a038c29d0ff6 0x7dc14683bd0a1e 0x14c4234844309a6 0xbfc15085bd005e) (w 0x144c175408f804a 0xee4072c51b008a 0x1a2404787d50f32 0x1db43ca87a10e1e))))) (q (q (q (q (w 0xbc17f82a1060e 0x59e4c9802505e6 0x6063c6860d0f15 0x195457686571071) (w 0x67605f89970d26 0x1804205857b0a09 0xd74453851b0e56 0x207c1b1868b0bc2)) (q (w 0x1eb4424832f0586 0x1e043bd8181093e 0x6743c687390ef2 0x264c04885bd0376) (w 0xee40178255001a 0x9417f82a1053a 0x16640e98876833b 0x183422e80450076))) (q (q (w 0x21e442f883d017e 0x34048819d0f0a 0x9401782ff0542 0x744407419d9326) (w 0x20443ff860d0076 0x34048819d0eea 0xbcc01782ff0542 0xa320cec993004a)) (q (w 0x7460708aed0d2e 0x6720e9c35d15b1 0x1f420b3c167151e 0xea4424819d8c1a) (w 0xa7412a81f716da 0x6020f0c7810ef6 0x2443c681e110f6 0xbfc15082f3001a)))) (q (q (q (w 0x264c29683b9005e 0x17c442241e1804a 0x1e8c22c81cd0076 0xbcc00680910eba) (w 0x149c01782ff0542 0x94183852d0772 0x6720f4c16703c2 0x20e4433803b0c32)) (q (w 0x2440f081e903a2 0xbfc15082f3001a 0x944c9852d005e 0x1864407419d82ce) (w 0x20443ff860d0076 0x34048819d0eea 0xbc17f82a105e6 0x59c01289930a5a))) (q (q (w 0x6743ea82f8833b 0x264c0b3852d0772 0xbc012830705e6 0x676306800c82cf) (w 0xbcc0ce87d105f1 0xee40b38a19005e 0x9418389930a5a 0x6d405b897083a3)) (q (w 0x1e8c28381cd03da 0x219c44280e1029e 0x1c4017809103a2 0xbcc17f82a10256) (w 0xee40b38a190a4e 0x60401283070a5a 0x59c50c800d0122 0x1d440840b79326)))))) (q (q (q (q (q (w 0x340488a19016e 0x1d601282f302ce 0x2b541a8860d02d5 0x4ac3ba88110062) (w 0x3402b878a8063 0xbcc03a802f060e 0x59c4a08993004a 0x250a02bc00d0c1a)) (q (w 0x39205bc1671326 0x23c1dc88430fa2 0xc1c018886501c2 0x2444c9800d05e6) (w 0x4ac03a83fb0376 0x9417f82a102ce 0x23e0ce80b7005e 0x15c0478495122d))) (q (q (w 0x5fc1b3405782ce 0x19540f98ad30c36 0x1a4c436826b114e 0x148428980450d16) (w 0x11740708125108a 0x219c4428879151e 0x1da4419878d1282 0x59c03a803100ae)) (q (w 0xc1c1508255005e 0x264c04882ff05e6 0x9c2006c00d004a 0xf6c19c802582be) (w 0xc62188b4c805f 0x157402bc5150fa5 0x23e055831480eb 0x16c2048c36b04ad)))) (q (q (q (w 0x2ae0db8555066a 0x1f2205bc6f903fd 0x534019868d0ac2 0x2dc06288fd00e6) (w 0x1e2440f81890df2 0xd5c0294033801a 0x31635e88c6816f 0x1e92072c53516b1)) (q (w 0xce418c4125801a 0x53e0068882829b 0x1faa0b3c18f0249 0x4920b5c4170c46) (w 0x2fc09240d181a2 0x606233812482ff 0xcbc0c7c9410249 0x73637c8124833b))) (q (q (w 0x492007c00f04d1 0x31c09241d1869a 0x62e0c58124818f 0x4020f0c3e90cfd) (w 0x1f6c0a741e98d2a 0x7ce28e83dc83d7 0x49a0ffc47514e9 0x17a411b811f0236)) (q (w 0x1a9c392830f0622 0xd2409241278bbe 0x8661ab81ea842b 0x492122c00d0f85) (w 0x50c18d425d8c82 0x9542e187e284d7 0xa0e15087f484f7 0x2262144c0450b31))))) (q (q (q (q (w 0x5fe190835102fe 0x52a150c23b021d 0x52e1878ab1046e 0xade26a854f09c1) (w 0xb1634586a30971 0x16da166c19513b5 0x8e6155823903e2 0x722155c58b0b35)) (q (w 0xd5c2058ad903da 0x148434588a713e2 0x1d5c4cd41c9829e 0x2b1c3ed42cf837e) (w 0x1f0c4068321053a 0x65421187290726 0x6ca168c00d0a96 0xcc415a82b10182))) (q (q (w 0x138426987da8183 0x1cd40608691113a 0x20bc2b881bf0c1e 0xc0444085b90ec2) (w 0x1e24285854b0bee 0x342ce859f05a2 0x6fc450899a8367 0x1aac3b8880d09a6)) (q (w 0x16e40d98af30d66 0x152c00683011102 0x6ce2cf850b0b3a 0x1ccc44e83f90d49) (w 0x183c348862508ee 0x15e44cd89fb0a76 0x152c26e882f037e 0x341808881064e)))) (q (q (q (w 0x1a9215ac00d1682 0x11dc399889d056e 0x27ec30786910c4a 0xfcc2b881bf1336) (w 0x203440f8327056a 0x6cc1ab837706e2 0x16742cf854b0a16 0xc0444085b9105e)) (q (w 0x2bca0d9c5f7001a 0x10c421d82e513e2 0x20320d9c00d0366 0x19c3a842b58ad6) (w 0x30c1d0861d00c2 0x7bc2748001023e 0x256418881590162 0x1a8c382840b0d1e))) (q (q (w 0x14843458691114e 0x1e2418287c30376 0x207c092835d056a 0xe4c12b87730642) (w 0x1d8441784bd072a 0x53c2ec82550b72 0x210418088810366 0x34406829d086a)) (q (w 0xc9c162817c8003 0xcc077830a80c3 0xc9c092881f0116 0x3419083310666) (w 0x47c0f04033855e 0x19e1878311047e 0xe4a045c3070729 0x7860af81b387b6))))))))) (q (q (q (q (q (q (q (q (w 0xd0211fc3310705 0x12636082f10092 0x21d215ac3371075 0xb1600688410a26) (w 0x27d2168c32b103d 0xcdc58542d9801a 0x3fe07f812485bf 0xe3a172c3fd0505)) (q (w 0xbae1748a4b07c6 0xbb6092834d02a1 0x6a64ae81a911f9 0x492118c2fd0461) (w 0x324163415582aa 0x3240e588cc8193 0x1c5c08640c98f56 0x168429c8588821b))) (q (q (w 0xbce0a7843b0b3a 0x2032064c2fd0191 0xb8217ac2831132 0xd2170c14f0b12) (w 0xf9c2ad42f7817e 0x1abc13942f987c2 0xb4476874485ff 0x8fc3e1402b8056)) (q (w 0xbf4182880d0506 0x22d4126402d85e2 0xc0e0df83311336 0x12e409284870541) (w 0xc841a38349049a 0xa941ae87250d4e 0x142c1ce80808543 0x3ec27084e71082)))) (q (q (q (w 0xba41c7408189a6 0x4f429d82528633 0x1d8423e85fb0272 0x197c43a4253905e) (w 0x2c24315825312ca 0x5ec17b868b0d26 0xc841808789017e 0x94e14f800d155a)) (q (w 0xc9606180bb0fd1 0x1e221a0c00d105d 0x344404343801a 0xd2e20988628693) (w 0xffa1a6c00d0ec1 0x34420434f890e 0xece00688748753 0x2b213fc27f129d))) (q (q (w 0x2b612a86950d42 0x3221e0c5630a91 0x157c42640c98fb2 0xf3e0068a06878b) (w 0x234a1eac337115d 0xccc38643dd8b8e 0xe661cc87f287bf 0x22057c5c5015d)) (q (w 0xcc41dd40098b76 0xf86193885c8777 0x2ca13ec27d0da9 0x16fc25940b381b6) (w 0xf8e2de882081b7 0x4ca09bc5e3026d 0x17740fe41338aaa 0x1b6194806c83fb))))) (q (q (q (q (w 0x49a014c1bb0051 0xca40a541278656 0xcae301814e8297 0x53a1f3c589029d) (w 0x16340a743ef8b0e 0xdde1bb814e87e7 0x53a1b8c371029d 0xde40a743f78b22)) (q (w 0xdee1bd814e86f3 0x53a1bfc37f029d 0x12340a743f98b1e 0xff6305814e87f7) (w 0x53a1ffc607029d 0x18140a744058c12 0x101e2fb84ae829f 0xe1220ac5f70b25))) (q (q (w 0x50409243858bee 0x51e0a381248283 0x49220fc4930249 0xd44092407780ee) (w 0xcee19d812486a3 0x4920c4c1890249 0x33c092418d831a 0x1ce0398124819f)) (q (w 0x492037c06f0249 0xd4c09241838306 0x5460a8812486a7 0x1e2092c1530249) (w 0x4ac03e40798256 0x54e095835480fb 0x6621aac12b0931 0x14e41f3412b8256)))) (q (q (q (w 0x105c260859d0b42 0x108e1f7859c8333 0x1672225c3f307fd 0x1dc13b44558ac2) (w 0x64e1fc819288af 0x60222ec57b07f9 0x2702231c47d0156 0x604227446788be)) (q (w 0x117c1e34469818e 0x6ec09f446f876e 0x6ec4ab8a98827f 0x12361dc887288eb) (w 0x492235c51d08d5 0x14745ac412580de 0x125625683008927 0x18e43a883e514a5))) (q (q (w 0x125e0c4839687cb 0x159c02b4499860a 0x184c25440578b46 0xf9401c809e8943) (w 0x138c2ab82590736 0x47408d811f0fca 0x2ac459e82b7046e 0x1a44351889d0972)) (q (w 0xd742f0868b0d26 0x8ec11b84a08073 0x1cac25c8b3d0c02 0x27e1ae85e10d46) (w 0x4b409884290975 0xd742f08ab100da 0x15ec4f6859a80db 0x1b4343872f0c02)))))) (q (q (q (q (q (w 0x127c22d809f0dca 0x343b0882f0602 0x218c1ae85e10642 0x2ec06187c30a3e) (w 0xc0401c82b90706 0x343b0882f04aa 0x6fc1a883210b7a 0xcf440f829f0842)) (q (w 0x202c579406d944e 0x29437f82dd08f2 0x3417883b90092 0x27e21f849c8093) (w 0x1e2410e80b50092 0x108418081110076 0x1b44068a2706a2 0x3402b88751082))) (q (q (w 0x83c4c180fc814b 0x1a8c04f80490c7e 0x1e2405282b90d16 0x44410e803b03ca) (w 0xabc180806d101a 0xd4419085bd1082 0x3443a8421037e 0x207c14f85e100ae)) (q (w 0x297a024ca27067a 0xb143e1800d106e 0x12602b800d0092 0x12602484d70505) (w 0xe3c1c984ff0615 0xf140d3850280af 0x124428e868d0b0a 0xf14346406d8092)))) (q (q (q (w 0x108419e806d049e 0x17ac1558491144e 0x1b651380490a3a 0x15b43cf409f8bda) (w 0xebc3cd409f813e 0x12428e806d013e 0xdec24a814e8093 0x12602483e707fe)) (q (w 0x1b640f83230505 0x220204fc447117d 0x12d404f40a585a2 0x3f61f383ff06f2) (w 0x69e1aa821504b9 0x14040d384350771 0x69e2cf80490346 0x130c0f2c00d0545))) (q (q (w 0x83e024859f0726 0xd5421a848d0d19 0x84c147820f042a 0x167c07e8049034e) (w 0xd0c22f8288834f 0x83e420881f10c6 0xc7404383eb0301 0x2002109c33711a2)) (q (w 0x9760448087070a 0x220440f825b0f85 0x7ce21a81f284b7 0xbaa144c37707fd) (w 0xddc20242b7842a 0xb4610a83968573 0x101c00242dd832a 0xdd421d8465063b))))) (q (q (q (q (w 0xc72191c377062a 0xddc18a83750876 0x5bc40c431d832a 0xff21aac195000a) (w 0x14c255837587e6 0x167a1c2c377072a 0xe6e28f814f091e 0x154267844d11cd)) (q (w 0x10d42cf43af88e2 0x172a1f2c535078b 0x21d4141824d0dde 0x24a126c8811082) (w 0xb421bcc37b06f2 0x1441bc42d182ce 0xa4e14984150436 0x14a1f5c54307e1))) (q (q (w 0x165c1ed808f811e 0xee451088730422 0x6c01081f30206 0x10fc1e682c7000e) (w 0xfac1748447088a 0x11456841f387e2 0x2104070845f08c6 0xd0c3e1886310ea)) (q (w 0xf36180800d1102 0x101c21f800502e6 0x1994006880d011a 0x4b4208408d851e) (w 0x218c40f83cd01c2 0xc0400688810686 0x84c122820f0302 0x12d404f8665101a)))) (q (q (q (w 0x147428f80fd011a 0x21cc405850b0b2e 0x15142b0855d001a 0x221c046c1f307e2) (w 0xee41f281a6813f 0x1034046809f0a06 0x1d0a046c1f307d6 0x21041e784d3066a)) (q (w 0x342ec82d910ea 0xd2204fc00d1102 0x3643f240fd8602 0xb5459e81fd09be) (w 0xa9445386a30dda 0x207c38f872506ba 0x203419a83370bd2 0x16e4269850d0a76))) (q (q (w 0x2bcc00183cf03ae 0xb641a188751082 0x27c07e85d90ec2 0x11f4180800d0302) (w 0x2342df840d0a96 0x11f4180809e81b3 0x1f5c16e8245011a 0x101a04fc0d905fa)) (q (w 0x654238800506aa 0x16e412d40d9886a 0x69e440880d10ea 0x22042ec8a9f10e9) (w 0x341fe81f3848a 0xc540d341fd8602 0x3448581fd06ae 0x7f628582b50602))))))) (q (q (q (q (q (q (w 0x7f4107c5610d19 0x103423e84ab032e 0x6041f583e5011a 0xe140d341fd874e) (w 0xe541ab8171080e 0x142c0fe8667000a 0x23423e8301001a 0xe9c1f583e5086a)) (q (w 0x7ca0fec2b5082e 0x1a341c985610642 0xc0400683fb02e2 0x340d3820e83e7) (w 0xdc4206847d0602 0x7cc20383ff06ae 0x10d4206847d000a 0x142c20b83a707ca))) (q (q (w 0x2341e281fd05d2 0x111c16441a787d6 0x151414a82170346 0xf6c1c6838b0d1a) (w 0xba41f2840d034e 0xfac04683c503fa 0x12ac1ba83da8347 0xde400b88b6834f)) (q (w 0xe541a182a506ae 0xbec3eb880d114e 0x17a43e180030e3e 0x16e4269850d153e) (w 0x2104417854b08fa 0x3444085df011a 0x142c2cf41f38602 0x6fc198854313a2)))) (q (q (q (w 0x152c23e83cf15e6 0xb041418435081a 0x21d418088810346 0xe020fec2d9001a) (w 0x442107c899006a 0xc0c12689d10a26 0x27c1418331037e 0x152c23e81fd1082)) (q (w 0xb6443a85b9079e 0x446180800d1102 0x1434289839b0f85 0x6fc0fe89d11082) (w 0xf3c2a5847d0662 0x16e42068af30a86 0x3444082d910ea 0x69a109c1110602))) (q (q (w 0x207c0f981d70712 0x1f0c17d82b505a2 0x3416c8875079e 0x7f410982830222) (w 0x7ce1b882de834f 0x2942ef8743034d 0x210426981f3103e 0x220423e81fd011a)) (q (w 0x103457983cf0602 0x44400682d910ea 0x2742046c2130506 0x10ec26840a5837e) (w 0x4460a9807d0286 0x69e44686ed07c5 0x54c0a1843b003d 0xbc4140401f8502))))) (q (q (q (q (w 0x1674203832a83e7 0x552002c08d000a 0xd4c39d40238046 0x8c23441fd81a2) (w 0x84e0af83168047 0x7aa126c3770729 0xfec202425b86f2 0x9c40108078851f)) (q (w 0xdfc10942d584ea 0xb760c680928427 0x3aa16fc3770631 0x55215cc2b907f6) (w 0xe4a03bc41f00ee 0x12f42ce431982ce 0xcac26543378726 0xbf410a849686a7))) (q (q (w 0x1600284c486ab 0xe4a1bac3790725 0x4a4092438586e2 0x31c011438d8302) (w 0xe42011c18108ca 0xe460b383710676 0x1d6a1cdc33b0631 0x10d428e846b011a)) (q (w 0xf361e78854878b 0xddc177899f07b5 0x7e232801e85df 0xa021d7c3af04c1) (w 0x124c12d43e386d6 0xdfe1bf844a84b7 0xdc44b788cb0126 0xfc626988a887d7)))) (q (q (q (w 0x10361f7848f08a9 0x2202214c39d08e9 0x14fc2c0443f8b5e 0x111e1f3882c888b) (w 0x112e3ec80c90f11 0xdd222ac00d0949 0xe1426483fb071a 0x59c0e881810832)) (q (w 0x5441e8810c86eb 0x31c0118469098a 0x12940c0816708ca 0x59c0e881fd06ea) (w 0x4341bb8392821b 0xf12086c16703a2 0xbf4168437587ce 0x8541b88318870b))) (q (q (w 0x100c0e48af28633 0x1e242328469098a 0xa1c31e41c98302 0x183c4778737058a) (w 0xe4440f868f148e 0x18a40e480ef0616 0x8fc3458691114e 0x9540c081670596)) (q (w 0x1d843e181bf0b7a 0x7261d982830662 0x40c20183d10039 0x31c1788469098a) (w 0x760c0816708ca 0x28d40d882790401 0x18a444e82210e3a 0x1cd433880c10d22)))))) (q (q (q (q (q (w 0x210416280450c1e 0x203400e878911de 0x1d8444085550392 0x6fc00687c3105e) (w 0x59c1d982830b7a 0x1ea060c181021a 0x10dc21682c9004e 0x9e20b84c5089e)) (q (w 0xc640f5837b0251 0x1e24013884101ea 0x1e5c3e18881101a 0xb7c1c2815102aa) (w 0x604060821501a2 0x9e1d98167021a 0xd1c1b882130365 0x1354352873280f7))) (q (q (w 0x13843078481090e 0x6ec19985bd027e 0xf9c58a40c18682 0x28a4081c0c1140e) (w 0xccc2908691113a 0x1f0c22582830766 0xde400083fc821b 0xf9c1e2859d05e6)) (q (w 0x26c14d40018766 0x81c134815b0137 0x2b64287828d12f2 0x153400084d303ee) (w 0x1bd4314810d0a96 0x14843458691114e 0x25543b083b30596 0x9543c484650f86)))) (q (q (q (w 0x220422582830666 0x932086c027001a 0x726406812985e2 0x343c48195021a) (w 0x1f0c5638102821b 0x1a4444e829d0666 0x40e1d985b9002a 0x6641fe82f306f1)) (q (w 0x600083e7082e 0x11040fb850f11b5 0x207c523868f0002 0x40c2a5854d0f9e) (w 0x1a2c34888a70c52 0x6ec19980150616 0x1d8401382af04aa 0x3bc1d988810b72))) (q (q (w 0x343e1810d0596 0x119c22f81348003 0xcdc1fe410381c2 0x281c12d82f306f2) (w 0xecc2dc863507ce 0x177c15283470f86 0xa0c59b807b103e 0x43400688810002)) (q (w 0x1ee1a382de8003 0xecc09aca2903d5 0xac4348889d06ee 0x25541418333017e) (w 0x6663e1880d00f6 0x166c2bd80af10c5 0x134c3e188410a72 0x122c57942078766))))) (q (q (q (q (w 0xfcc1f783db098a 0x81c20b84350b3a 0x1bd40cc854b03d6 0xccc05f82b10d16) (w 0xddc03d828312aa 0x9c0868001101a 0x600688810f86 0x22741e282c50181)) (q (w 0x25c4563869107ce 0x15543e181b7053a 0x3b2060c3350766 0x20640ca839506f6) (w 0xb2c060828305fa 0x7243c48465032a 0x22040138789032a 0x40a060c001001a))) (q (q (w 0x19dc33d80ab0caa 0xf9c28440ab808a 0x114055822103da 0x6dc42082c50772) (w 0x25fa076c8630766 0x4361ab8371154e 0x24c57984370f61 0xfdc1fc83fb07b6)) (q (w 0x66620b83ff080a 0x3b6076841706e9 0x6f415387330c1d 0x1bcc453867d05ae) (w 0x28d40fb850f0dd2 0x1f0c59b80ed0b8e 0x3b61d98761105e 0xb94348889d0269)))) (q (q (q (w 0xecc2aa87c30506 0x304076880d06ee 0x3401388810002 0xfec1f383fc826b) (w 0xddc17482e301d6 0xab4032861681d7 0x1a9411d813304c6 0x1a1430787350e66)) (q (w 0x1bcc2408487035a 0x28d42878a9f0dd2 0x207c2ef80eb09a6 0x3b4406813511b2) (w 0x155419a80c101de 0x1d844408001036e 0x9c00687c3105e 0x10ec00240018766))) (q (q (w 0x8841ad809a800b 0xb2c015840b043e 0xdec0028378804f 0x8ec0a5402b832a) (w 0x59c0e883928137 0x3ae1f982888183 0x1ba2076c37d0365 0x176c1cc41339152)) (q (w 0x11f417641358bba 0x17a405a81170262 0x1a1c39088b30622 0x6ce19385df1116) (w 0x22c1ca83050f11 0x72613387888117 0x22a103c08b032a 0x16a2045c37705de)))))))) (q (q (q (q (q (q (w 0x7240cb8465060a 0x22e000808b06f2 0x218a0e4c001040e 0x394420420784ce) (w 0x4103845f04ce 0x3961bc832b0392 0x29aa109c34703ad 0xe0408680e10b92)) (q (w 0x874072820704ce 0x3960e4849b0002 0xc5a103c5590b05 0x11220f0c33903c2) (w 0x9a62e4821f81c2 0x662144c3f307c9 0x207c134884107e2 0x5434586d103c2))) (q (q (w 0x16e405080c10506 0x8741c085c90936 0x724072826710c6 0xe4a050c3b30002) (w 0xef404041e18676 0x26422f88410332 0x22744bf82d70736 0x19243458691114e)) (q (w 0xa0c198829d037e 0x1d842dc881f07aa 0x8741c085c901c2 0x2102040c55510c6) (w 0xe042e480e10892 0x60436888ef043a 0x85414184cd0d16 0x20443181670726)))) (q (q (q (w 0xecc000849b0392 0x54c4ef87de8133 0x82429241998506 0xedc326426987ee) (w 0xf6c13484d3054f 0x117c0cc82fb072a 0xa942e485b91082 0x264186821d0702)) (q (w 0x28404085df10c6 0x72407282670936 0xf6a0ccc3b30002 0xc340a983930512) (w 0xf4c4a680f08513 0x7b4115822d006e 0x10bc34c865105ae 0x5cc1ed84ab04d2))) (q (q (w 0xa2417d839510ae 0xa9404c8199082e 0x3842e480a10102 0x874133838110c6) (w 0x3940e480010766 0xa0c59b83de806f 0x26608b81508103 0x1a1c05a83110302)) (q (w 0x1a641938b1b0e2a 0xbec1c3810d0506 0x177c1bc819706ae 0x3841b8881f054a) (w 0x1332050c21d0702 0xb441418ad30e26 0x121c04d40e583a2 0x1a6c3438127061e))))) (q (q (q (q (w 0x8aa04dc5df0d32 0x3c626580a710ae 0x64c269850d1521 0x105c041410d9082) (w 0x14ec351814b021a 0x17a434686ed0e3e 0x3c423e848b024e 0x155404d82db03da)) (q (w 0xc840728081068e 0x3842e480a1007a 0x177c152808b10c6 0xde440f8095032e) (w 0x20bc2dc835706e2 0xdc13383810ec2 0xf6000821d0766 0xde01e80370809))) (q (q (w 0x220201ec98d0249 0xc0401b800104ce 0xde006880c8003 0x53a03bc07715e5) (w 0x2062fd84ad07de 0x108a041c9510435 0x17b424885fb087a 0x98c09783128117)) (q (w 0x1a421384008137 0x14d404183948143 0x3c61a8849881cb 0x4361f984ad07f9) (w 0x394041821b030a 0x154182804b0a6a 0x1b456c40e58002 0xffc141835706e2)))) (q (q (q (w 0x1b9c40680130af6 0x3414180ef06a2 0xb4126880c80db 0x49e3798695047e) (w 0x1f0c0368881146a 0xa0c2de8189001a 0xecc07283bf069a 0x25e40ad827c80db)) (q (w 0x229c314854f051a 0x2b643458691158e 0x6fc14e85210026 0xbc41bb885a8027) (w 0x4c01b812f81d6 0xefc077834d048a 0x3940368283065e 0x2dcc1bc40138766))) (q (q (w 0x52e26b801280db 0x53e1948485100d 0x207c0a7814b1101 0x41d987c30462) (w 0x394009835503fe 0x172c099881e8027 0x3c424c88810676 0x3962de825509a6)) (q (w 0x39437986950585 0x202078c3b3053a 0x152c04585ed010e 0x6fc00980f101f6) (w 0xecc14185bd0002 0x177c1f5881e8103 0x121437687250bd2 0x20444085550b96)))))) (q (q (q (q (w 0x341c080e5065e 0x4c00083a9048a 0x2061d982830b7a 0x106a043c3511559) (w 0xa141ad80430a9e 0x2b642208a69158e 0x2032045c29f0b7a 0xcf440f808b025e)) (q (w 0xd34043832f144e 0x4c00682830752 0x172a045c3b30102 0x3962de8881024e) (w 0xcc40c484850149 0x264c44080e50aaa 0x143c14185bd0752 0x41d980810116))) (q (q (w 0x1b41c740138026 0x206365801280db 0x22e12287d70025 0xd54118814f103d) (w 0x204045800d1102 0x4e1d980010026 0x6741a8824b10c5 0x341a18381144e)) (q (w 0x41d98283037e 0x59416e40818026 0xcec1bf8393080a 0x954454408b86e2) (w 0x3c6045881e81cb 0x22044cd868b01ca 0x16f4269800d0702 0x2202072c283037e)))) (q (q (q (w 0x49e14183811336 0x17a403280690269 0x2274392813d09ce 0x1a4c348888d0c56) (w 0xb3c242817b017e 0x22043c481270aaa 0x6fc2de84d30702 0x3940068283065e)) (q (w 0xecc00980010102 0x94c424881e80cb 0x4c1d9818f037e 0x3c2034c0650506) (w 0x15541988ac7053e 0xeea040c00d1102 0x2040068881090a 0xa0c032850f00d2))) (q (q (w 0x135c032c0010766 0xe5c0c6837880d3 0x39610a8081871e 0x3c615283590e9d) (w 0x15542dc84d316b5 0xcd41c085c70766 0x91417d80e5090a 0x34440800100ca)) (w 0xdc41ea40e580d2 0x19412280e5103e 0x1cb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15301853280),(1,16644497448),(2,7969853715342888673376),(3,1327236),(4,11363757329598631878676),(6,249),(7,732891939054808183502251802629),(9,1026904836136558637),(10,93091900318792670742028313),(11,2353017036080757964170407656497157),(14,1026921330622857244),(15,5111635217072300111910552776056861),(17,68916151262428047923216412),(18,8707709982336936607788),(19,421999318527324428910976934802314416668708),(20,3457018417376734261557510067379293882184417284),(21,972882533141168224),(22,93096438528637058482602029),(23,8707705466091985436716),(24,127558718431328),(25,819747499547271221),(26,11363433064927097757716),(27,1490998),(28,15517774084421640851061428696086759186982749984869396569628678),(29,29319144589005041095122969),(30,552187755378171936425761931292),(32,102263104725047),(35,2089325886056593492402328156897286),(36,2072678),(37,12282306713),(38,8560118005451669413932),(39,1044945627757355141),(41,104465954095200),(43,74960411425631816046198952),(44,900803498022609028),(45,900812294115631236),(46,900812294652502148),(48,38388006724525521826562084),(49,742796666782169733297973993489),(50,1026919679543533613),(51,28683330122368432716989370272080975888956438888477),(52,1139536058506862637),(53,212522434562944746281378621978594027842483066687766532),(54,103366442295422),(55,79724055724060),(56,100059115315228),(57,77524495597596),(58,15772459110),(59,74962034739098205710286876),(60,918813498284212253),(61,100617461678124),(62,918811848412078109),(63,427415755685924351888863206407067406483460),(64,103366442074140),(65,70124745022647047518486631),(66,1823983139865886726),(67,16980574236),(69,12550389788),(70,15906611296),(71,515038673682712512583257096288),(72,102816619429932),(73,11678236816),(76,8117414157133010927643),(77,3501625355282530543905063475485596065275813909),(78,99135754527523827993550865),(79,8744752096419286868064),(80,8518879457902032893578851840794653),(81,589329583776905051226273276001),(82,2535588435190407518493646237638701),(84,118761014427744),(85,404276223199129722869542575495968685531161),(86,589388335057454952133867926710815362842630),(87,108202919603130170765549609),(89,292180448849430019954954149907),(91,101166747484223),(94,52178487109482210287288256334559297576),(96,104460047450140),(98,125906363785364),(99,10268876828),(100,12147957804),(101,1031445275443667077),(103,10000310300),(104,12147925020),(108,905323041172480096),(109,38387453520383135023816745),(114,1026889991185604648),(115,6288235307460345269194200354848786),(116,11400659858483430514741),(117,12282355838),(118,7010609527556194172972),(120,65803073593366065272345363564579569668),(122,309516143387771241327747211289),(125,107598678076772488548261924),(126,1015904),(127,12282404892),(128,93091568020693064557502484),(129,693274532735181255908597637128),(130,16980476091),(131,102816686481452),(132,15237582625815017250869),(133,20273120547286420528910075673291669529),(134,855780147072057441),(135,3501389877225516240667385718849260093448437764),(136,343038525044606716566057147367640258682909),(137,720655664368648288),(144,37782658384515667086123034),(145,14499546182396724600850),(146,66497856775236931906011164),(147,93096586386331262720999460),(148,100616052613246),(149,5940563244048148340765),(151,12282175614),(155,21103685198273035725521273528028381229),(159,2535568626940742411780187251712041),(160,88521089064988),(161,12819325072),(162,1396185707433091110),(163,121506437898268),(164,12148056108),(166,104466155257900),(167,309516143387879329917827358749),(168,8117414157133414563868),(169,9298010295745848385565),(170,8117414157133011845148),(171,10330573032681254363144),(174,1396168114978594847),(175,102816082649132),(176,124825059142337090847719446),(177,57430765657768960929833112),(179,10805313564),(180,138555109056565),(181,120959768772704),(190,1387177408666705956),(191,93096623014071848424349721),(192,14831845404),(193,10805829660),(195,10805829728),(196,10805780508),(197,88520954478620),(198,10805714972),(199,2072604),(202,10805780576),(203,10805715040),(208,1072085694880660881898079551523),(209,1067474621212041312),(211,127243427479589532511674404),(212,9150616484391817625732),(214,15237474508084322050083),(216,107598678076773038303813667),(217,69289254775345396797268643085476577324),(222,89464348029135995418124293),(224,846777897162473512),(225,107598235323386771469148165),(226,1328620170230988866),(227,99517145047142),(229,99516876611628),(230,102815276302364),(232,12683935772),(233,314467903544854217831882334249),(234,125905424130092),(235,136352059793448),(236,1031425481885687944),(237,136354811158693),(238,103366240804908),(239,125906430894124),(240,104466155307036),(242,16912474209),(243,8412471993069535789101),(244,130870499883650226267070484),(245,12751716454),(249,104465886814304),(254,12147064860),(256,10847144912193109418018),(257,99135939067030405934293000),(258,15571132621),(259,1116993874805727394),(260,96218610196582),(261,855785096552431768),(263,762646021880525226565028782100),(264,100617059360870),(265,136351588909096),(266,12685058076),(267,819747502366670951),(268,8456552511),(271,103367511432038388519591961),(273,12550840364),(275,89465565527788645486297129),(284,20273120547286420528783959489622868003),(287,93091900318792670742159401),(288,96218744381484),(289,240182432731419742480669843481),(290,1376296),(291,1071986469458173996),(292,129205167022124),(295,837765199679471661),(296,125906229469350),(298,974901),(299,104466155307052),(301,130855373619302),(302,6936813541310772273248),(304,120959769190496),(306,591770401612141241859758727209),(309,846779545692618896),(310,130304812818476),(311,846770199441014828),(312,1062952877562298412),(313,1062942981554798636),(314,1062952877562101804),(315,1062952877159448620),(317,100067638763639),(319,274842637620885214372311384068),(320,104465953923168),(321,1474612),(323,89464347776934416151158801),(325,999920074293911648),(326,11437445226701668032534),(327,104464275980384),(329,4848075321335879811939093366120551),(333,1807988108997664309254),(336,571705783110007650069555928781512308211716),(337,138555109138529),(339,20273120547286420528941609119168143410),(340,130857723044009),(341,129757942767718),(344,1387141674136010772),(346,102816686710880),(347,100617461432348),(348,824242304826982496),(349,136345952133193),(352,136351522463861),(354,125357748199465),(358,103365435662432),(359,37782732347140044107456557),(361,20273120547286420639640087409239408678),(362,71334150475615392902774813),(364,1941733),(367,103366375415934),(368,8456552545),(370,11364005052866367823897),(371,16980467756),(373,103366375415904),(378,93096438515141102403026964),(379,11363433064927097757721),(380,1639370194458206252),(383,71333338724297258704887852),(384,2072672),(385,38388006913697047275544621),(394,12819292304),(398,972882535154655328),(399,30829600855720030204313616),(401,860288144880377952),(402,2150158270166174214993048353546246),(412,12685107244),(413,12685107228),(415,107599010100150317097713700),(416,67),(417,1245208),(418,8052879218775196961843489800429574),(419,12685058092),(420,2064508),(421,9150048971457422499865),(422,7),(423,63144090313632827376165986556711247892),(424,16980090908),(425,72241435226220261983371360),(428,14610105065593773359110),(431,314467903286725916983684456495),(433,1416255228240521081060069900640596089167446022),(435,38083487868848175575072774),(440,12819325054),(441,107598382910851808959569965),(443,12819292286),(444,12818972798),(445,12819095678),(448,16643440680),(449,93091568025197764837482537),(461,104466154782748),(465,1459221259950268420),(466,12913153249393756520478),(467,1876169),(468,1638472),(469,129208186880102),(470,15705350341),(471,7416419872882147139680),(473,1867876),(478,1630311),(480,1139541563380900010),(482,1071975472059695200),(485,1116976276981882953),(486,110512260775980),(487,1941548),(492,136355482533990),(493,11678261344),(494,108202919607636519910039593),(495,37781219506949420203843606),(496,37783211994021603576291348),(497,842274297670213728),(499,16040050790),(500,1824016129241743426),(502,14456693229382109350876470473903882244),(503,16040943742),(505,16040452222),(510,130856783429758),(511,15973466238),(515,14966571135),(516,2068969203979851894350259825983492),(517,1396149973036736550),(518,8670974138864884252716),(519,2251609940124593074092594436579367),(520,38388006724525521289560086),(521,3800421132487614603289),(522,1076488965479981159),(523,14564270176),(526,123615100264523036400721926),(527,14832738332),(528,16980090924),(532,3995921926653327789000255674400809),(533,1513262256791060496),(536,14027432032),(537,127557107327020),(538,14027399264),(540,8154348190872022229128),(541,14026940512),(542,941364485729419361),(543,16644014176),(545,16711753830),(546,1648386740299612203),(547,129753714507878),(549,12147064856),(554,6936795525814294937752),(555,8707786544079618539548),(558,122058542399599),(562,14563876960),(564,972885281919991836),(566,13245226167368030019657),(567,812120101642940573180854738952),(569,16711606368),(570,2353026940507877269878270799003689),(572,2072781),(573,129757741711529),(580,32040076413534073833144348),(581,14832738400),(588,103365435662364),(590,2072796),(593,3813600311999395485091287276325446339843457030),(595,12913288357382577635358),(600,125907236102188),(604,11585127268431583174698),(607,977396030454030432),(610,990910679237263456),(611,999920078052524128),(612,999920078052130912),(613,999920077515260000),(619,2072757),(620,31133492715769044853112836),(628,180759195041015678651917811721),(630,129207985578148),(631,15571132580),(639,11678261401),(650,15638241382),(652,4706036548646205154048640199483489),(654,15638012006),(655,15637749862),(656,11363649245956488470569),(684,136351589875861),(688,15906725932),(690,12148088997),(696,15906480172),(699,139104127393836),(700,9298226494919463764013),(706,16040943718),(716,314463369556517323107945578504),(725,125906699329684),(728,1032479775680835256241600561188),(761,4381495701185263034733794614706308),(762,130855642210348),(765,139104865829085),(776,22972247214591635689095172),(777,14499438098204019703812),(779,14647012050793696116740),(783,15089733908562725355524),(784,1841997538375368710),(785,110511723954272),(787,1783450743219552262),(788,3481897),(789,3514653),(790,29017208385589903601303558),(791,3547417),(792,15237560108917600305202),(795,139100503080984),(796,1765436344710070278),(797,15237235799160585879571),(802,124825206662251983023669283),(803,15532708014096953131058),(810,3514649),(812,534975058430475924070153993122502391513094),(813,855787295844098092),(814,3416349),(816,3547421),(817,15369412761),(821,3514697),(824,3252519),(825,99516070756396),(828,309516445692932055387276156969),(830,3547433),(833,3481901),(834,3547437),(835,3416379),(838,1917132),(839,11437512782895236112425),(842,3547445),(849,3383611),(850,1769972933713297474),(852,3547451),(855,100067035111527),(856,13221798050),(863,12616982561),(865,1783483732595408962),(866,103366643753113),(867,8560320675682312200325),(868,1837526928123854914),(870,217895582757038166813528195080),(872,3383639),(878,103366643703852),(879,139104060407852),(881,138549337817212),(883,12617965721),(886,3449189),(887,3121509),(890,3383655),(898,1396149973036736534),(899,89464348029142593159110664),(900,761192459732680849),(901,2353014551736796622497457537097753),(904,55617303037778584380014728),(909,15938450802129624555590),(910,89464237222574612355031048),(912,3416445),(917,3383679),(918,460552082362762192734887796758),(925,103366240927788),(927,100617462030484),(928,1116985073611890761),(929,2535603288355037357259617449910313),(934,94905178115550792137392154),(936,262470491963644309505084358662),(941,8560280160880468738144),(943,16980082784),(945,16980025440),(946,574473093789347041392054009901),(947,14462819345579271913478),(949,828762947690102886),(955,100617461989420),(958,51509978324425546537373823031492870148),(959,15237474527328661594185),(963,11363716799401008857117),(968,1058449277532266540),(982,2072620),(990,130857588367404),(992,125908041408556),(997,129205166456876),(1003,12148088985),(1004,16711589932),(1007,309511609399357786510797807641),(1010,262473817026188621641226010630),(1025,14056905430107817541668),(1036,972877036053012630),(1039,1523770),(1044,2352977417766858429740411802296340),(1046,130857722781798),(1053,103366643875936),(1063,136345415131161),(1066,129755862343776),(1093,3416373),(1094,3449141),(1096,2150123604822501335320604474130436),(1098,11437661434119002185778),(1102,3481957),(1107,3383607),(1113,1387177408666705940),(1123,100617461989524),(1124,93091568025196665124528169),(1125,104464947339417),(1132,12550856885),(1138,217903743338447538825491324948),(1140,11437841569857290018857),(1143,120959769247840),(1144,16979329068),(1146,12618036870511575359561),(1150,16644325508),(1151,15571067088),(1153,703187724824866011978448142348),(1156,14905446618409539559458),(1167,1396185707433091094),(1169,11363716797201985601556),(1179,1139539913710534820),(1194,1117018063993380901),(1196,94905362591999278646181930),(1197,812120101421584147896101838865),(1198,136354811256997),(1199,15385327715187983556658),(1208,11363757328498919055396),(1211,89464311009554755215458312),(1213,11437445230550093021225),(1214,11363716799401008930857),(1215,11437373172956055093273),(1219,125907840041101),(1223,12349341759),(1225,2039961),(1235,2352977409606350870395089460559880),(1242,92369782481033),(1252,107598678076774687773073444),(1256,2535588435190407518493646237638692),(1257,11437841569857289994281),(1268,11437445230550093045801),(1270,2072813),(1276,2580789),(1282,13208364209366676987945),(1285,124825391170226766032961571),(1290,703177749821777115434740514833),(1296,101167352037528),(1298,107599010086637867270250537),(1299,2072764),(1300,13134568225872584024105),(1303,11621998270470528188466),(1306,13134644787066249257001),(1309,103366375415972),(1315,11437512782895235981337),(1318,15237542078024470020118),(1319,777463219196383572383053897751),(1322,107598678072269438676475945),(1323,703177749821822150881258446868),(1330,1117002665797935145),(1332,2353014551736796622497457537097736),(1337,272378244514438206082985115689),(1344,11400637341586013569074),(1346,84628386370166254490329113),(1347,15237474524030059487254),(1348,124825944770730453016961049),(1354,11437553339481406758953),(1359,309521885859327508242703425577),(1366,16980574396),(1369,104466222637083),(1379,32644797613770723155132457),(1385,11437373172956055117849),(1388,31133566376635756515336233),(1398,84628386433217749590450201),(1400,9150616505835381342361),(1401,16644915404),(1415,1071986466102780069),(1421,287228385538451353318900080665),(1424,93998483759847569669636138),(1426,11437512780695071825939),(1434,7969930299079092404295),(1435,136343133036567),(1459,886400735498763035595321499689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x207c0d6861701e1 0xa1c59281bd0116 0xb7c01b85c703ee 0x6dc1a68341042a) (w 0xffa078c8a70a1e 0xdc446c803704ca 0x19f4078814f103e 0x39451a86e90de6)) (q (w 0xd0c44085b90aaa 0x4c00083b3001a 0x1f0a009c06900ca 0x2032c3050612) (w 0xc42009c01305c2 0x1a61ab838b0132 0x96a04cc1d10931 0x4c3d640e587ce))) (q (q (w 0x74404040f18692 0x1dbc18387888103 0x4c040806580ca 0x8cc13684468267) (w 0xfcc2cd40838106 0x1a6444a8708826b 0x9541f081b3016a 0x7e4448414b853a)) (q (w 0x227420583110386 0x1a2c34888a70d46 0x1c420a7c4d3053a 0x154c0a78009016a) (w 0x12142dc814b0a9a 0xdec1ab85df0666 0x144041851f0a16 0xea4036839506f2)))) (q (q (q (w 0xde402880830a6a 0x1b41a68341072a 0x432028c107103e 0x14427f81850712) (w 0x9141c0800300da 0x41d98065001a 0xa0c1a180f10026 0xa6c38340518266)) (q (w 0xb14058815909d2 0xc44382840b0752 0x18a407285df0d1e 0x207c04a88a70d46) (w 0xde4345869115b2 0xe4c290835706e2 0x3c400983b30066 0x1d844178255043a))) (q (q (w 0x7440c4880d053a 0x143c07240658026 0x19a036c3b3058a 0x9c0fb81ef0432) (w 0x1a3c2f4854d0aa6 0x6ec12a85b90bbe 0x4242829d105e 0x18a434586a3114e)) (q (w 0x148444687250d22 0x4c1d980f10666 0xfcc14a408380da 0x7ac02b821702be) (w 0xdc4086c3390cb6 0x8740098083103e 0x194041c80d0506 0xa0c028830905e2))))) (q (q (q (q (w 0x4c04040658686 0x4cc09780828267 0x14403283431326 0x1961e782a880a3) (w 0x2d418889f905e9 0x1bc0928155022e 0xfbc5878276824b 0x49420f8af3079e)) (q (w 0xd5c1bc838b00de 0x177c14e81d10b72 0x496045881f064e 0x166c21e822908ad) (w 0x74400083cf0b3a 0x24c1f980650026 0x4941c98183031a 0x3412283810006))) (q (q (w 0x4c0e883b301e2 0x24a032c0130102 0xe4c0c1818d01d6 0x3bc18580eb86ee) (w 0x87400981d100a2 0x23f2032c065001a 0x19404040cf819e 0x50418d40658026)) (q (w 0x19545768862824b 0x3401b82f50d26 0x4ce05f83330b72 0x8f4381844509f1) (w 0x224435281f10c8a 0x1bd412a829f023e 0x3400181328283 0x52e0a6881e8267)))) (q (q (q (w 0x194099800d0105 0x1441d9800101e2 0x139400881408107 0x153403680e509a6) (w 0x16e42ef83e1069e 0x1c94348889d0d16 0x240c2428139111a 0x6ec15886930c56)) (q (w 0x407883330766 0xddc0a5834d0682 0x45c12183a90106 0xac4349862b0272) (w 0xecc00981330376 0xccc000848502f6 0x14403280bf01e2 0x4c0fe80118506))) (q (q (w 0x4c225801080a3 0x70417d824480cb 0x20e0098011068e 0x18a41a781bd00d5) (w 0x1a6434e865d0e42 0xcb42dc81f712f6 0x2bca035c2a50bbe 0x1e4403583e70bea)) (q (w 0x2d42ac819b0396 0x2543ec8761105e 0xdc41bc881f0e76 0x1ec01b834706ae) (w 0x2242035c17b090a 0xd3c0de85e90a9a 0x198433e87210272 0xcb42dc86fd0dee)))))) (q (q (q (q (q (w 0x1ef409540958bbe 0x28142bd83fd02ca 0x1d8441780ef012a 0x2d40fb817b090a) (w 0x1f642ac87910336 0x25432d881e812b 0x1cec3ec8559057a 0xe4c1c7807b006e)) (q (w 0x20c036805100d6 0xecc00080f100ca 0x7ac0098011068e 0xecc036805100d6) (w 0x4c00880f10002 0x1dda000c08300ca 0x183400040118292 0x1460c783490027))) (q (q (w 0x19bc05881590245 0x229c35180bd123e 0x4843458477046e 0x25c418182cf00c2) (w 0xcc414e83b3037e 0x218a032c00106ba 0x1b141ab834315a6 0x207c453839b0676)) (q (w 0xea44b880650d16 0x1440b3818111de 0xe0414e818f0692 0xa0c0df800d048a) (w 0x63c1a440518766 0x11a4038842880cb 0xecc2de8465003a 0xa1c4c7877c803b)))) (q (q (q (w 0x1a441d088a70c52 0xc2c11f84750d16 0x9541a0803700e2 0xcc42aa81bf0b7a) (w 0x1ae1a1821d0506 0xa7c40f836b0735 0xcc42aa8ac700db 0x35c05c863a80e3)) (q (w 0x122418f840908ee 0x1c7452a81b1052e 0x18a444e82870442 0xe841cf868b0d22) (w 0x1140df84751192 0x16f41988555014a 0x1ac165807100da 0xea4162801d0686))) (q (q (w 0x4c0b3818111de 0x1554028834d0682 0xa0c03283310766 0xef4027401d801a) (w 0x13e29a80550eca 0x43c098839f0141 0x1ba437686a30622 0xecc269813701f6)) (q (w 0x43a028c0010bc2 0x1442ab854f145e 0x143401c89230186 0xd04182804f0752) (w 0x6fc2de8255069a 0x134c180801d065e 0xa7c2f083b30092 0xe041ae82450506))))) (q (q (q (q (w 0x3a40bf40398002 0x16f41c080390686 0x207c1d9804909a6 0xd240008aad067a) (w 0x74c1d940398506 0x16f4074404f8002 0x1461d9800109a6 0x8dc03f83610c4d)) (q (w 0x1a1404d861700c6 0x1ba437986a3035a 0xcbc1d981bf1452 0x30c14f80010bc2) (w 0x8e430840558176 0x4243744065877e 0x1542ab806509ca 0x14408080c30176))) (q (q (w 0x134c0df85bd04aa 0xecc28780010bc2 0x1540f486f280a3 0xecc0df85bd1452) (w 0x218c24f82a680ab 0xe402883a90576 0x134c40f85e1053e 0x2ab41808049067a)) (q (w 0x9541a683410002 0xa0c00e83b30b7a 0xb3201cc00d0692 0x17941828013003e) (w 0x134c5408126803f 0x17940df85bd04aa 0x42ec8381053a 0x1261d982830072)))) (q (q (q (w 0x7401c801f0489 0x126c10f8862803f 0x17f422940518992 0x11644318b1b01c2) (w 0xeac2bc406584aa 0x10c41ed82090556 0x4032875b00a2 0xcbc1d985bd04aa)) (q (w 0x11f40b583a90a3e 0x1a2c30683030da2 0x12400f8343024e 0xa0c0df82450702) (w 0xe41d985e5003a 0xb41f1401f8002 0xbdc11f8789006e 0x1bcc242881f0d2a))) (q (q (w 0xd0451a8a9f00aa 0x155419785bd069a 0xb600085d90766 0x12605483d90789) (w 0x1802028c465032a 0x1a943b3840b081e 0x13240318a550936 0x1a0439888a7113a)) (q (w 0x1a4423e8481090e 0x8fc09f81a70d16 0xcbc0df85bd04aa 0x42ec83b30aaa) (w 0x7cc1b5815280ab 0xb1402a40658dce 0xc0c23e816b08ca 0xecc0ca8065006e))))))) (q (q (q (q (q (q (w 0xb42f2834d0682 0x7401c801f0026 0x58202ac0010506 0xd940ae80dd0232) (w 0x19c43a8820102ea 0x1c743f286c3052e 0x6c452a83730442 0x5ac1d482c5008a)) (q (w 0x17a423e8481090e 0x1a0c44e872500c6 0x1a4444688a70c52 0x1541a182e50d16) (w 0xd0400f802d0026 0xcbc0df85bd069a 0xecc2aa8283003a 0x3400080390bb2))) (q (q (w 0x7e1a886e6803b 0x72016c3510ebd 0xe600081e509ae 0xd2202ac00d10c5) (w 0x18e01c801d0ec6 0x23bc2638187080d 0x21540d1841700cb 0xe400e8001086a)) (q (w 0x1b63eb801c80d7 0xa0402d816d0009 0x45406c82c70036 0x1b423280cd1032) (w 0x43c4819505fa 0x1601c800d003a 0x23ba02dc4070515 0x192036c1670302)))) (q (q (q (w 0x17641d98a9f08fa 0x91420b84350002 0xe4036833500d6 0x188c024406580c6) (w 0xe4006841700ca 0x50c1b7805a8093 0x384208881f0726 0xdc0a88863022e)) (q (w 0x59c10a818101a2 0x140318001056e 0x16e00e800d0072 0x207c15286470541) (w 0xbec1c081d7056a 0xd042ec8039043a 0x16fc00e800d069a 0x1428680170002))) (q (q (w 0x16e402483a909a6 0x5e02d83b300c6 0x2bc059857d0fc9 0x218c22f83b708de) (w 0x1bd4335881f035a 0x1ba4378848111b2 0x11451a8a9f006e 0x143400b824501ea)) (q (w 0x17641d984d30b7e 0xea41a680050002 0xcd400e800d0092 0x81a00bc06300b6) (w 0x19600682fb038e 0x1b4c31781030b61 0x18bc081406b8db6 0xcd451287430de6))))) (q (q (q (q (w 0x200c2f44071808a 0x1ee2dc8487073e 0x1ac26a82970945 0x384038871d050e) (w 0x117c2e080450156 0x176419a81b700f6 0x1ae1d985550002 0x1c7c35180b7021d)) (q (w 0xcd40db807b0bd2 0x207c2aa80010bb2 0x8440f3800b11b2 0x1dac2ac88c71442) (w 0x1ac01b82e901de 0xd041a6805b10c6 0xb142dc8a55000a 0x9140318a250b6a))) (q (q (w 0xe4006801700ca 0xecc02483a9003a 0x113c25f808e8017 0x79c010801b0d62) (w 0x231c510821107b6 0xba4077876b0ab2 0xb14431806b006e 0x740068065048a)) (q (w 0xd3402483a900b6 0x5c03180050682 0x1bbc00540058072 0xcd4002847d0bd2) (w 0xecc2aa85b900b6 0x1600080630bb2 0x74419c80411635 0x2e00280010642)))) (q (q (q (w 0xccc3ef86bf1635 0x17642dc810a802f 0x134c14e80010b86 0xa0c3c488630766) (w 0x2e00588628037 0x1a200ec5851059 0x8619388b3016a 0x1f2c0a1843315e5)) (q (w 0x222c3438021103e 0xd5c1cb8ad30d32 0x5c0c080c102ce 0x147c005886308be) (w 0xecc2dc83a90036 0x1e2400280010bb2 0x84c1e68283053a 0x1407e800d0702))) (q (q (w 0x5e2b0801c8017 0x6e1828195075d 0x42ec85b90c61 0x761d984d3054a) (w 0x42648171080d 0x28bc033402188ca 0xb4c15281fb03f2 0x11f42f4854d0aa6)) (q (w 0x218c00e871f0042 0x9ec2ec85b909a6 0xb3419080010096 0xa940ca839506ae) (w 0x19cc1828107103e 0x761d980050132 0xea400e801715e5 0x2a400d83410702)))))) (q (q (q (q (q (w 0x340058465032a 0x8a005c00501fa 0x2c12240178316 0x140e880168017) (w 0x6e18e8280802f 0x9bc138857100f1 0xf6c0cb81cb0482 0x77403688ef000e)) (q (w 0x23c4440401d868e 0xce41b580ec8043 0xe600281fc8047 0x82020c0e307d9) (w 0x20ea024c005001a 0xce402dc00d0616 0x18e005821d000a 0x4f403385e71391))) (q (q (w 0xa6c0bc8097069e 0x18c40f835d148e 0x1401b829d03de 0xabc00085d90b72) (w 0x229c1a6834104aa 0x1a4c315868b0d46 0x9e44468725113a 0x1a4431487070442)) (q (w 0x11405f81bb0562 0x12419983430752 0x18e00583b3058a 0x295c14d81791429) (w 0x13540e2820080cb 0x16e42f384e10362 0x120424383b30376 0xfa4484874c80d3)))) (q (q (q (w 0x7c40e1854d1122 0x120403484d301f6 0x8c40f8065090e 0x88413c80630596) (w 0x18ac314889d0e0e 0x1a2c34986910d46 0xea405f80450562 0xccc1a0834d0686)) (q (w 0x1242ec85b9000a 0x2c0dd82c50002 0x87402d40638766 0x115202dc2af0016) (w 0x140e882af043a 0x1a6005806302ce 0xc5421d803d0995 0x1a41c9836b007b))) (q (q (w 0x18c0c081d102ce 0x88c1414063800a 0x1ae002806300d3 0x1954188812d01f1) (w 0x25fc34c869f0d0e 0x11422f80e10b32 0xcb4431835d054a 0x44406806b103e)) (q (w 0x1f6422580391082 0x2c00280630506 0xe600080490bb2 0x16a031c6dd11f9) (w 0x1403480050672 0xf7c2218b3680b7 0x41ae832d009e 0xb542a38af2809f))))) (q (q (q (q (w 0x974245808d0b3a 0x1f641a3801d086a 0x16c40f804f0506 0x140008343006e) (w 0x7601c80490016 0x15ec4da8b3509ed 0x152c1ce859d089e 0x134c2878a29067e)) (q (w 0x105c10e816b11de 0x13e21a81bb04aa 0xe741eb8065044d 0x13e419f83b503ea) (w 0x14742bd84d309ee 0x23447f859d0a16 0x105c21a804f08fa 0x1a2c37a834d04aa))) (q (q (w 0x227431486930c56 0x6ec05f82b10d22 0xccc00583430766 0xa0c011881f0092) (w 0x1401c801d0022 0x6a008c03900da 0xccc290401b85e2 0x8e0a18256803b)) (q (w 0x19a01cc55300f5 0x1a3c300819f0a7e 0x207c1ae8061028a 0x131424d843b0046) (w 0xccc12a80050992 0x229c14e80010bb2 0x74345872b0d46 0x23a43e540498766)))) (q (q (q (w 0x67c033404f84ae 0xd7403081450d1e 0x2bcc2a6804f103e 0xe4024847d13a2) (w 0x20bc4aa82c51082 0x176419985bd04aa 0x229c14e80a90002 0xdc00e868b0d46)) (q (w 0x11940648283032a 0x1400889930042 0xcfa000c3b30016 0x143c0fb8029001e) (w 0x41df805109a6 0x1a444538629113a 0xecc01b801d0d16 0x3244aa828301de))) (q (q (w 0x2c00280210ec2 0x119400d80111326 0x98400b40018022 0x600880010302) (w 0x2e0aa807300c5 0x9d2000c0130001 0x50c049815f024a 0x3e0e88183031a)) (q (w 0x9aa000c0010691 0x92413a806f028e 0x74400580770ac2 0x2c1e7800e8017) (w 0x1b7a005c1cd019e 0x1a3400285770922 0x6002800105ce 0x77c000400589ba)))))))) (q (q (q (q (q (q (q (w 0x8542d58000801f 0x198c000401181a2 0x5e29580008027 0x200dc4f30001) (w 0xec4000401d89e2 0xa62b480008043 0x201cc0050745 0x78c0004049839e)) (q (w 0x1464c38000809f 0x202dc2510001 0x24dc0004061875a 0x1964ae800080c7) (w 0x2033c0cb0001 0x12c4000406995e2 0x1b63e0800080d7 0x2038c1d90001))) (q (q (w 0x1b1c00040738a2a 0x1d603a800080ef 0x203dc4ef0001 0x76c0004083874e) (w 0x25616c8000811f 0x204bc1d50001 0xc4000409b818a 0x28627680008063)) (q (w 0x2052c47b0001 0xf0400040ab8352 0x1600282f88163 0x231a000c2050001) (w 0x12400340b380ca 0x1d43464007918e 0x442000c0730002 0xc4166828100ee)))) (q (q (q (w 0xdac0f04049860a 0x8540328a3a80e7 0x1de09a809280eb 0x8ba049c2910829) (w 0x9c403786af00b2 0x1ac04b82770042 0x404181d1079e 0x1ae047807a8043)) (q (w 0x23e0da836310c5 0x218a05bc18f0545 0xcf440f835d11ca 0x20c4208461144e) (w 0x1e2440680bf02f6 0x2de15180b70506 0x21e043803b0f59 0x27b423c85190149))) (q (q (w 0xc140008083002e 0x30c021807e8173 0x1a1c314803512ee 0x2a5434c869d1116) (w 0x108440f81b506ba 0x2ab414e8351067a 0x20bc420880d0f86 0xa0c05c80830ec2)) (q (w 0xd600082a3016e 0x2de1a8803b0841 0xa0c42080870701 0xd416580830f12) (w 0x69403140878546 0x2240c88439049e 0x2c42ce843d014e 0x12744f682f10106))))) (q (q (q (q (w 0x1dfc000406388f2 0x7c426d81a08113 0xd8431c40bd8002 0x30c05d807f0c26) (w 0x11b4057407f853e 0x2f403f81010b4e 0x1aa404486b912b6 0x18c2bd871b0d2a)) (q (w 0x207c0da829f06be 0x7c19e84210bf6 0xedc24f8aad093a 0xe0443182bb0e82) (w 0x1d8441782831082 0xb2c04180870096 0x7e00082a3006a 0x20418580170041))) (q (q (w 0x18e0e880ea806b 0xe5405183ef0525 0x40418305002e 0x28c1f984fe80ff) (w 0x20c182801700fe 0x9402b407f8002 0x6a012c3710672 0x1aa00dc09500c2)) (q (w 0x1c2c3e14057802e 0x7c01a833100ae 0xb0404188410506 0x440687891102) (w 0x5ec4148862806b 0x203401a8333017e 0x21041e588810582 0xd614187890106)))) (q (q (q (w 0x15e01a801f00c5 0x5dc0ab8a4f01f1 0x120c23f86c880c3 0xc3c11d82590bd2) (w 0x188404286ad06d2 0xa1c112829700c2 0x1a8c32a86290e4a 0x1a2c3498691111a)) (q (w 0x207c0be829f0bbe 0x15c198808b036a 0xb044178761003e 0xb2c14183cb1102) (w 0xd4001804514ca 0x43c480831082 0x4e419c8ab280af 0x194414f865d103e))) (q (q (w 0x5ec01d8a85134e 0x15c1998485017e 0xd40018377008a 0xa0c00f87890796) (w 0x220416080831082 0x1a644af8276806b 0xd5c1bc89e900de 0xa740e883cf0726)) (q (w 0x104431403b8002 0xa5c50588a7051a 0x207c345803f0086 0x6d411f8a690cf2) (w 0x62401dc03b0116 0x20c420882f0ec2 0x4097880d03ee 0x126c22e84fc80af)))))) (q (q (q (q (q (w 0x1bd407388f5076e 0x40fb88a70da2 0xedc05686fc80c3 0x136429e83c707ba) (w 0x7dc10183250072 0x30c05d861f0d6e 0x129c25d40398002 0x4b453983b70786)) (q (w 0xc3c188827f0236 0xd644f486990d0e 0x17a400280390086 0xa7435c86e50e3e) (w 0x30c38086e1090a 0x1600085df0176 0x445389d300c1 0xe415d80048073))) (q (q (w 0x1964012864b103e 0xacc05d81ab035e 0x20bc3b083450012 0x203414e80ef04aa) (w 0x21043a0803300ae 0x4bc03f87c30106 0x220414182c1006a 0x1600083cf003e)) (q (w 0x96309864b0071 0xc4c02f823504e5 0x9408e80bb0276 0x9c0d581b9035e) (w 0x43440f85df0d1e 0x18ac314897b06ae 0x1a4c34888a70d46 0x1d841e780050d16)))) (q (q (q (w 0xa740778255105e 0x15c242880d03ee 0x20c42087410066 0xd4097807f0f86) (w 0x220400f82830582 0x97c09d40058002 0x185c2f4811d0176 0xd9c31385df1416)) (q (w 0x1c94146897b02b6 0x10c14b88a70c56 0x1a2c349888d007e 0x6d411f8a690cf2) (w 0x7dc02b8485000a 0xa743e187410066 0xd4097880d00fe 0x220414188410582))) (q (q (w 0x7c0418761105e 0xfbc2fd40058002 0x2dc3e180170b36 0x17bc04188410506) (w 0x1424e801f13da 0xa340718862804f 0xfc45381ad004a 0x1d841c18a690d16)) (q (w 0xa7c1978255105e 0x2c844f440258002 0x2c411a83ff06ae 0x942d285fb07de) (w 0x1e2405c87c30e82 0x20c420880d004e 0x12740c787ad065e 0x27b4082881f053e))))) (q (q (q (q (w 0x4141801f000a 0x4bc05b8636804b 0x27b42f780250006 0x20c00282831082) (w 0xd2c3e14005803e 0x30418a8020803f 0x1b421d80170132 0xc0400b80488043)) (q (w 0x8b403c82fe804b 0x25c02680310876 0x1b4010804b060a 0x8600083cf002e) (w 0x1da013c32303e5 0x1b421d8379051e 0xd4a018c3cf002e 0x10ec052859f011a))) (q (q (w 0x5c182839506f2 0x2540524035832a 0x1cb41cd81430876 0x218c1db80e108be) (w 0x412a80831082 0xa0c4068789000a 0x412a8a888073 0xe400a868b10c6)) (q (w 0x20343c480831082 0x210400f82c10506 0x440687890106 0xf200ac005087e) (w 0x59c0e880c10016 0xfd4215400b8302 0x11bc1e482870d9e 0x6b43358629083a)))) (q (q (q (w 0x25f434586930d22 0x59c0228073103e 0x40da845f076e 0x88406f80468073) (w 0x19ac31480f7013a 0xac434986910caa 0xcc40da80390d9a 0x218c1db845f0016)) (q (w 0x114532882f0ec2 0x404188410006 0xb043c48283000a 0x18b42bd8b668017) (w 0xf2421283f50b3a 0x5e437a866b08de 0x269c345869302ea 0x24440f829f1166))) (q (q (w 0x2fc0228255079e 0x422f83b70666 0xfd40fa862c8073 0x18a423783c90442) (w 0x1a440ba81790cd6 0x6d410786cd0d26 0x218c1db845f0072 0xc0228a650ec2)) (q (w 0x1416080831082 0x2c1998789017e 0x207a01cc0010506 0x1b3414f81ab005e) (w 0xf3c431845f134e 0x20c4208003008a 0x5cc1418789017e 0x213c366402f800a))))))) (q (q (q (q (q (w 0xe40b9802f036a 0x20c4208003008a 0xccc3c480bf0582 0x54001c2830016) (w 0x17ca005c005087e 0x10ec0b8816f1196 0x20c26484c5080e 0x31c0c08067032a)) (q (w 0xedc1d2401588ca 0x46c08f80db14e6 0x2ec37081af04fe 0x1e1c25c83110186) (w 0x222c3438009068a 0xa7454a835d0d32 0x2600083330bb2 0x92415981ab04e1))) (q (q (w 0x167434c84151116 0xd5c1b6843b13d2 0x207c12b80230672 0xf3c3e187410012) (w 0x210441787610042 0x203414e81950106 0xc04440833302d2 0x1f0a004c001002a)) (q (w 0xccc0048025011e 0x1d84180888102d2 0x20340418841105e 0x14141800b002a) (w 0x65401340098002 0x260058009000a 0x20c4208031003d 0x203400287890012)))) (q (q (q (w 0x954526400b8002 0x49c0d5807a802b 0xc0414180150d16 0x1f0c00b8789166e) (w 0x218c20983b708be 0x20343c480831082 0xc00080050016 0xe00283011102)) (q (w 0x1d0401981f70075 0x20bc3b080350f86 0x20340ca80831082 0x401681691102) (w 0x91c20680688017 0x2a457983ef07fa 0xf3c0ca84650056 0x13ec26d8040802b))) (q (q (w 0xfc45386f5051a 0xedc3458299052e 0x218c11f867914d2 0x22040b48333002a) (w 0x1f0c3a0830103ee 0x21044178761006a 0x2c40682550106 0x2414180050002)) (q (w 0xc0ca81290006 0xe00680050012 0xa002c0930001 0x104c02a40098022) (w 0x4600980028017 0xc2b280a10035 0xea40058245002e 0xdc00083430106))))) (q (q (q (q (w 0x33403282c68017 0x264c005800305fa 0x29c02c400b8016 0x1cfc00280190b3e) (w 0x28402d801700e2 0x2c17480830aca 0x14403e40058006 0x183426b88808027)) (q (w 0x26a00ac00d0006 0x2a1c32780f3016a 0x11840bd804510c6 0x1d41c087891082) (w 0xb8c06a82cb0106 0x5400182e906ee 0x4bc00680010016 0x2102006c00b002a))) (q (q (w 0xe2408940158106 0xc00582eb062a 0x12fc2654017801a 0xc00582e90992) (w 0x113400e4019801a 0x231c1ed8019013e 0x2ac03288fd041a 0x126c2ff8959046a)) (q (w 0x13ec27e85b508a2 0x20c35186d10dea 0xb2c1c085110b7e 0x2c17482b5103e) (w 0x41db8003001a 0xc04d800a8033 0x14c0b183948037 0xa403e8017003f)))) (q (q (q (w 0x6c15f8559003a 0x6435c846f073a 0x11428882e9001e 0x3400182eb0f12) (w 0x874041805d10c6 0x400582cb0702 0x2c174820a8003 0x4c00740198006)) (q (w 0x4e001800b05d2 0x6e00580b30005 0xafc00980170031 0x17400081ed0036) (w 0xb2c1c0821d0106 0x34001800b05d6 0x13c06988c68003 0x2c00180010033))) (q (q (w 0xba40078009066a 0x213c00a800b0006 0x2c23980150f12 0x1c0054001801a) (w 0xae417140078006 0x2c00182e906ee 0x440008009801a 0x2c174801e8003)) (q (w 0x4c00b800d0006 0x17400382bf0dc6 0x1400582eb01fe 0x400680030ec6) (w 0x6400140018106 0x4400480010016 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h64 h73 h88 h96 h105 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1931,Z3237⟩,⟨⟨(R u7 Z315 7),(R Z4165 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),Z2339,Z3530⟩,⟨Z577,Z1435,(R (R Z2641 u113 113) u123 123),Z3813⟩,⟨(R Z782 u32 32),Z1597,(R Z2829 u56 56),(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z994 u28 28),(R u101 (R u71 Z1999 71) 101),Z3328⟩,⟨(R u71 Z362 71),(R u57 Z1244 57),Z2389,Z3579⟩,⟨Z611,Z1500,Z2681,Z3874⟩,⟨Z833,Z1728,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3974⟩⟩,⟨⟨⟨Z158,(R Z4111 u60 60),Z158,Z158⟩,Z1050,(R u106 (R u105 Z2145 105) 106),Z3390⟩,⟨Z454,(R Z1335 u89 89),Z2466,Z3663⟩,⟨Z680,Z1534,Z2722,Z3902⟩,⟨Z883,Z1822,(R u57 Z3011 57),Z3994⟩⟩,⟨⟨⟨Z258,(R Z4142 u107 107),Z258,Z258⟩,Z1098,Z2241,Z3458⟩,⟨Z503,(R (R Z1389 u89 89) u123 123),Z2563,Z3753⟩,⟨Z728,Z1569,(R u120 Z2783 120),(R Z3933 u60 60)⟩,⟨Z909,(R u37 Z1875 37),(R u57 Z3118 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4044,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z950,(R u101 Z1935 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z321 71),(R u71 Z1167 71),(R Z2351 u42 42),Z3550⟩,⟨Z590,(R u96 Z1439 96),(R (R Z2646 u113 113) u123 123),Z3830⟩,⟨(R u96 Z796 96),(R u96 Z1635 96),(R u120 Z2837 120),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1011,Z2029,Z3335⟩,⟨(R u71 Z369 71),(R u57 Z1251 57),Z2408,Z3596⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1508,(R u120 Z2685 120),Z3879⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z1752 106),(R u57 Z2918 57),Z3979⟩⟩,⟨⟨⟨Z178,(R Z4117 u107 107),Z178,Z178⟩,Z1058,(R u106 Z2154 106),Z3410⟩,⟨Z480,(R (R Z1339 u89 89) u122 122),(R Z2482 u128 128),Z3670⟩,⟨Z696,(R u96 Z1538 96),(R (R Z2748 u113 113) u125 125),Z3908⟩,⟨Z894,Z1843,(R u57 Z3015 57),Z3999⟩⟩,⟨⟨⟨Z267,Z4147,Z267,Z267⟩,Z1109,(R u106 Z2263 106),Z3481⟩,⟨Z525,(R u96 Z1421 96),Z2567,Z3775⟩,⟨(R u71 Z745 71),(R Z1578 u32 32),(R u120 Z2791 120),Z3937⟩,⟨Z915,(R u37 (R Z1888 u5 5) 37),Z3183,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4049,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R u101 Z1941 101),Z3317⟩,⟨(R u71 Z332 71),(R u71 Z1174 71),(R u106 Z2372 106),Z3568⟩,⟨Z596,Z1470,Z2657,Z3839⟩,⟨(R u96 Z801 96),(R (R u96 Z1655 96) u128 128),Z2850,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1021 u88 88),(R u120 Z2051 120),Z3341⟩,⟨(R u1 Z398 1),(R Z1309 u28 28),Z2435,Z3620⟩,⟨Z659,Z1518,(R u120 Z2690 120),Z3883⟩,⟨Z868,(R u106 Z1758 106),(R u57 Z2923 57),Z3983⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R Z1072 u69 69),(R Z2191 u41 41),Z3433⟩,⟨(R u106 Z485 106),(R Z1362 u28 28),(R Z2487 u128 128),Z3716⟩,⟨Z701,(R u96 Z1542 96),Z2762,(R Z3923 u107 107)⟩,⟨Z901,Z1857,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,(R Z1124 u88 88),Z2267,Z3501⟩,⟨(R Z567 u28 28),(R u96 Z1426 96),(R (R Z2592 u113 113) u122 122),Z3782⟩,⟨(R u71 Z751 71),(R u96 Z1583 96),(R u120 Z2795 120),Z3941⟩,⟨Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u37 (R u7 Z1973 7) 37),Z3323⟩,⟨(R u7 Z339 7),Z1194,(R Z2379 u109 109),Z3574⟩,⟨Z600,(R (R Z1496 u89 89) u125 125),Z2677,Z3861⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2906 120) u128 128),Z3968⟩⟩,⟨⟨⟨Z154,(R Z4106 u107 107),Z154,Z154⟩,Z1028,(R u120 Z2056 120),Z3384⟩,⟨Z443,Z1313,(R u64 Z2455 64),Z3652⟩,⟨Z675,(R u96 Z1528 96),Z2697,Z3895⟩,⟨Z878,(R (R Z1813 u97 97) u107 107),(R u57 Z2951 57),Z3989⟩⟩,⟨⟨⟨Z189,Z4129,Z189,Z189⟩,Z1080,Z2223,Z3443⟩,⟨Z496,(R Z1366 u28 28),(R u57 Z2499 57),Z3722⟩,⟨(R u7 Z716 7),Z1564,Z2773,Z3927⟩,⟨Z905,Z1868,(R u57 Z3106 57),Z4011⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4157,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1135 7),(R u37 Z2290 37),Z3512⟩,⟨(R Z571 u28 28),Z1430,Z2616,Z3789⟩,⟨Z769,(R u96 Z1588 96),Z2804,Z3946⟩,⟨Z932,(R u37 Z1910 37),(R u64 Z3219 64),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u101 Z1932 101),Z3257⟩,⟨⟨(R u7 Z316 7),(R Z4166 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),Z2343,Z3531⟩,⟨Z579,Z1436,(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨(R u96 Z787 96),Z1598,(R Z2830 u56 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z995 u28 28),(R u101 (R u71 Z2000 71) 101),Z3331⟩,⟨(R u71 Z364 71),(R u57 Z1245 57),Z2394,Z3589⟩,⟨(R Z621 u5 5),Z1505,Z2682,Z3875⟩,⟨(R u65 Z840 65),(R Z1734 u42 42),(R u57 Z2914 57),Z3975⟩⟩,⟨⟨⟨Z160,Z4112,Z160,Z160⟩,Z1051,(R u106 (R u105 Z2147 105) 106),Z3397⟩,⟨Z457,(R (R Z1336 u89 89) u122 122),Z2470,Z3665⟩,⟨Z682,Z1535,(R u101 Z2729 101),Z3904⟩,⟨Z884,Z1825,(R u57 Z3012 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z261,(R (R Z4144 u60 60) u107 107),Z261,Z261⟩,Z1101,(R u106 Z2260 106),Z3460⟩,⟨Z509,(R (R Z1390 u89 89) u123 123),Z2564,Z3756⟩,⟨(R u71 Z736 71),Z1571,Z2784,(R Z3934 u60 60)⟩,⟨Z910,(R u37 Z1879 37),(R u57 Z3123 57),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z952,(R u101 Z1938 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z322 71),(R u71 Z1169 71),(R u106 Z2366 106),Z3563⟩,⟨Z593,Z1444,Z2647,Z3833⟩,⟨Z797,(R u96 Z1638 96),(R u120 Z2839 120),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1017 u88 88),(R Z2035 u56 56),Z3337⟩,⟨(R Z386 u88 88),(R u57 Z1253 57),Z2418,Z3610⟩,⟨Z652,Z1509,(R u120 Z2686 120),Z3880⟩,⟨Z864,(R u106 Z1753 106),(R u57 Z2919 57),Z3980⟩⟩,⟨⟨⟨Z179,Z4118,Z179,Z179⟩,Z1060,(R u106 Z2156 106),Z3424⟩,⟨(R u106 Z481 106),Z1341,(R Z2484 u128 128),Z3674⟩,⟨Z697,(R u96 Z1539 96),Z2753,Z3915⟩,⟨Z895,Z1844,Z3098,Z4000⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4148,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1111,(R u106 Z2264 106),Z3483⟩,⟨(R (R Z541 u73 73) u107 107),Z1422,(R (R Z2588 u113 113) u122 122),Z3776⟩,⟨(R u71 Z746 71),(R u96 Z1580 96),(R u120 Z2792 120),Z3938⟩,⟨Z916,(R u101 Z1889 101),Z3204,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,Z964,Z1957,Z3319⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),(R u106 Z2373 106),Z3569⟩,⟨Z597,Z1472,Z2663,Z3840⟩,⟨Z802,(R (R u96 (R Z1656 u88 88) 96) u128 128),Z2858,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4101,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1022 u88 88),(R u120 Z2053 120),Z3353⟩,⟨(R Z410 u41 41),(R Z1310 u28 28),(R u64 Z2443 64),Z3632⟩,⟨Z661,Z1519,(R u120 Z2691 120),Z3888⟩,⟨Z869,(R Z1761 u97 97),(R u57 Z2925 57),Z3985⟩⟩,⟨⟨⟨Z186,Z4123,Z186,Z186⟩,(R Z1073 u69 69),(R Z2193 u41 41),Z3436⟩,⟨(R u106 Z486 106),(R Z1363 u28 28),(R u57 Z2490 57),Z3718⟩,⟨Z702,Z1543,Z2770,(R Z3924 u107 107)⟩,⟨Z902,Z1860,(R (R Z3102 u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨Z290,Z4153,Z290,Z290⟩,(R Z1125 u88 88),Z2268,Z3506⟩,⟨Z568,(R u96 Z1427 96),(R Z2593 u122 122),Z3783⟩,⟨Z758,(R u96 Z1584 96),Z2796,Z3942⟩,⟨Z922,Z1905,(R (R Z3208 u125 125) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4059,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u37 (R u7 Z1974 7) 37),Z3324⟩,⟨(R u7 Z340 7),(R (R Z1206 u32 32) u56 56),Z2382,Z3575⟩,⟨Z602,(R Z1497 u125 125),(R u120 Z2678 120),Z3866⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z3970⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,Z1032,(R u120 Z2057 120),Z3385⟩,⟨Z446,(R Z1314 u28 28),Z2457,Z3653⟩,⟨Z677,(R u96 Z1529 96),Z2700,Z3896⟩,⟨Z879,(R Z1814 u97 97),(R u57 Z2953 57),(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z190,Z4131,Z190,Z190⟩,Z1083,Z2228,Z3445⟩,⟨Z497,Z1367,(R u57 Z2503 57),Z3724⟩,⟨(R u7 Z722 7),Z1565,(R Z2776 u56 56),Z3928⟩,⟨Z906,Z1869,(R u57 Z3110 57),Z4012⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4159 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1137 7),(R Z2299 u41 41),Z3514⟩,⟨(R Z572 u28 28),(R u96 Z1431 96),Z2618,Z3791⟩,⟨Z771,(R u96 Z1589 96),Z2806,Z3948⟩,⟨Z935,(R u37 Z1911 37),(R u64 Z3220 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,(R u101 Z1933 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4167,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),Z2345,Z3534⟩,⟨Z583,(R u96 Z1437 96),(R Z2643 u113 113),Z3823⟩,⟨(R u96 Z790 96),Z1605,(R u120 Z2833 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z996 u28 28),Z2011,Z3333⟩,⟨(R u71 Z365 71),(R u57 Z1248 57),Z2401,Z3591⟩,⟨Z628,Z1506,Z2683,Z3876⟩,⟨(R u65 Z843 65),(R Z1737 u42 42),(R u57 Z2915 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z161,Z4113,Z161,Z161⟩,Z1054,(R u106 (R u105 Z2148 105) 106),Z3401⟩,⟨Z477,(R (R Z1337 u89 89) u122 122),Z2476,Z3666⟩,⟨Z685,Z1536,(R u101 Z2736 101),Z3905⟩,⟨Z891,Z1840,(R u57 Z3013 57),Z3997⟩⟩,⟨⟨⟨Z264,(R Z4145 u107 107),Z264,Z264⟩,Z1102,(R u106 Z2261 106),Z3469⟩,⟨Z512,(R (R Z1391 u89 89) u123 123),Z2565,Z3758⟩,⟨(R u71 Z740 71),Z1572,Z2788,Z3935⟩,⟨Z912,(R u37 Z1880 37),Z3158,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4047 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u101 Z1939 101),(R u64 Z3267 64)⟩,⟨(R u71 Z330 71),(R u71 Z1171 71),(R u106 Z2367 106),Z3564⟩,⟨Z594,Z1447,Z2650,Z3835⟩,⟨(R u96 Z798 96),(R u96 Z1644 96),(R u120 Z2841 120),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4093,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1018 u88 88),Z2048,Z3338⟩,⟨(R u1 Z389 1),(R u57 Z1254 57),(R (R Z2430 u107 107) u109 109),Z3611⟩,⟨Z653,Z1510,Z2687,Z3881⟩,⟨Z865,(R u106 Z1755 106),(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨Z181,Z4119,Z181,Z181⟩,Z1064,(R u106 Z2161 106),Z3427⟩,⟨(R u106 Z482 106),Z1353,(R Z2485 u128 128),Z3689⟩,⟨Z699,(R u96 Z1540 96),Z2758,Z3916⟩,⟨Z897,Z1855,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4001⟩⟩,⟨⟨⟨Z285,(R Z4150 u60 60),Z285,Z285⟩,Z1120,(R u106 Z2265 106),Z3486⟩,⟨(R (R Z545 u73 73) u107 107),Z1424,(R (R Z2589 u113 113) u122 122),Z3778⟩,⟨(R u71 Z748 71),(R u96 Z1581 96),(R u120 Z2793 120),Z3939⟩,⟨Z917,(R u101 Z1892 101),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,Z966,(R u37 (R u7 Z1962 7) 37),Z3321⟩,⟨Z334,(R Z1177 u88 88),(R u106 Z2374 106),Z3570⟩,⟨Z598,Z1487,(R u120 Z2674 120),Z3841⟩,⟨(R u96 Z803 96),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R u120 Z2886 120),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u120 Z2054 120),Z3375⟩,⟨Z440,(R Z1311 u28 28),Z2444,Z3635⟩,⟨Z665,Z1520,(R u120 Z2692 120),Z3889⟩,⟨Z875,Z1765,(R u57 Z2927 57),Z3987⟩⟩,⟨⟨⟨Z187,(R Z4126 u60 60),Z187,Z187⟩,(R Z1075 u69 69),(R Z2194 u41 41),Z3437⟩,⟨Z493,(R Z1364 u28 28),(R u57 Z2493 57),Z3719⟩,⟨Z704,Z1551,Z2771,Z3925⟩,⟨Z903,Z1865,(R (R Z3103 u123 123) u128 128),(R Z4009 u107 107)⟩⟩,⟨⟨⟨Z291,(R Z4155 u60 60),Z291,Z291⟩,(R Z1126 u88 88),Z2269,Z3508⟩,⟨(R Z569 u28 28),Z1428,Z2594,Z3784⟩,⟨Z759,(R u96 Z1585 96),Z2797,Z3943⟩,⟨Z924,(R u37 Z1906 37),(R (R Z3209 u122 122) u125 125),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4060,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 (R u71 Z1988 71) 101),Z3325⟩,⟨(R u7 Z343 7),(R u57 Z1239 57),Z2383,Z3577⟩,⟨Z605,(R (R Z1498 u89 89) u125 125),(R u120 Z2679 120),Z3868⟩,⟨(R u1 Z817 1),Z1712,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z3972 u107 107)⟩⟩,⟨⟨⟨Z156,Z4108,Z156,Z156⟩,Z1034,Z2059,Z3386⟩,⟨Z451,Z1328,Z2463,Z3656⟩,⟨Z678,(R u96 Z1530 96),(R u37 Z2703 37),Z3899⟩,⟨Z880,(R (R Z1817 u97 97) u107 107),(R u57 Z2955 57),Z3992⟩⟩,⟨⟨⟨Z191,(R Z4140 u107 107),Z191,Z191⟩,Z1086,Z2230,Z3452⟩,⟨Z499,Z1384,Z2541,Z3733⟩,⟨(R u7 Z723 7),Z1566,(R u120 Z2780 120),Z3929⟩,⟨Z907,Z1870,(R u57 Z3111 57),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1139 7),Z2329,Z3515⟩,⟨Z575,(R u96 Z1432 96),Z2619,Z3792⟩,⟨Z773,Z1590,Z2817,Z3949⟩,⟨Z938,(R u37 Z1913 37),(R u64 Z3221 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u101 Z1934 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z320 71),Z1151,Z2349,Z3536⟩,⟨Z588,(R u96 Z1438 96),(R (R Z2644 u113 113) u123 123),Z3824⟩,⟨(R u96 Z794 96),(R u96 Z1633 96),(R u120 Z2834 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4081,(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,Z2022,Z3334⟩,⟨(R u71 Z367 71),(R u57 Z1250 57),Z2404,Z3593⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1507,(R u120 Z2684 120),Z3877⟩,⟨(R u65 Z849 65),Z1750,(R u57 Z2916 57),Z3978⟩⟩,⟨⟨⟨Z163,(R Z4116 u107 107),Z163,Z163⟩,Z1056,(R u106 (R u105 Z2150 105) 106),Z3403⟩,⟨(R u106 Z479 106),(R (R Z1338 u89 89) u122 122),Z2479,Z3668⟩,⟨Z687,(R u96 Z1537 96),(R u101 Z2742 101),Z3906⟩,⟨Z892,Z1842,(R u57 Z3014 57),Z3998⟩⟩,⟨⟨⟨Z265,(R Z4146 u107 107),Z265,Z265⟩,Z1107,(R u106 Z2262 106),Z3477⟩,⟨Z515,(R (R Z1393 u89 89) u123 123),Z2566,Z3763⟩,⟨(R u71 Z742 71),(R Z1577 u32 32),(R u120 Z2790 120),Z3936⟩,⟨Z913,(R u37 Z1885 37),(R u64 Z3172 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u101 Z1940 101),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64)⟩,⟨(R u71 Z331 71),(R u71 Z1172 71),(R u106 Z2368 106),Z3566⟩,⟨Z595,Z1469,Z2651,Z3837⟩,⟨(R u96 Z800 96),(R (R u96 (R Z1654 u88 88) 96) u128 128),Z2843,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4097 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1019 u88 88),(R u120 Z2049 120),Z3339⟩,⟨(R u1 Z392 1),Z1288,(R (R Z2434 u107 107) u109 109),Z3613⟩,⟨Z657,Z1517,Z2688,Z3882⟩,⟨Z866,(R u106 Z1756 106),(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨Z182,Z4121,Z182,Z182⟩,(R Z1070 u69 69),(R (R u106 Z2169 106) u122 122),Z3432⟩,⟨(R u106 Z484 106),Z1358,(R Z2486 u128 128),Z3696⟩,⟨Z700,(R u96 Z1541 96),Z2760,Z3917⟩,⟨Z899,Z1856,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R Z1123 u88 88),Z2266,Z3500⟩,⟨Z546,(R u96 Z1425 96),(R (R Z2591 u113 113) u122 122),Z3780⟩,⟨(R u71 Z749 71),(R u96 Z1582 96),(R u120 Z2794 120),Z3940⟩,⟨Z919,(R u101 Z1896 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4057 u107 107),Z61,Z61⟩,Z967,(R u37 (R u7 Z1971 7) 37),Z3322⟩,⟨(R u7 Z337 7),Z1183,Z2375,Z3572⟩,⟨Z599,(R (R Z1495 u89 89) u125 125),Z2675,Z3854⟩,⟨(R u96 Z804 96),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R u120 Z2897 120),Z3964⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1025,Z2055,Z3382⟩,⟨Z441,(R Z1312 u28 28),(R u64 Z2451 64),Z3641⟩,⟨Z673,(R u96 Z1527 96),Z2693,Z3890⟩,⟨Z877,Z1773,(R u57 (R Z2929 u41 41) 57),Z3988⟩⟩,⟨⟨⟨Z188,(R Z4127 u60 60),Z188,Z188⟩,Z1076,Z2195,Z3439⟩,⟨Z494,(R Z1365 u28 28),(R u57 Z2497 57),Z3721⟩,⟨(R u7 Z713 7),Z1553,Z2772,Z3926⟩,⟨Z904,Z1866,(R (R Z3104 u122 122) u128 128),Z4010⟩⟩,⟨⟨⟨Z293,Z4156,Z293,Z293⟩,(R Z1128 u88 88),(R u37 Z2285 37),Z3509⟩,⟨(R Z570 u28 28),Z1429,Z2615,Z3786⟩,⟨Z765,(R u96 Z1586 96),Z2799,Z3944⟩,⟨Z926,(R u37 Z1908 37),Z3211,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4062 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z992 u28 28),(R u101 (R u71 Z1997 71) 101),Z3327⟩,⟨Z360,(R u57 Z1242 57),Z2388,Z3578⟩,⟨Z609,(R (R Z1499 u89 89) u125 125),(R u120 Z2680 120),Z3873⟩,⟨(R u1 Z823 1),Z1724,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z3973⟩⟩,⟨⟨⟨Z157,Z4109,Z157,Z157⟩,(R Z1046 u5 5),(R u106 (R u105 Z2144 105) 106),Z3388⟩,⟨Z452,Z1331,Z2465,Z3658⟩,⟨Z679,Z1531,(R u37 Z2716 37),Z3900⟩,⟨Z882,Z1818,(R u57 Z3010 57),Z3993⟩⟩,⟨⟨⟨Z247,(R Z4141 u107 107),Z247,Z247⟩,Z1092,Z2232,Z3456⟩,⟨Z500,(R Z1388 u89 89),Z2562,Z3746⟩,⟨(R u7 Z725 7),Z1568,(R u120 Z2781 120),Z3930⟩,⟨Z908,(R u37 Z1873 37),(R u57 Z3112 57),Z4015⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4161,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1145 7),Z2332,Z3524⟩,⟨Z576,(R u96 Z1433 96),Z2627,Z3809⟩,⟨Z776,Z1594,Z2824,Z3950⟩,⟨Z940,(R u37 Z1915 37),Z3231,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
