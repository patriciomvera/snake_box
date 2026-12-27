import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436579) (lf 140200551866527) (lf 15638257893)) (node (node (lf 1433745) (lf 94569274638376) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 876623) (lf 130857454665904)) (node (node (lf 87421443301523) (lf 13087801408) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 122609976533143) (lf 16980484285)) (node (lf 12819112095) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3506485))) (node (node (node (lf 9463472261) (lf 14227767303) (lf 9463472261) (lf 9463472261)) (lf 8412526040113757855876) (lf 11806492703664571285536) (lf 16040943843)) (node (node (lf 14026940553) (lf 100067101294636) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 1679557) (lf 2023603)) (node (node (lf 10330573011789929414664) (lf 15033172035) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1387141674136010772) (lf 123709622509781) (lf 1148553160883421374)) (node (lf 88521357631641) (lf 106115557187765) (lf 15101321425) (lf 3195205))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (lf 8486322024707295297670) (lf 1613893) (lf 15906676909)) (node (node (lf 46730922074131) (lf 13087703092) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 15101206733) (lf 7986798679)) (node (node (lf 102815008792731) (lf 15302516836) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503480342) (lf 2056411) (lf 3211529)) (node (lf 8264866511433774596240) (lf 103915996946589) (lf 13134568226422340206628) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 11544002604) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222821) (lf 12027664488512300269574) (lf 16040911023)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 48933972254741) (lf 8523833435)) (node (node (lf 10805813397) (lf 16913186902) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 15101173917) (lf 3195163)) (node (lf 1351717) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 1278087) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 9371810785588751483038) (lf 15638257833)) (node (node (lf 1433759) (lf 105564391079976) (lf 1433759) (lf 1433759)) (lf 1053944579064430763) (lf 1794253) (lf 974931)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 9076770979996205891734) (lf 70927023595583)) (node (lf 14966579355) (lf 102816351084699) (lf 140202699612319) (lf 3424567))) (node (node (node (lf 10000375941) (lf 15033171975) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 7121298999747529801888) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709974640019669132) (lf 1679501) (lf 1859795)) (node (node (lf 88520954929289) (lf 15436636262) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571364) (lf 123709622509721) (lf 70927023611969)) (node (lf 123705863954585) (lf 103916399665325) (lf 6913040483) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 105563317338136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 57727112224777) (lf 11953940565910645915652) (lf 139104127590605)) (node (node (lf 10182981044251920580612) (lf 117659824472116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 16040452263) (lf 1712273) (lf 17114783959)) (node (node (lf 102815008776339) (lf 2064591) (lf 102815008776339) (lf 102815008776339)) (lf 105015642841255) (lf 14967070875) (lf 3244303)) (node (lf 2886000675) (lf 7084401006900703232156) (lf 130307497435301) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 12886179904) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 13356277897) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 16912924726) (lf 117110136283269) (lf 117110136283269)) (lf 12953460909) (lf 14564368595) (lf 17114833147)) (node (node (lf 12684861589) (lf 16913268832) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 16980287645) (lf 3227943)) (node (lf 29140078370853) (lf 106115691405487) (lf 9076870068535266394310) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 12214255623) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 70922862583869) (lf 1908905)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 1794243) (lf 1007667)) (node (node (lf 118209782210711) (lf 16913006656) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 5973401685) (lf 115457138711701987074490430)) (node (lf 1318945) (lf 9224227824150619963546) (lf 9371950412022486253726) (lf 3359035))) (node (node (node (lf 13221798021) (lf 15435874311) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 869299194036617376) (lf 15906726117)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 909391) (lf 2023543)) (node (node (lf 6789122479188201341064) (lf 17047249022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 14564368537) (lf 3195139)) (node (lf 123705863938201) (lf 139100906021037) (lf 15772459235) (lf 3457357))) (node (node (node (lf 9731907717) (lf 116558433779736) (lf 9731907717) (lf 9731907717)) (lf 10920940892388331929608) (lf 15369674949) (lf 9298226494919463764140)) (node (node (lf 99516339626131) (lf 16912908340) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 14430150867) (lf 16577650871)) (node (node (lf 88521223397525) (lf 123159530176596) (lf 88521223397525) (lf 88521223397525)) (lf 135801968320663) (lf 15101288605) (lf 3211543)) (node (lf 12013838499) (lf 35738356244511) (lf 1062975421309026468) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 1695900) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 1044953874766020804) (lf 16040960177)) (node (node (lf 7822230220957683957892) (lf 12482895930) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879653521) (lf 1761367) (lf 17114816747)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 1135026967093543068) (lf 3457321)) (node (lf 55528088969221) (lf 106115691372703) (lf 9076870068535266164902) (lf 3391859)))) (node (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 8412526040113757855906) (lf 11806208975238779502624) (lf 16040960235)) (node (node (lf 9731940489) (lf 126455112319016) (lf 9731940489) (lf 9731940489)) (lf 90673421238057828838834188) (lf 12249124497688531337228) (lf 13651140118577370775602)) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 6510288981) (lf 1148555360443678942)) (node (lf 53330676293657) (lf 35738222026805) (lf 53332287299617) (lf 3408193))) (node (node (node (lf 319495) (lf 17046683655) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 1614019) (lf 130307900350637)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1958095) (lf 974903)) (node (node (lf 7969822190145161576584) (lf 14362992726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579116744491030) (lf 6376087579) (lf 3482023)) (node (lf 106113677861009) (lf 139101174472885) (lf 15772442787) (lf 3539285))) (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402149) (lf 125907840311429) (lf 16040943847)) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 14430134419) (lf 7919698008)) (node (node (lf 10537361557) (lf 139652204838996) (lf 10537361557) (lf 10537361557)) (lf 9076626847213796245654) (lf 15101239501) (lf 3408153)) (node (lf 15235080355) (lf 69823350956087) (lf 61029942616103) (lf 3506533))) (node (node (node (lf 647215) (lf 15302099044) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 1044953874766020744) (lf 130857723298000)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 103367511405016791359471638) (lf 16846119099)) (node (lf 2080595991) (lf 864792845361676440) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 99517145063587) (lf 105015911309487) (lf 57731273498665) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 140200551833775) (lf 128108608659625)) (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 12175328519692063703106) (lf 129757943038128)) (node (node (lf 100615582834835) (lf 12885549120) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 9076798002144061571270) (lf 139105000063164)) (node (lf 14966595743) (lf 94905178115550791936065562) (lf 123710025162911) (lf 3522869))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 106115691421881) (lf 16846282987)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (lf 6936768500368374268044) (lf 15906480325) (lf 2056419)) (node (node (lf 10330573015638421454856) (lf 15033983072) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916265447589) (lf 14564384981) (lf 9408965512754617893054)) (node (lf 106113677910173) (lf 106115557187757) (lf 15101321377) (lf 3342661))) (node (node (node (lf 1630343) (lf 98966247473176) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 46734412128261) (lf 16980484301)) (node (node (lf 29138736029701) (lf 12080242740) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 14027432081) (lf 7986798647)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 1794203) (lf 3227913)) (node (lf 8265006124671624773784) (lf 139100905971885) (lf 13134550210374361710628) (lf 3539287))) (node (node (node (lf 1155085) (lf 12080873524) (lf 1155085) (lf 1155085)) (lf 97318121808009) (lf 15503909063) (lf 17114718383)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 1531272257522515988) (lf 8523833403)) (node (node (lf 10805813389) (lf 139652339056726) (lf 10805813389) (lf 10805813389)) (lf 101717107974297) (lf 16980385949) (lf 3277083)) (node (lf 29139809902627) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 9371810785588483047582) (lf 1908965)) (node (node (lf 1695903) (lf 13087604776) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 1925325) (lf 974899)) (node (node (lf 118209782161559) (lf 123158187999296) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 9076798002144061472918) (lf 115457138711704186634747966)) (node (lf 12819095703) (lf 7010609527555859234970) (lf 140202699579551) (lf 3473719))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 869299194305118384) (lf 1941613)) (node (node (lf 1204243) (lf 13892943916) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 663631) (lf 1859763)) (node (node (lf 119307817394327) (lf 2064451) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 14564384921) (lf 8657838145)) (node (lf 123708011454623) (lf 103916399665309) (lf 7181475939) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 13087473688) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 57727649128457) (lf 14295867589) (lf 139104127590573)) (node (node (lf 86321931657363) (lf 123157382692916) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 15101206673) (lf 17114783927)) (node (node (lf 120409073868947) (lf 17046683727) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 14698569883) (lf 3260687)) (node (lf 6644129827) (lf 9298010295745849426076) (lf 1062977070778040516) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 1278019) (lf 112710479126669) (lf 112710479126669)) (lf 8560081976655523119240) (lf 14564335813) (lf 9372022478413690945710)) (node (node (lf 6641530511650192507012) (lf 139650191573046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686289) (lf 14295916741) (lf 16980599019)) (node (node (lf 12684861581) (lf 139653010145376) (lf 12684861581) (lf 12684861581)) (lf 106115288703145) (lf 16980222109) (lf 3326247)) (node (lf 55528357437477) (lf 106115691405471) (lf 9076870068535266394278) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 125905692565637) (lf 70922862583857) (lf 7449976939)) (node (node (lf 2214731785) (lf 117659019165736) (lf 2214731785) (lf 2214731785)) (lf 59926672416805) (lf 1925315) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 139650862661696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824099) (lf 48934106603545) (lf 115457101795695841518534718)) (node (lf 35736342749209) (lf 9224218816401005428890) (lf 1843297) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 15436144742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 869298094524989600) (lf 16980484331)) (node (node (lf 10134659219) (lf 125355869110316) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 1712335) (lf 1040503)) (node (node (lf 7969714099905612644488) (lf 14227767375) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 15101272217) (lf 3260675)) (node (lf 106113677893777) (lf 139100906021021) (lf 15369789603) (lf 3375445))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331913224) (lf 14295801989) (lf 1957999)) (node (node (lf 117108525670547) (lf 139650057355316) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605713) (lf 14698586323) (lf 70376663875672)) (node (node (lf 88521223397517) (lf 125358553464916) (lf 88521223397517) (lf 88521223397517)) (lf 7010591510958326464662) (lf 16980336853) (lf 3277079)) (node (lf 15235063971) (lf 69823350956091) (lf 1062977070777794724) (lf 3391845))) (node (node (node (lf 918828892453707908) (lf 14228357204) (lf 918828892453707908) (lf 918828892453707908)) (lf 1400875) (lf 972891882010476680) (lf 16040927409)) (node (node (lf 1237015) (lf 13893058618) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 48934106488855) (lf 17114816731)) (node (node (lf 2214846487) (lf 16913317990) (lf 2214846487) (lf 2214846487)) (lf 864792845495992488) (lf 1826911) (lf 3522857)) (node (lf 29140078338053) (lf 140200686117047) (lf 9076870067985174806694) (lf 3539315)))) (node (node (node (node (lf 4630585349) (lf 1597575) (lf 4630585349) (lf 4630585349)) (lf 8412490009117514285188) (lf 11806492703664705601584) (lf 15906726115)) (node (node (lf 14026940557) (lf 16912810024) (lf 14026940557) (lf 14026940557)) (lf 97318390292645) (lf 14027432133) (lf 2056439)) (node (node (lf 48929945346069) (lf 14228676692) (lf 48929945346069) (lf 48929945346069)) (lf 1387141674136125476) (lf 53332287332377) (lf 1148555360443678910)) (node (lf 53330676293649) (lf 35738222026797) (lf 12987084341976450662480) (lf 3440961))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (lf 127005875364007) (lf 1630403) (lf 139104127639725)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 15101206733) (lf 8523800679)) (node (node (lf 7969822190145161560200) (lf 15033172047) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437512784544503578662) (lf 6107586587) (lf 3514795)) (node (lf 123705863905425) (lf 106115557073053) (lf 8634112179769926238370) (lf 3359063))) (node (node (node (lf 10268844169) (lf 16912678936) (lf 10268844169) (lf 10268844169)) (lf 101716705222823) (lf 125908377182341) (lf 17114718443)) (node (node (lf 117108525703317) (lf 12214460470) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 14698569875) (lf 8590786648)) (node (node (lf 103914386186381) (lf 123159664394326) (lf 103914386186381) (lf 103914386186381)) (lf 9076653869361651826838) (lf 16980386005) (lf 3424537)) (node (lf 12013887651) (lf 34638576148527) (lf 57731273252903) (lf 3539301))) (node (node (node (lf 9961593105864873607174) (lf 15436316774) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 1044953874766004360) (lf 130857723297968)) (node (node (lf 47832447049751) (lf 125356808634426) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 103367511432038939215052822) (lf 9372081034554964132026)) (node (lf 4228112407) (lf 1531963) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 125905424130211) (lf 105015911309471) (lf 7047274537) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 10201653272) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 140200551833759) (lf 1908967)) (node (node (lf 1302663) (lf 100066832859176) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 1695949) (lf 1007735)) (node (node (lf 118207768879251) (lf 13893107776) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 8191327264458147414166) (lf 2089087)) (node (lf 10671579287) (lf 105016045559987) (lf 140202833862815) (lf 3359031))) (node (node (node (lf 11074084997) (lf 14362001415) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 106115691421873) (lf 16040943787)) (node (node (lf 14027071633) (lf 105564659515436) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486564) (lf 13758931085) (lf 2056403)) (node (node (lf 10330573015638421438472) (lf 15301640259) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916265447573) (lf 119311441764505) (lf 8658083937)) (node (lf 123705863954589) (lf 106115557187741) (lf 1013431976446263456) (lf 3211591))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 55531042021381) (lf 16980484269)) (node (node (lf 46730922074117) (lf 13893009460) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 1843409) (lf 7986667575)) (node (node (lf 120407060603027) (lf 15436734566) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 14967070931) (lf 3162383)) (node (lf 8265006124671624773776) (lf 139100905971869) (lf 13134568226422339960868) (lf 3211615))) (node (node (node (lf 86321394720901) (lf 12215091254) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160357) (lf 8486466157489704943750) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 11879686313) (lf 12544182333624451366932) (lf 8255266875)) (node (node (lf 12684894365) (lf 125359358771296) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 16980287693) (lf 3326235)) (node (lf 55528088969251) (lf 69823216672799) (lf 108203214782563297027211302) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 9371806279240076607646) (lf 15638241449)) (node (node (lf 1695919) (lf 11274936360) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 1794255) (lf 1007715)) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 9076798001593970114710) (lf 115457138711704186634616894)) (node (lf 14966579351) (lf 9224227824150620029098) (lf 8265145767599913156766) (lf 3506487))) (node (node (node (lf 13221601413) (lf 15301640199) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 869299194305118368) (lf 59930565189677)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 647239) (lf 1728691)) (node (node (lf 101715094462601) (lf 2064579) (lf 101715094462601) (lf 101715094462601)) (lf 828761849185206420) (lf 15101272277) (lf 3162371)) (node (lf 88521223381137) (lf 139100906021045) (lf 6913024035) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 10201194520) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929636) (lf 15369609413) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 5839167571) (lf 16577781975)) (node (node (lf 981871590655615122) (lf 17047347326) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 15101288661) (lf 3326223)) (node (lf 11208532131) (lf 1564735) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 95118293049477) (lf 1597596) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 14027366537) (lf 16040960233)) (node (node (lf 7822122132367603810436) (lf 105565599039546) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 14564368581) (lf 16980599003)) (node (node (lf 6936696433977169445004) (lf 126459138850916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703129) (lf 1135030266031145164) (lf 3375401)) (node (lf 29139809902597) (lf 140200686117051) (lf 8781695141208057757862) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 70922862583841) (lf 7315742763)) (node (node (lf 3288473609) (lf 123156577386536) (lf 3288473609) (lf 3288473609)) (lf 59927477755949) (lf 1925339) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 1597519) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 6510288983) (lf 140204578693311)) (node (lf 53330676293663) (lf 9224227823600260169882) (lf 53332690018337) (lf 3350935))) (node (node (node (lf 73735) (lf 2064391) (lf 73735) (lf 73735)) (lf 127005338443943) (lf 565315) (lf 15906726061)) (node (node (lf 10403094675) (lf 126455380754476) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 1695943) (lf 974951)) (node (node (lf 7969822190145161576596) (lf 14228774996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680279) (lf 1008925627905638552) (lf 3350935)) (node (lf 123705863938193) (lf 106115557138605) (lf 15772475619) (lf 3391829))) (node (node (node (lf 10268778629) (lf 123155503644696) (lf 10268778629) (lf 10268778629)) (lf 97318121824421) (lf 15369543813) (lf 13503516619794991923246)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 14295916691) (lf 8590901352)) (node (node (lf 10805813403) (lf 126458065109076) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651925158) (lf 14698586269) (lf 3326231)) (node (lf 11476983971) (lf 35738356211759) (lf 1892455) (lf 3424613))) (node (node (node (lf 647185) (lf 14362574934) (lf 647185) (lf 647185)) (lf 32438747504683) (lf 1044949476048404616) (lf 16040730801)) (node (node (lf 30238247673875) (lf 116560715481146) (lf 30238247673875) (lf 30238247673875)) (lf 7084346957107568115856) (lf 103367511432038939215151174) (lf 17114816699)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 69825498701911) (lf 3440941)) (node (lf 55528894341157) (lf 140200686117039) (lf 1908841) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 1105999) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 11806492703664705601568) (lf 16846266603)) (node (node (lf 10805715081) (lf 139649252048936) (lf 10805715081) (lf 10805715081)) (lf 103915728511147) (lf 1712333) (lf 2023651)) (node (node (lf 48929945346057) (lf 14362001475) (lf 48929945346057) (lf 48929945346057)) (lf 1387141674136125460) (lf 5973385241) (lf 1148555360443547838)) (node (lf 10625756950164884619280) (lf 33539064504365) (lf 106390194929471083827036192) (lf 3547567))) (node (node (node (lf 1122439) (lf 10470227992) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 1728707) (lf 16980484325)) (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1712333) (lf 8523800663)) (node (node (lf 1270064574955216914) (lf 15034081376) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 11437512784544503578646) (lf 1827035) (lf 3547567)) (node (lf 123708011454617) (lf 139101174472877) (lf 1876069) (lf 3408215))) (node (node (node (lf 11342585993) (lf 139648178307096) (lf 11342585993) (lf 11342585993)) (lf 97318121824393) (lf 8412670172895966150788) (lf 16040943791)) (node (node (lf 99516071190661) (lf 13893025846) (lf 99516071190661) (lf 99516071190661)) (lf 11879702697) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 10537361549) (lf 125358687682646) (lf 10537361549) (lf 10537361549)) (lf 9076653868811560468630) (lf 15101239453) (lf 3490073)) (node (lf 15235113123) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3359079))) (node (node (node (lf 1187975) (lf 2064540) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 647245) (lf 1071986469257216176)) (node (node (lf 84023517438318590189256710) (lf 126456320278586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 122610110881943) (lf 16980599021)) (node (lf 10805829787) (lf 94902964506261946789871642) (lf 123710025195735) (lf 3424565)) (node (lf 99517413499043) (lf 140200551866551) (lf 7047258153) (lf 3416479))))) (node (node (node (node (node (lf 1335429) (lf 1277959) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 7084410014100092207262) (lf 15638257833)) (node (node (lf 1433735) (lf 102265856147496) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 1679555) (lf 974947)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 9076798002144061571222) (lf 70927023726655)) (node (lf 12819095707) (lf 105015911276699) (lf 140202699612375) (lf 3408183))) (node (node (node (lf 13221568645) (lf 14362402902) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 106115691389089) (lf 15772442795)) (node (node (lf 14027202705) (lf 13087637548) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486540) (lf 1941709) (lf 2056371)) (node (node (lf 88520954929301) (lf 15302418532) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 15101272279) (lf 8658083905)) (node (lf 106113677910169) (lf 139101174472891) (lf 1859683) (lf 3227975))) (node (node (node (lf 22541666164741) (lf 102264782405656) (lf 22541666164741) (lf 22541666164741)) (lf 57727112241189) (lf 11953868503918561476612) (lf 15906480301)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 15101206673) (lf 17114783975)) (node (node (lf 120409073885339) (lf 2064463) (lf 120409073885339) (lf 120409073885339)) (lf 101717107859607) (lf 16846151899) (lf 3211535)) (node (lf 8265006124671490523280) (lf 139100905906333) (lf 125909316706469) (lf 3277151))) (node (node (node (lf 95117487743109) (lf 12483526714) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 14027382981) (lf 140203773485231)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 1531272257522401300) (lf 8255135803)) (node (node (lf 10537312397) (lf 126458870415456) (lf 10537312397) (lf 10537312397)) (lf 106115288719513) (lf 14295867549) (lf 3178785)) (node (lf 29140078338083) (lf 106115691405495) (lf 131407143297191) (lf 3244399)))) (node (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 1581121) (lf 15638241449)) (node (node (lf 927837191354318982) (lf 13892911144) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131685) (lf 1925327) (lf 1007699)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 1777753) (lf 115457138711704186097745982)) (node (lf 14966841503) (lf 9224227824150620029082) (lf 9371954918371161129118) (lf 3522871))) (node (node (node (lf 11074183301) (lf 15301927012) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 869299194305052832) (lf 59930162339885)) (node (node (lf 1812111379) (lf 117659287601196) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 778319) (lf 1126035161941164210)) (node (node (lf 88520954912905) (lf 17046683715) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 123709622493337) (lf 3187075)) (node (lf 106113677893785) (lf 103916399599773) (lf 15504023779) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 13892780056) (lf 92918464454789) (lf 92918464454789)) (lf 10920940888539839889416) (lf 13758931077) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 6107603027) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 117661971955796) (lf 981886983952621714) (lf 981886983952621714)) (lf 135802505322663) (lf 16980386011) (lf 3178773)) (node (lf 11476967587) (lf 35738356244535) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 112710479093893) (lf 1278031) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034123400) (lf 15637979273) (lf 16040960209)) (node (node (lf 7822230218758660702340) (lf 13087752250) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460905) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 1302559) (lf 16913301604) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1008926177527169180) (lf 3408169)) (node (lf 55528894308389) (lf 106115691372719) (lf 9076843046387410583718) (lf 3359091)))) (node (node (node (node (lf 1409359877) (lf 12885426183) (lf 1409359877) (lf 1409359877)) (lf 6641602578041397330052) (lf 70922862567457) (lf 7449960491)) (node (node (lf 3288604689) (lf 125355600674856) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307651620) (lf 1053962173398220994) (lf 679987)) (node (node (lf 7896026205551489900678) (lf 1695939) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6863008549520194945170) (lf 5973401625) (lf 140203773386943)) (node (lf 35736342700049) (lf 1548349) (lf 70925010329633) (lf 3375425))) (node (node (node (lf 188423) (lf 2064519) (lf 188423) (lf 188423)) (lf 127005875314855) (lf 581699) (lf 139104127639781)) (node (node (lf 14161191059) (lf 16912842796) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 1827023) (lf 974935)) (node (node (lf 7969822186296669536392) (lf 14362001487) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 1794139) (lf 3449251)) (node (lf 123708011454621) (lf 106115557138589) (lf 15504007331) (lf 3490133))) (node (node (node (lf 11342520453) (lf 125354526933016) (lf 11342520453) (lf 11342520453)) (lf 92919941079177) (lf 125908377247941) (lf 13503584176538449985582)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 14698602707) (lf 8590901336)) (node (node (lf 86322065875085) (lf 16913170516) (lf 86322065875085) (lf 86322065875085)) (lf 9076653869361651925142) (lf 16980336797) (lf 3375385)) (node (lf 12013854883) (lf 35738356211743) (lf 57731273482311) (lf 3457381))) (node (node (node (lf 647199) (lf 15033663584) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 1044953874094915720) (lf 15906709681)) (node (node (lf 30238650343447) (lf 117660227125306) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 103367511432038939215151126) (lf 16846250171)) (node (node (lf 6375612447) (lf 17047715966) (lf 6375612447) (lf 6375612447)) (lf 864792845495894168) (lf 69825498701855) (lf 3457325)) (node (lf 95119098552483) (lf 140200686117023) (lf 7047274597) (lf 3449251)))) (node (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 8412526040113556504708) (lf 11806492703664705503264) (lf 15906726059)) (node (node (lf 11879456905) (lf 98967589650476) (lf 11879456905) (lf 11879456905)) (lf 103915460059301) (lf 15906513101) (lf 2023635)) (node (node (lf 10330573015638421454868) (lf 14362894422) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1387137825643986964) (lf 6510288921) (lf 1148555359906676926)) (node (lf 10625756967207516225552) (lf 35738221977645) (lf 15101321433) (lf 3178821))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 1859779) (lf 15906676941)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 14027432081) (lf 8523800631)) (node (node (lf 87421711769747) (lf 15301640271) (lf 87421711769747) (lf 87421711769747)) (lf 11437512780695877238806) (lf 1794259) (lf 3178761)) (node (lf 123708011454609) (lf 139101174472861) (lf 13134568226422340206660) (lf 3473751))) (node (node (node (lf 11342651529) (lf 11275567144) (lf 11342651529) (lf 11342651529)) (lf 128105521160359) (lf 1630279) (lf 17114718439)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (lf 12953460911) (lf 1744981) (lf 8523833451)) (node (node (lf 12684861595) (lf 126458199326806) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 16980385997) (lf 3522841)) (node (lf 8338730055520019054755) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3408231))) (node (node (node (lf 1302673) (lf 17046929534) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 745551) (lf 130857723101360)) (node (node (lf 84023517546408279781031942) (lf 16912957498) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 118211661586583) (lf 139105067180221)) (node (lf 10805829783) (lf 94905178124558541550665770) (lf 140202833862875) (lf 3473717)) (node (lf 125905692565667) (lf 140200551866543) (lf 15638257893) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25e64a7851512a1 0x25ee28a851f10a5 0x25f62ab856b092d 0x8942ef86950675) (w 0x124e249801492ff 0x2606303823704dd 0x260e0da81a5011d 0x1dea4c2c5f50db1)) (q (w 0x17dc36a49878ffa 0x262e35886d49313 0x263626582f10d01 0x90239bc7370ef9) (w 0x1df61378271039a 0x1c0a2b8c4950ae1 0x144436c498f8772 0x153c2af84969323))) (q (q (w 0x1ed63fe87b49327 0x26562a98565092d 0x1f5a4cbc2f90639 0x26663bf87d78fda) (w 0x1ec39887fb0e8d 0x1fdc3cd499b8002 0x14007821a933b 0x9c40508682933f)) (q (w 0x1b624d0c60d05e2 0x20043c249a38a32 0xcec4d3c797134b 0xb4411284191353) (w 0x20043ee49ab8d86 0x17042ef87d10fbb 0x1b0c2d481eb044a 0x26be26d86ae935b)))) (q (q (q (w 0x1b524d8c50f0db1 0x156424b49b38d6a 0x73c14549b58a9a 0x1eda4dbc2ab054e) (w 0x7bc18d49b98e76 0xbc402c826e9377 0x190410885cc937b 0x23c02c877c937f)) (q (w 0x1df61b883f705de 0x27060d581bf011d 0xc6a4e1c1d50481 0x1a405449c583ea) (w 0x27260f4831a938f 0x1d324e5c1b9011d 0xcfa39ac07b0e6a 0x1d3636185df0d2a))) (q (q (w 0x1cfa4e6c0e7065d 0x1ec02587450ff2 0x1cfe02281228097 0x273e17781a70861) (w 0x19c412681e10b99 0x1a62338c2cd0ce6 0xfcc3be47ef8fde 0x273c4e584308efb)) (q (w 0x272e17783710efa 0x1e024e7c1bb011d 0xfcc38e49d19372 0x1dec3fe875893a7) (w 0x140a4eac1210ef7 0x1cf43c149d789a2 0xaac04d86828f07 0x177a4ecc64105d6))))) (q (q (q (q (w 0x1fdc3c449db844a 0x1aba4eec8030f13 0x20043ff49df8dde 0x1e3e39e878e8fff) (w 0x14223f0c7f70fc1 0x1f3c3e649e189a2 0xf644d4841a8f9b 0x278e37487029353)) (q (w 0xd541ac818b0229 0x1d1c3fd87ac93cb 0x1d5a3d6c07b0906 0x1e1608f87851002) (w 0x1aba4f3c1890299 0x26943b649e98b72 0x26ae1e789aa93d7 0x27b6177863d0cf5))) (q (q (w 0x9b24f7c2ef0d01 0x27c6307836f0416 0x27ce0708531026d 0x4e24fac60b1199) (w 0x524fbc533037a 0x1f52477c8ef102a 0x2f23bac7750fee 0x33c00a47d589aa)) (q (w 0x27ee28786d693f3 0x27f64118935011d 0x11e24ffc5110dad 0x246c00a4a01898a) (w 0x280e39586d49237 0x33c09b4a058bee 0x261c3cc4a078a62 0x81c307826a9413)))) (q (q (q (w 0x283632587029417 0x283e17282ef1149 0xc2c508c0cd0655 0x28561dc832a9427) (w 0x1d443b0c7fb0ec1 0x285e29881388ea3 0x141a50cc4630bdd 0x13143414a1b8d92)) (q (w 0x287e26684e4943b 0x27e42774a218a22 0x11724fcc6a90b66 0x288e23c84770936) (w 0xca2512c6450e05 0x7e41944a278612 0x9bc0e6821e9453 0x1ff43e94a2b84e2))) (q (q (w 0x28b616d808e8fa7 0x28be22889f90b9d 0x11e23bbc7ed0eed 0x1dfa518c4b3096a) (w 0x8cc1374a338e72 0xfbc1a94a3585b6 0x28e60c0808e946f 0xc3c1a94a3b857a)) (q (w 0x1a841ad4a3d845e 0x28de51b83ef147f 0xfac0474a418466 0x290e4cc85c287d7) (w 0x291621c843b08ed 0x1b2c38d4a47802a 0x17dc2e14a4987e6 0xbe418f4a4b8b52)))))) (q (q (q (q (q (w 0x8bc1878358949b 0x294622885ce949f 0x11ea529c69b071d 0x2956262867d0b92) (w 0x5406784d509dd 0x14c42288a2f03f6 0x118c366850894af 0x9c41648a5494b3)) (q (w 0x12d404782dd04de 0x1c6a52ac4c508f2 0xf0c1944a5b8cbe 0x297e11b826c94bb) (w 0x2986365840506ad 0x298e10182e504e1 0x299617286450d05 0x224a533c63d0b99))) (q (q (w 0x1ad435b889908c6 0x29ae2d785ca94d3 0x1422536c6b90da9 0x1082537c4d10d92) (w 0x7ec1364a719412 0x29d616e8a2a94e7 0x9ba53bc39f116d 0x27442724a7985ba)) (q (w 0x29f6119808e94f7 0x9c253fc22f06b1 0x23a540c26f039a 0x10b4541c3f507ee) (w 0xe7c1cc88a2950b 0x295453a808e950f 0x21dc26281a914ca 0x2956518880910fa)))) (q (q (q (w 0x295a532c6b70dad 0x145436b4a578c1e 0x1bac376849694eb 0x2a2e06d81329513) (w 0x2a3611983f906a5 0x4e2547c3fd06ad 0x15d43864a5594aa 0xfa61f483ea9523)) (q (w 0x25da1f5c72b0dad 0xe4a549c6ef0dea 0x1a942834a9584f2 0x2a6628c86d6952f) (w 0x1c7254dc3df1225 0x243254ec5810d92 0xbbc2144a9f8c7a 0xffc200808e9543))) (q (q (w 0x2a9635c86d69547 0xcb2553c61104dd 0xe6c47f4aa98416 0x2ab61fc838c9557) (w 0x1432557c5b30b99 0x1b441ab4ab188c6 0x2ad61df883c9567 0x9ba55bc4510b95)) (q (w 0x9dc5564ab9858e 0x5041fd838e955b 0x2af6556808f1577 0xcf255fc1bd0865) (w 0x242a560c6bf07be 0x1a02561c1af0362 0xc6a562c66305ba 0x1b8c1bf4ac79332))))) (q (q (q (q (w 0x1c44342870e9593 0x1c4626684f68e1f 0x2b2e0c485490b1d 0x70e0e1807f038d) (w 0x118c52c86a90bdd 0x2b363048464838f 0xc6a567c5a90b81 0x1422568c2fb0732)) (q (w 0x1344569c10b08c6 0x21ec43a886510e6 0x1adc35c850f0a32 0x1b5436d86b10d6a) (w 0x1b6c28f883c95ab 0x1eac2414ad595aa 0xafc047472f8e5e 0x118c28542bf8146))) (q (q (w 0x1c6432d89928f57 0x21c4436887d0dd2 0x265256bc6c90b02 0x21c443687190cb6) (w 0x23a56cc6e90d92 0xfd433f8adb8992 0x196c4f1871b084a 0x2b642c589950c66)) (q (w 0x21cc434887d0dd2 0x2b5c43b85190e56 0x21c443688090d92 0xbcc16f808e95af) (w 0x21cc2ad887c95b3 0x21d428a88770a22 0x2b5e36c86d515ae 0x20f426281bd0b49)))) (q (q (q (w 0x21ca56ec50f0a3a 0x2b7656e8adf8ab6 0xb4099850108e5 0xef43814ae18052) (w 0x2a4570807315c7 0x19fc32e808f00b6 0x144443a858315b2 0x157c43986eb0c66)) (q (w 0x20240de855b1326 0x2b74287887110da 0x147456f4add898a 0x21dc43e8add107a) (w 0x21fc393872510d2 0x2b5e36a86d915ae 0x197c38c86e910f9 0x1acc43f86b10b02))) (q (q (w 0x1adc43a86b510f6 0x1ba452d4add95ae 0x21f456fc3f314b7 0x21dc56a872b10d2) (w 0x21fc43d886515ba 0x1ac435986b50d72 0x2b7c4324ad595ae 0x1ad435c887f10f6)) (q (w 0x1a0256bc6b10d66 0x23c56c8add8992 0x21c440483f507ee 0x27b443c4adf8bea) (w 0x21ec2fd85f710be 0x17d456f871b0d8e 0x1edc2208a2093db 0x1b2439d85cb10ea))))))) (q (q (q (q (q (q (w 0xc7438e87810d3a 0x31c17d853d07ee 0x219c4318497011e 0xee424e84c910e6) (w 0x1a0c4ca8397074e 0x272c31e883d0e06 0x17dc42f887905de 0x198c32d887b0bf6)) (q (w 0x21b440489ed0cbe 0x21e239dc5f510e2 0x188443d85f7156e 0x21c443689950cb2) (w 0x18cc4ca47b78bea 0x21c443687b71397 0x21c443689ca8f6f 0x17ec52c887a9397))) (q (q (w 0xbbc56c885f0212 0x13443db89cb0cf6 0x1454439883d10ea 0x1b5c28785190a3e) (w 0x202439d887f0e4a 0x2b5c56a85f510e2 0x14644ca88728e77 0x1bac43f87250dae)) (q (w 0x21b456b873b0dd2 0x1a8c38d473b90e2 0x1cec43e47b78bd2 0x197c11b85ea8e77) (w 0x21e42fe885e932b 0x17a42f885af046e 0x21d4432865f08c6 0x1adc35c887f10f6)))) (q (q (q (w 0x17d435886b30d6a 0x15422984769397 0x28bc2fe887893db 0x17bc11881cd10be) (w 0x4144f680150b6e 0x202423186cd14b2 0x28be26885f510da 0x114456bc0df09dd)) (q (w 0x217c43c8a5715bf 0x28bc43d85fb0bee 0x21cc41e887509a2 0x143c28c851f0a2a) (w 0x21a439589cb0dae 0x2b5443688090e76 0x28be2d885ca8e77 0x11444da8a578c62))) (q (q (w 0xbc41308a5495c3 0x17c43b84c50d06 0x7ec1058015020a 0x115443688090b9a) (w 0x21dc262805f08f6 0x295431e887c94ab 0x17662ec870a94ab 0x2952572c2dd011d)) (q (w 0x15f42834a558bea 0x16c400a8497020a 0x202452a869d0b66 0x1154226886d10e2) (w 0x21dc262805f08f6 0x7ec2e64a558bea 0x136424b80150c62 0x115452a86a909ae))))) (q (q (q (q (w 0x20f402f847b089a 0x202457088730a3a 0x143c2fa887110da 0x17dc43c85fb10be) (w 0x21ca52ac877098a 0x1194288847108a2 0x21e42628a5510ea 0x21b4404887b0bee)) (q (w 0x143c43b85f510e2 0x19e4319887c94ab 0x21cc43689b50cb2 0x21dc26288710a22) (w 0x2b862bf8718936b 0x26d2573c107011d 0x140a4daca550bea 0x2bae2be8ae989ae))) (q (q (w 0x17f441e805f10bd 0x113443988790a3a 0x16d42f44aed8896 0x2bb424b8aef8cb2) (w 0x1314238847915d6 0x26d443a84630d9a 0x21c4436850f14aa 0x1b5a4dac8770bea)) (q (w 0x18cc33c4a558d66 0x21b44c9887c95db 0x1a04341861910e2 0x196433c4af18bea) (w 0x21ec43e89930c66 0x21b4177885f0bf6 0x2bb2579c5f510e2 0x21fc4c98af58cb6)))) (q (q (q (w 0x2bcc434872710fa 0x13144e586d715e2 0x21dc2fa887110da 0x1cee56a873b136a) (w 0x8d41f682070509 0x1c6c31485cd0462 0x16bc33286370bd6 0x42428349938dd2)) (q (w 0x1b5a4e5c583136b 0x2bc63598ad58e4e 0x173a579c5810e31 0x173a57bc20d08b6) (w 0x2be62d784510c02 0x1d3a57dc3b913c5 0x4064872d0ff2 0x60c051808e8193))) (q (q (w 0x1d3e106826c8e5b 0x2bf61d083070651 0x6e417683710861 0x2d42a1814c95ff) (w 0x86400382209603 0xc341f3838e8433 0x1eee40087ba8443 0x2a22581c0c70641)) (q (w 0x26a2544c7030942 0x9324d4c2f9073e 0xcfa582c5f9044a 0xcea583c0370072) (w 0x17ba584c6c3044a 0x16bc36684630c02 0x2c3608583589617 0x27224e7c1a9139d)))))) (q (q (q (q (q (w 0x9f41544b0f85f6 0xe745874b118762 0x26764ce875a961f 0x1d72589c4550b9d) (w 0x6140a7475d8f9e 0x2c5e03882aa962b 0xd5258cc39b0835 0x18443414b1b845e)) (q (w 0x2c7e0948266963b 0x21fa590c51114c9 0x290c5684b238dd2 0x139606384e49487) (w 0xc7a592c6030b99 0xda41ab4b2783c2 0x183c2e64b298216 0x1ad44ba4b2b8d46))) (q (q (w 0x1bac4be8b22965b 0x25f63748931129a 0xd5a591c44109cd 0x2e458a4b2f8216) (w 0x146c0cc811e962b 0x2cce02282529663 0x1dba59ac10b0a11 0x1ae436c476f8fa6)) (q (w 0x23ae35c88ea966f 0x94259cc0d910fd 0xf3c1128b0913d6 0x17fc2e6425185fa) (w 0x2cf6108832e9677 0x2cfe105836b0651 0x2d06226860b0b95 0xd525a1c6b70db1)))) (q (q (q (w 0x17dc36c4b45846e 0x2d263278b16968f 0x4da39cc7390ee1 0x39c1954b4b8216) (w 0xee4070832a969b 0x2d4628786da969f 0x1ea5a9c5a90bb9 0x1cf43af47478e8e)) (q (w 0x1d6e3fb875a8e7b 0x1d7e17382d7011d 0x1fde07c86c50679 0x1dc25aac22f13c9) (w 0x1a5c27147719466 0x2d5e0f78a4c9467 0x2d6607b80f51335 0x1fda347c68f09c5))) (q (q (w 0xf3c17e8419134e 0x2d6e02f84768833 0xcc25aec0c70249 0x136405e4b5f876e) (w 0xd5c1638a3896c3 0xbe419f4a3986b2 0xbec1cc831c96c7 0x4943bd831c96cb)) (q (w 0x2c143b785c096cf 0xcba5b4c5a90bf2 0x2d9a5b5c3070752 0x120a5b6c51b018e) (w 0xdac19844838f5e 0x2dbe4e884e28f5f 0xb842154b71863a 0x142c26b858e96e7))))) (q (q (q (q (w 0xd945204b758a12 0x1b1c2db86ae9483 0x1b1c32f85e896ef 0x1d0e3fa874296f3) (w 0x9ba5bdc05f04dd 0xa8a5bec2f100ba 0x17325bfc1f704f2 0x18941434b81841a)) (q (w 0x205640a808e9707 0x2de25c2c2ef0861 0x197c38c4b878b5e 0x2e2e29385a49713) (w 0x2dc25c6c0f30a0d 0x1a0a5c7c68b0d12 0x15c3a74b91893a 0x2e4e24a856c8e9f))) (q (q (w 0x1b6a5cac4cd09f1 0xe941c74b978a32 0x12cc3404b99861a 0x122c2b84b9b8972) (w 0x1c8434d871e8ae3 0x1c8602c80a88e3f 0x23a5cec10b0271 0x28b25cfc403080a)) (q (w 0x1ad436c4a2d85da 0x2e8e30586789743 0x2e9621c843b08e1 0x1c625d3c6b911cd) (w 0xbe44e44ba98d4a 0x7d40f488969757 0x2ebe1e68b08975b 0x237444789450e3e)))) (q (q (q (w 0x21925d8c4b9096e 0xfbc0474bb3874a 0x12742384bb587e2 0x4e25dcc4a1176f) (w 0x1acc5964bbb80be 0x14fc29e8502965b 0x2efe0c5808e977b 0x125a5e0c02f01e1)) (q (w 0x1a0434184a70c32 0x2f1608181309787 0xd5c1aa810714f9 0x2f1e05f813494fb) (w 0x141a5e4c4cd09c5 0x1dc41264bcb820a 0x2a5c38e4771863e 0x2f362fe86d8952f))) (q (q (w 0xdc42194bcf8d72 0x2a0c331871e97a3 0x2f4e2d181bf1382 0x2f5632d86350cfd) (w 0x2f5e302865f0d01 0xe8c5ecc3ed085d 0x2f761e6842e97b7 0x2f0a22ec43908b9)) (q (w 0x1a40b64ba5974a 0x271e26489c69787 0x2f7e35b86b911c1 0x2f862a08543071d) (w 0x2f8e28c851112b5 0x15b25f2c2f91611 0x7bc4594be7894e 0x146428e885497d3)))))))) (q (q (q (q (q (q (q (w 0x23ae35988ea97d7 0x271e17481b3138d 0xe2e1c886a70715 0x1b5a1c8c65f0f6d) (w 0x1fa43a547b797d6 0x1eae36687aa8e97 0x1416282869f0a15 0x142e25b84b30b49)) (q (w 0x2fb632082070ba5 0x1d163a287f90ecd 0x1ea3b3c0bf0265 0x197c33d47458e8a) (w 0xc4c5c1871a8ff3 0x5041c5838f0d42 0xfb41d282df15b2 0x147436b4bef8dea))) (q (q (w 0x26164c2867a97e3 0xe325f9c3ed0e3d 0x75c3574bf58d42 0xe945f78bd883af) (w 0x187c5fa871a97b3 0xc7a5f7c6f70c32 0x1b5c345868916de 0x129c33f4bf5818e)) (q (w 0x7bc42b4bf7893a 0x196c38d4bf9907e 0x1bdc13e838c97f7 0x2ff25ffc30d17fb) (w 0x20525fec30d075e 0x1041a9481591e6 0x2054047830d007e 0x300e08585049803)))) (q (q (q (w 0xd52602c50f0da5 0x1b2c1ae4c078d4e 0x302601f80411076 0xa9a5fac51d17e9) (w 0xc72605c4a70952 0x14f438e4a339466 0x1a9c38e45418a82 0x1b440888356981b)) (q (w 0x30462fa86da981f 0x4ec254802900e5 0x2a62014c0590e42 0x9ec0ef47218d72) (w 0x305637b838c9827 0x23a60bc2790719 0x1fba16cc2eb05b2 0x147455247ef9002))) (q (q (w 0x306e08783569833 0x77a60ec647054d 0x28c51d4c1f8b66 0x1e4640087909477) (w 0x2952400c5fd0da9 0x17f45364c218a32 0x309602782669847 0x1c8a398c7310001)) (q (w 0x1ea613c6cb0dea 0x118c5ad474b8e96 0x133407c84f696b7 0x1b3423185e89853) (w 0x30b61f984309857 0x2b2a2efc5a90bbd 0x5645804acb896e 0x2e0e1628b829603))))) (q (q (q (q (w 0x1192335c4b90cd5 0x12dc2c644658876 0x164625b85908b1b 0x13722ddc43f0b75) (w 0x12dc2c744dd887a 0x25e65f189788b1f 0x8f2120c0410481 0x10411f423d8082)) (q (w 0x270e16089c2847f 0x44a08bc03f022d 0xfc08a4113807e 0x18601e8060822b) (w 0xafa396c4b70e59 0xff461342bf8972 0x3f601b80fc984f 0x118207fc03701fd))) (q (q (w 0xd402444618076 0x112621a84488093 0x15ea21ac435088d 0x12bc2bc4447895e) (w 0x15ee25886548af3 0x8aa32ac4b10cad 0x17c4f840398072 0x195e1b28a348457)) (q (w 0x2a324f8c2fd1581 0xc345564a35861a 0x2ab621d8acc951b 0x2c42560c5f7159d) (w 0x14c44f64acd8c76 0x2b3e3088b7c93db 0x2f6a588c3e71731 0x1ad45024b7d85d2)))) (q (q (q (w 0x71e36681c69733 0x30a25aec51d16b9 0xd40254bdb8a26 0x26b62fc89ac8097) (w 0x26aa511ca451445 0x10fc4fc49ab8736 0x291621c8a8893f3 0x2af2544c5111685)) (q (w 0x1afc4d44abd861a 0x264e36389929353 0x2e925a1c03716b1 0xda453e4b599736) (w 0x2df65be8bd894fb 0x1ea000c7330001 0x1ec424c407b8e92 0x1cce3f886988933))) (q (q (w 0x1f8a34cc7f30d31 0x1fb424c47498fda 0x1ec63e787c08933 0x1cca3c9c7fd0f25) (w 0x1e743b947338ffa 0x1e763fd87a08ee7 0x1e9a398c7fb0e61 0x1fd43b447a18fea)) (q (w 0x63f480008ed3 0x1d923aac7950ea9 0x1e543b547658f2a 0x10fe21f80148ed7) (w 0x5221cc4390029 0x10f400a4487890e 0x10ee21d8014887b 0x52248c4910029)))))) (q (q (q (q (q (w 0x245c00a4795922a 0x1f0645380148f4f 0x523e7c88b0029 0x249c00a47e39262) (w 0x1fb643680148fd3 0x523f8c9290029 0x230400a47f3923e 0x1fee48080148feb)) (q (w 0x523fec8d90029 0x24b400a484b9096 0x56491801490db 0x125a008c011092d) (w 0x4c24b40098012 0x125e40d84968027 0x1186256843708c1 0x11923d3c81f0f4d))) (q (q (w 0x1044e14465896a 0x10ee021843a9037 0x125a3cac81d0f29 0x12d45564497903e) (w 0x1f0640687c0903b 0x1f8a3e7c80b0f9d 0x20bc3f447e39076 0x1fb640487ec8fd3)) (q (w 0x1fca3f8c8330fe1 0x208c48d47f3904e 0x1fd640787f49013 0x1ff23fdc8190ff5) (w 0x201442547fd9026 0x207e41b886c901b 0x2f6a00ac82b0029 0xbf44d548238d8a)))) (q (q (q (w 0x212e1d78abc905f 0x1df2436c6031325 0x2410e477d87ea 0xa8c31a86410026) (w 0x44404488b854e 0x9e413e8009114f 0x52c24848c1926a 0x17b434e85f091b3)) (q (w 0x240617c833a8bdb 0x13ba48ac2f90679 0xc4c1c949178d4a 0x23c0a0838a9237) (w 0x52405e491f87d2 0x40618a84d50202 0x247a491c6a114a5 0x249e1d182d705ce))) (q (q (w 0xc341fe86f50719 0x5041fd838a9253 0x1be446c838e925b 0x2cb411c87e291b3) (w 0x1be458849318d66 0x13240544993828e 0xc4c24849ab80b6 0x16c435749c3862a)) (q (w 0x2ab628a893894a7 0x2af64b5851512c5 0xc74588c9870f0d 0x21525d2c2f9122a) (w 0x2f664bd895b0a2e 0x2f6e00a851f1019 0x30a642e851f12d5 0x30be40685170fe5))))) (q (q (q (q (w 0x4a556caad1279 0x8fa618c279182a 0x1a6c367838d04f2 0x30ce186835306ae) (w 0x30d617083710851 0xb5c3af81071865 0xe8c1b38c350852 0x1640474c3387ce)) (q (w 0x40c0808131146a 0x3cc3b34101819e 0x19942da86288ecf 0x30de2658682986b) (w 0x248449d88291335 0xebc03482a29243 0x25942fe88949337 0x1b1c33285e89873))) (q (q (w 0x30f635f833a9877 0x30fe430839b10cd 0x208c1e685730e39 0x4c4534c418fee) (w 0x4c00887ec914f 0x4c00888ee9887 0x4c008880c988b 0x2c244f5824c988f)) (q (w 0xb4458c4c49844a 0x312e35485029633 0x3f2626c4630bd2 0x1f023a8c13d0ea2) (w 0x10f2627c0110026 0x10c26b84d90026 0x27c2628c5050a0e 0x3441954c5381e6)))) (q (q (q (w 0xc2440f4c558616 0x3166063831c98af 0x316e3cc89871391 0x4c00880090ff5) (w 0x4400487f498bb 0x443f44c5f8026 0x313e0048c4e98c3 0x93a631c8ab0c86)) (q (w 0x246224047808e 0x31960e986ae988b 0x2dba633c5a90bc1 0x319a5b7c4cd0a36) (w 0x319e36182250bf2 0x2c4a548c6bd1521 0x1b8c5484c69842a 0x31ae163823e9523))) (q (q (w 0x31b6088858f0a05 0x1ff23abc7bb0ead 0x237400980090022 0x31c6059811498df) (w 0x317a639c1eb0b81 0x17e42e04c5f918a 0x1d243bf4c758b52 0x31b6636850898ef)) (q (w 0x29c263cca090839 0x482538cb650732 0x2fa201ac037006a 0x246214be983d2) (w 0x2d941e98c789887 0x31764828c5c98f3 0x10cc21683f10ebd 0xc7c34b84e498f7))))))) (q (q (q (q (q (q (w 0x1f6c3ec87831372 0x2445346978b86 0x229e504831a8fb3 0x31f622686010b95) (w 0x138a1f0c3e10e19 0xfc456c44cf899e 0x31ee1de8c7a98ff 0x2400980110f9d)) (q (w 0x31e61cc8c789903 0x3202641c6530bd5 0x15dc1f04c81911e 0x1d140cf43e18dc6) (w 0x5d40bb870c833f 0x32160638b648aef 0x932643c51d14a9 0x2f242bc4c89859a))) (q (q (w 0x15e6267874b0f8e 0x167625584af0b39 0x1f1e21e843f0d5d 0x322e1e183c510c1) (w 0xcbc198830506ed 0x323e2fe86da991b 0x3246182835f0655 0x324e1dc83c510d1)) (q (w 0x203264ac3d31631 0x311a64bc0d101c6 0x311e42786eb0dda 0xca264cc3c510cd) (w 0x22ea64dc30506be 0xbec62c4c9d8d72 0x1bac3768c5e993f 0x328e31e88789943)))) (q (q (q (w 0x1c42652c63d1165 0x18f446647118d6e 0x32a61df873a994f 0x190c009800918c1) (w 0x190c62e4c619282 0x318631e8c609957 0x32b637586ed18b9 0x1bac4278009188d)) (q (w 0x1acc36a4c478dda 0x1f6649a87d8995f 0x21ca658c1990839 0x4440f4cb3878a) (w 0x32d64a480130012 0x25ca1eec3dd0679 0x31fc2164cb78cbe 0x2ac263fc35f0866))) (q (q (w 0x1a6c5584cb98d9a 0x135c3574ab18d4a 0x249441687ac9977 0x16bc59d482d927e) (w 0x20465838810924b 0x52583c30b0ff9 0x2cee43b80d101c6 0x218265ec1790701)) (q (w 0x2c2265fc3b7076a 0x8e42f54cc185fa 0x1814661c6cf0b6e 0x2e262c08b88998b) (w 0x201e403886b0f59 0x21ae32d86f10e31 0x3dc1ee4cc78d92 0x5c41c043dd85fa))))) (q (q (q (q (w 0xad4158824c82e3 0x38c06888089993 0x33361db88729997 0x5c61e881710839) (w 0x24922d5c5ab18e5 0x1fc2667c6410422 0x2e1a668c87b01a2 0x256c4b38cd388c6)) (q (w 0x335e231895a99ab 0x1ae45ef8cd311cd 0x33661db873a99a7 0xcba5e4c5131791) (w 0x287a66dc3c101a2 0x136452c4a1f8a26 0x38c3fe4cdd821e 0x38c6684cdf90ca))) (q (q (w 0x31543e04cd190f6 0xeec44f4ce190c2 0x1ec43c64ce390c6 0x4f43b2848299cb) (w 0x2c41bf83810c2a 0x16cc4df44838702 0x1d96164823c8c2b 0x10ca673c3b70655)) (q (w 0x1c6a674c2e9076a 0x1aa427746678cce 0x33b62c089d699d7 0x33be2288ceb0b9d) (w 0x2da2678c5170db1 0x1e743a04cf383d6 0x147c28c8049086a 0xc0439847418036)))) (q (q (q (w 0xc4421c42ff85fe 0xa0c0ef479d861e 0x1b4408589e099eb 0xc141b1835899ef) (w 0x16ae31685aa99f3 0xd541ab823b15cd 0x245a316c367176a 0x1d243c54ae78942)) (q (w 0x1ab435089ca99f7 0x33f6262847a9397 0xc7a34bc1ef0d2d 0x1a543498a7b94f6) (w 0x3b234bc1ef0d2e 0xea41944cff805e 0xcf21d4c203060e 0x32c2680c2f907b2))) (q (q (w 0xbc45724cb18e52 0x340e0ea828695cb 0x33963fb8ce51045 0x341618a8143071d) (w 0x207c60bc313182d 0x6c53d4d079a0a 0x7c2724a7b8032 0x1d644c387b5063e)) (q (w 0x7e0618a7b024a 0x327a061c2c11a05 0x2db2092c41d1412 0x6b40784a7b8332) (w 0x3f25b6c139026e 0xcec000817b0ea6 0x65420e4001867e 0xe940a6419587ae)))))) (q (q (q (q (q (w 0x13ba681c395071a 0x18345334d098a62 0x342e2d785ee94cf 0x1c0c52286a30b95) (w 0xd845aa4d0d8c7a 0x1d5c08f4b558612 0x31c34b44f789ee 0x343e0638ba48d2f)) (q (w 0x138c27a87b50f79 0x1bac38147bd899a 0x6cc17684329a23 0x26ee17c89ba9a27) (w 0xbe40638b6f18b1 0x31d60f78c749a2b 0x2b5a68bc63d0ba5 0x16d43574ad788a6))) (q (q (w 0x1b8637087ac9a33 0x1b8227ac4cd09e9 0x80c52e46df8dbe 0x1ab40c78c0e8dc3) (w 0x2976282850916ea 0xd723c2c7851229 0x346e18786cf0472 0x2cd2606cc0d06ad)) (q (w 0xa2a68ec6a90d3a 0xa2e15582a30c3e 0x347e011802f04d9 0x30360bf81831819) (w 0x1cc2690c69f09dd 0xd02691c0c1018a 0x8f2692c70b13ba 0x2de42f885b7058e)))) (q (q (q (w 0x1c72693c65f0722 0x1a9426c81130316 0x34a62c085030a0a 0x1784079845f0a11) (w 0x34ae4d287dd067e 0x3162122c2450241 0x3e417c80c713aa 0xbe418d49d58a26)) (q (w 0x1ad42fd86d49a5b 0x1c640c7871a9a5f 0x33da698c65f0d8e 0x17fc5c34cf788c6) (w 0x10ac60682be970f 0xafe1f986cb085a 0x2f42606c56b1889 0x1bb43814d33835e))) (q (q (w 0x34de31987029a6b 0x2b6e5eb8d3115b5 0x16bc58587651855 0x34ee26286809a73) (w 0x2c5a69ec1a3011d 0x155c6064d3f85ca 0x16d42f54c0d91e6 0x16d46154d418cb2)) (q (w 0x6cc69e4d438cb2 0x35160f785c49a7b 0x296a6a3c5ff14d5 0x1da403d4d498d8e) (w 0x4dc0bf8ae48ed3 0xda411b826f0276 0x4ec0bf81369a97 0x353e1b489809a9b))))) (q (q (q (q (w 0x35461b481070271 0x9aa6a9c72b14e9 0x118c6764d558446 0xc7434586d699db) (w 0x297a6abc799130e 0xfd438d4a5f86d2 0xfd456d4d598cd2 0x34c43638a5b15b2)) (q (w 0x1b3c3164a5b8dd2 0x356e29284ee8c5b 0xdc41de82e1157d 0x35663638d58957f) (w 0x42c368852513c1 0x357e0818a069abb 0x2ed4047810706b5 0xd6e1b882ed05b6))) (q (q (w 0x1f1a122c245067d 0x440048497062e 0x4400480ea862f 0xc5e009831681d7) (w 0x143428185290225 0x10ec3f985810d92 0x125c0088013087a 0xc2c1b68a109ac3)) (q (w 0x289e1008a269423 0x12e43648ba90a19 0x32ea5d4c4b5096e 0x278a6b1c6f30d92) (w 0xb1c0ef4d658c96 0x1be465a4d678586 0x118c2f84d698dde 0xd4a2f8c6cd0c12)))) (q (q (q (w 0xe5c5b84353947e 0x21c64388c42947f 0x8340fd843b0bdd 0x27c1364c438b5e) (w 0x3c10e4d6b84d2 0xe64092421d800a 0x35b6187843a824b 0x4e2013c02708b9)) (q (w 0xd626b7c1350046 0x1c726b8c30f0472 0x4526b9c57f0de6 0x1a8c2e84185830a) (w 0x35d631e8a450e06 0x1eb409e86e50701 0x9c2372c74b0ec6 0x9c238476380ba))) (q (q (w 0x35de24284b3096a 0x1c626bcc6190cd5 0x1c6a6bdc4b9096e 0x35fe1fa8d7d8cc6) (w 0xd5421882331a79 0x1041374d8187e6 0xb0c1434d83807a 0x361e1db8c909b0b)) (q (w 0x1bbc18383ad071d 0x1fa406888789b13 0x36361d5832a9b17 0x28a26c7c4950add) (w 0x8341384a298612 0x2ed26c9c0571b23 0x360c1aa826f00ba 0x2e605c81849b07))))))))) (q (q (q (q (q (q (q (q (w 0x616468839d116d 0x2c6a6cac23706b1 0x941374b1b861e 0x100c1aa4d9784d2) (w 0x1041ac4d998466 0x82421e4d9b807e 0x1ab41964d9d83f2 0x5b26cfc4d51b3a)) (q (w 0xc4408a4da180ca 0x369626e86ae9b47 0x34f26c7c48b1b1d 0x369e219842b07ea) (w 0x36a637a83fd0e35 0x362e43c80e31b15 0x36ae1ac818b06a9 0x10ac21682db1a79))) (q (q (w 0x2dce1de8b729b5b 0xd526d7c6ad0a05 0x36c6186823307f2 0x36ce5da8c0f011d) (w 0x36ca4f2cd9b13c9 0x18dc3814db58d56 0x342e3018d0a9b6f 0x36e66d68d131769)) (q (w 0x28be228860f145d 0x1a7411b86091b05 0x183c3a74d838d56 0x18246c18a188e9f) (w 0xb6c6da4d83846e 0x118c6c185ef05da 0x360e30486cf046e 0x30926dac6d10171)))) (q (q (q (w 0x1b3c6854c25840a 0x1a742e64dbb846e 0x23646c283929b7b 0xc540078005092a) (w 0x15142c7414b8296 0x13f42394545831e 0x5540a644fd8a02 0xa7c14d838f0152)) (q (w 0xa6e0338005004a 0x253400980110fc5 0x14064ce811e853f 0x1c0a46cc63d156d) (w 0x1144277499d8c76 0x36fe05080609b0b 0xcb26e0c27d0725 0x16426e1c0dd0412))) (q (q (w 0x1e3c34c4dc58a7a 0xee468646998fee 0x18f459185ca9b8f 0x14cc67e4dc98d3a) (w 0x2534004829e99fb 0xb0c1658628853f 0x11926e5c69b0d3a 0x10c40e44658086)) (q (w 0x35a637b8d68903b 0x313a622c8f31889 0x16d461d4c4f9156 0x30d63788c349877) (w 0x325a652c6451949 0x39c6654c9781b2 0x338e65f8ce29997 0x351a4e5c5291395))))) (q (q (q (q (w 0x18146a14d478c7a 0x24c649888ea9a87 0x1c42631c64518c5 0x18fc5a047118a22) (w 0x31f62d78c7c9683 0x33d266dc30b19b5 0x1b4459a4cf58626 0x2bce3648af2966b)) (q (w 0x364a6ccc6cb1b31 0x35dc5184d938c1e 0x30961718c249aef 0x354a0a5c6f90295) (w 0x180469c4dcd8d6e 0xe4636383909a73 0x310a69fc6471a7d 0x14ac5694c438c06))) (q (q (w 0x28e66cd8a3895a7 0x247a618c3131861 0x1b44636491f874a 0x201e437880698db) (w 0x341a669ccd311d5 0x3c5aa4d07875e 0x349e3638d2696ab 0x360a6dcc3651b71)) (q (w 0xda40804d8386ca 0x25fe361897e8203 0x36026a5c6071a95 0x12bc2bc4d818d96) (w 0x12d425c85ec8af3 0x10402185ec9b9f 0x33d62dc8cf49ba3 0x2b4a0a5c00b0295)))) (q (q (q (w 0x1ad46694ad38da2 0x2d560068b5499a7 0x3602080c00b0201 0x1640984d8186ca) (w 0x14c46754dd386e2 0x172a6eacab708a2 0x1aa42e54ceb99d6 0x18d432c86289baf)) (q (w 0x18d465a4dd984fa 0x88c6414ddb8c8e 0x2d5c63b85e09907 0x37762d486c3044a) (w 0x1f6a680c6bf1a01 0x17e46ee4ddf8f1e 0x11ec1668b329bbb 0x170c31584410d06))) (q (q (w 0x7bc39c87d718ea 0x672599c5f90b52 0xd9c1ab419d8e8a 0x18fc3188cb48e8b) (w 0x29246ac823c9bc3 0x17b42f486a30b6e 0x3646c64de38d8e 0x25c41ec88e49b1b)) (q (w 0x1d2c3a980fe9bcb 0x1d2e28f8a5481ff 0x2efa3a9c4d91795 0x10cc21682bd013e) (w 0x18cc6374bbf807a 0x379e2b585571797 0x187c60a4de98e06 0x1be40a3838e982b)))))) (q (q (q (q (q (w 0x37b613b82a29bd7 0x246a6f7c6310b99 0x18c42e8491b8dee 0x17f459686d89be3) (w 0x37d63758c6e9be7 0x1c0a6fbc60b0b99 0x155c2b58de71bea 0x37d639286d69bcf)) (q (w 0x19fa6f3cde711d1 0x1bc45fd4df98992 0x10b41798a8297f7 0x17f43694dfb8866) (w 0x2c1e1848b069bfb 0x1b526ffc201065d 0xa0c48d4e018e4a 0x381628c86d29c07))) (q (q (w 0x239a703c7d71581 0x1b4a704c6d70d6a 0x127c33d4e0b8bee 0x1bd46bf4e0d8d02) (w 0x38463538d7e9c1f 0xcc4194830919bd 0x385606384e29c27 0x51c37c89c31529)) (q (w 0xc1c19549c3875e 0x2e4e2458b92952b 0x1c0a70bc3df1879 0x3942774e19894e) (w 0x19340094e1b88a6 0xa9c323888a9c3b 0x193c31d80129117 0x359c0c3808e9c3f)))) (q (q (q (w 0x1c400985b91236 0xc4c0fb8b7f1336 0x3400389c3075e 0xa84314499b84f2) (w 0x212c2058d670596 0x16e448d86f7030e 0x1a400983e91546 0x270c1d7831300e2)) (q (w 0xa8613c800d000e 0x38722dcc2f90fed 0x266c445491b8c72 0x3400389c305b2) (w 0xe341c981870542 0x266e1898279075e 0x246e0ff891b0551 0xebc03882a11861))) (q (q (w 0xa8600680071386 0x17f4618c72714d9 0x25bc54988e91222 0x38763e98a4a9acf) (w 0xaa40fe86ef1335 0x388613c82a1075e 0xb644cd892d1acd 0x7dc4938e211136)) (q (w 0x246c15482a703fa 0x1c4e182790542 0x376a150c3af001a 0x1c4e182a11c3e) (w 0x1f4c63a42a1801a 0x1af635e88c89237 0x254a3bdc77b023d 0x1372493c8910bfa))))) (q (q (q (q (w 0x186435785f308c6 0x1a2c19c492d8dee 0x7bc46743398682 0x27ac582434192da) (w 0x270e16c8c1c9337 0x220a4f5c17b023d 0x23a60ec8cd0bfa 0x36b26b3cdab1b62)) (q (w 0x36b61d28d1307d2 0x4a710c36b1451 0x31d2711c56b0aae 0x2b42563c1ef158e) (w 0x18146e749999332 0x143c6bb4e25928a 0xc0407a833e9aef 0x12dc25c8bf29c4f))) (q (q (w 0x38ae697888e9c53 0xa5e16881e9052d 0x38b649a851d109d 0x373a717c6b51311) (w 0x38bc4a28e318c0e 0x12e44c585f29c67 0xa5a4c5c5f5096a 0x24144628c750eea)) (q (w 0xa5e1cb83a7075a 0x262c3bace2b1289 0x262c6e787749317 0x141449c47759c66) (w 0x178428780f309e6 0x237411286d90672 0x5341c78221079a 0x24f44d287dd0ac6)))) (q (q (q (w 0x1aec56087250fa2 0x12dc25c8bf3129a 0x1bbc25a848d0116 0x13ce2fc85a903d6) (w 0x25345b48c2711b9 0xb4425b84b90e4e 0x7ac14b84f3120a 0x158c43842979c4a)) (q (w 0x1c942f0c93d09e7 0x241439585e09317 0xa5c447861113de 0x3c0ed81dd0eea) (w 0x318414482870186 0x9cc4a4864518c6 0x123c25984850972 0x76e315848d011a))) (q (q (w 0x237439389291299 0x1f6c3c18d2d0daa 0x9ce0fa839f0b82 0xa5e0458b01065d) (w 0xcac13082651735 0xa5c10487a7016a 0x9cc46283070726 0x1bbc2d486b50bee)) (q (w 0x1c9c36a4265920a 0x1aec2f0c5f704e7 0x12e4613894d0eeb 0xecc4384c27896e) (w 0x1234247848518eb 0x34b461388dc9b9f 0x17043ed8783073e 0x309e2d481f50bee))))))) (q (q (q (q (q (q (w 0x2fcc4a6898b1365 0x12e42fb8c27120a 0x123424784b7090a 0xa5c0fc82649317) (w 0x262c46283070726 0x2c0419542658dde 0xc1c1c9826506d6 0x1bbc6e7898b118a)) (q (w 0x1e9a132c62b0116 0x18444f742978166 0x262e25984b90f4f 0x7d42fb89990b81) (w 0x30c44a645c18b52 0x12e419984070e3e 0x2414046808b096e 0x1b2c6bd49998bee))) (q (q (w 0xcb402f8c709367 0x30145184b0184da 0x18445cd8b0104c6 0x1c9c1aa83530da2) (w 0xc144d9894d0812 0x17dc4cc88dd06c2 0x1bfc2e088c50d6a 0x2514315808d0116)) (q (w 0x23cc4c589051c62 0x2c061b083288dff 0x1ac436585e11299 0xd6401782968bc3) (w 0xc141958a290652 0x1ba46bd429786c2 0x3016703877e97e7 0x178414b85c11189)))) (q (q (q (w 0x241471889450c56 0xa5e37f88f31316 0x23722e0c5f714d9 0x9944c582971332) (w 0x76c246848f18c2 0x22ac4a48e31128a 0xbe41ec8c3c852f 0xca41e288708bc3)) (q (w 0x123c24286a10dff 0x9024c5c255091a 0x1aac18283090bd2 0x1bfc25a808d0972) (w 0x12145cd82551316 0x1bfa4c5c48d091e 0x9944cc88dd060a 0x12143038259128a))) (q (q (w 0x262c207848d091e 0x237416689a88dff 0x251430382371736 0x88c35987271312) (w 0x101c13289449317 0x2fcc38f89b30d8e 0x12dc25c894d12fa 0x2e6a132c08d0116)) (q (w 0x23124ccc25f04b6 0x194413286ff1316 0x22ac24784850b7a 0x3782132c40f1332) (w 0x123c132894118c2 0x76e14b81db091a 0x2412132c6110d01 0x12cc25c81db0f4e))))) (q (q (q (q (w 0x2b419f41db911e 0x24d436889d6815b 0x12cc13242979272 0x1c7a37fc2e50972) (w 0x26cc4a647a787e6 0x76c37f888e918b 0x1bfe0f7824e83b7 0x2ab2285c1bd0a15)) (q (w 0x18f44a4488f9806 0x262e657894c926b 0xbd24ccc5fd195d 0x12e434089490c8a) (w 0x90c04680830966 0x156c6bb408383b6 0x1acc392893d0db2 0x12d425c8de3129a))) (q (q (w 0x26a64a085fd0486 0x94c28780451461 0x2b043ed87730db2 0x7ac4d489450d6a) (w 0xb3417488ab0ca2 0x12cc24284b90d02 0x25042fe862b091e 0x28c671789409353)) (q (w 0x12d425c8de31315 0x262e4a085fd0486 0x26a44c58a311289 0x20e0ed89350106) (w 0x1e9e25b84b90f4d 0x38a45d882fd11e5 0x1b2469448f391ba 0x23cc6ef8ac09317)))) (q (q (q (w 0x23ce5f986c7128a 0x1ae42fa8e011279 0x93c08e884e9353 0x26943b9850b0672) (w 0x1f443ed87070a1e 0x2b044c489ad0db2 0x26a43028945044a 0x237435c88f3129a)) (q (w 0x25040f585f50486 0x142c2ad8e2c91e7 0x1b64392850f127a 0x1e9c4a686b31312) (w 0x26a430289449353 0x123c4a48c6311e6 0x17d40ed862b091a 0x2532479c9410106))) (q (q (w 0x26a635886b317e6 0x2312518c51d0db1 0x262437e88dd0e4e 0x18ac302894516d2) (w 0xa3432882d11352 0x1bf64a0848f090a 0x2ea4351834d0be5 0x237449c871f1366)) (q (w 0x1ae435b894d128a 0x12e435886b30d6a 0x376a462c4b5096e 0x251624689398c8a) (w 0x251445581eb0df9 0x76c4a088f3120a 0x223a041c9350106 0x304425a84b70a1e)))))) (q (q (q (q (q (w 0x1c943d3894c83b7 0x26c20edc93d03b6 0x17d40ed850b118a 0x326c67f8c9083b7) (w 0x13cc4a4450b8772 0x145c28e829689e7 0xa5e25a84b70a1e 0x361a25ac8c50db1)) (q (w 0xa5c25a46fd81ce 0x24142fa81db109e 0xa5e17e8e1683b7 0x12d635c85f51c01) (w 0x12dc38f842513c5 0x12cc04184b90cfe 0x1e9c25a894c8f4f 0x76c46e89051292))) (q (q (w 0x76c279893c83b7 0x76e246848f090a 0x1ea25ac2250671 0xcaa279c0490e86) (w 0x1b2c5f947a7875a 0x101c63a8702909f 0x12e44a6897d0e3e 0x22c24784b7090a)) (q (w 0x9cc041848d011a 0x2532045c9a9081e 0x17d4045884f04e6 0x1a740ef408b9352) (w 0x76c0458948811b 0x76e3688b2e8117 0x121618283630655 0x20c25984b90cf1)))) (q (q (q (w 0x40c1ac40838116 0x12362fd8a6c8117 0x123e18283630659 0xcc2259c0d916bd) (w 0xc1c5a644b781ba 0x85426a843c8973 0x1d0c024484f8402 0x1d0e06c84848093)) (q (w 0x223e1b381af0851 0x22ae1aa8db506a5 0x12da462c0f91a1d 0x1e8423048dd8412) (w 0x1b441868b288f43 0x24161e7841a91e7 0x1c0a49ac3c50e85 0xe6420e493d874e))) (q (q (w 0x275c29e8c6c9283 0x251635484630a46 0x25024a4c30d06b1 0x1594438494187a6) (w 0x32d24a6c5690aa6 0x255c43e85670aaa 0x1a2c45384209353 0x26ce2b48864914f)) (q (w 0x2ca64748aad91be 0x2cbe6528641116d 0x2d3624a85531351 0x2d7e30284c508e1) (w 0x17ba5cdc76f0b85 0x251423189e1068e 0x16d437b8dd8868f 0x284053826e9753))))) (q (q (q (q (w 0x2cc60638b309763 0x4400484970f8d 0x11ea5f9c08317c2 0x146028844f097e) (w 0x258225fca771221 0x141a613c8e90d8a 0x150c0a74c319596 0x190455b4c3d82da)) (q (w 0x20c4c14c6d8b5e 0x23e041808e9307 0xfa23bec0830ef9 0x20c42543e98106) (w 0x2a160418a849097 0x273a4e0c0831381 0x20c52249cf8106 0x2b660418ad8948b))) (q (q (w 0x28e25bac08316e9 0x20c16c4a398106 0x30060418c0085b3 0x2df253ec08314f9) (w 0x20c5e94b7d8106 0x2a0e0418a8297a7 0x2e7a551c0831545 0x20c51d4b9f8106)) (q (w 0x2ed60418bb49477 0x4a619c0831865 0x20c48f40138106 0x31460418c50923f) (w 0x4023afc0830ebd 0x20c00841018106 0x2604180088023 0x31fa638c08318f5)))) (q (q (q (w 0x20c5724c758106 0x18b6041862c95cb 0x296a63dc0831a19 0x20c69e4a5b8106) (w 0x33fe0418d4a98ff 0x2b6a52ec08314b9 0x20c6c04adb8106 0x34a60418db89a1b)) (q (w 0xc5a69ec0831b65 0x20c6b043178106 0x3ae04180ea9a97 0xd6a6b0c0831ae9) (w 0x20c150435b8106 0x35d60418dfa8543 0x222a6bbc0831b4d 0x20c70f488b8106))) (q (q (w 0x36060418dc69af7 0x360a516c0831459 0x20c5df4d838106 0x270e04189c2977f) (w 0x36b26b3c0831acd 0x20c7114da78106 0x2eb45f488808107 0x2fa62b28c5c975b)) (q (w 0x22126d6c6f11969 0xf1c5064db38d86 0x22b443986e91b6b 0xabc0254db992ae) (w 0x1b0c4aa4dc782f6 0x197c2f54dcf91be 0x376e0e6823c9bb3 0x18ec6efc5570fb1)))))))) (q (q (q (q (q (q (q (w 0x381e2b1887e9bf7 0x158c4394e1792d6 0xff45f94e1f92a2 0x1041a94e23861a) (w 0xafc5244e25807e 0x38a6331808e857f 0x2e7c38e871b0b16 0xfc02185089c57)) (q (w 0xa7c3ce8cba9c5b 0x351c2d78b4108aa 0x25c465dcd431076 0x1ac44bb897d191e) (w 0x1adc4b18b2d11d6 0x25ac61486b30e56 0x30a635989130232 0x350c5af844b053d))) (q (q (w 0x149c575852708c6 0x1adc4b18b2d08c6 0x1a5a718c6b10d66 0x32ec22089710bfa) (w 0x23ac358897d16be 0x258c2938b2d08c6 0x25dc359851d0d6e 0x30a43598e3112b2)) (q (w 0x351a34bc6b3113a 0x323c4ae4c2988a2 0x256c3958c291c63 0x1adc5ec895f1212) (w 0x3aa719c1190d6a 0x13bc2b285691876 0x148c26884510c02 0xd342f64e3588c6)))) (q (q (q (w 0x23946a4865f1c6f 0x1b6a71cc5f50bfa 0x1aba71dc51f0e56 0x19942da85f30696) (w 0x1ac446b856518ba 0x15a443b4e3d8dd2 0x38e471e8e3b1c7f 0x29644eb85871c6a)) (q (w 0x46418c86b108c6 0x1a5c719852309a2 0x15a443d4e338d72 0x38ce35a8e331c6b) (w 0x38e632184bd0cf1 0x17d461d8c810cbe 0x148c28185870db6 0x1cac44c889309a2))) (q (q (w 0x1ad435b8a690a3e 0x1ac47198889112a 0x18cc6554e338d2e 0x18e45498e229957) (w 0x23a447f81ff0c9a 0x2be41cb839914ee 0x18e62d78601156e 0x18e445382d1165d)) (q (w 0x16bc57c8ab703c2 0x25cc2de86b10c02 0x1aba31cc6b90d6a 0x23fc54988a7861a) (w 0x18e2711c39911d2 0x18e6359872b0332 0x11dc2388e1b1b7d 0x1144300852308c6))))) (q (q (q (q (w 0x1bd44534e3b89a2 0x242471d8868914f 0x1a5c08c8639121e 0x38cc4b486b70d6a) (w 0x38ee647896e8c73 0x2de271ec5f516f1 0x323c4b64e418c0a 0x1cac28f8e3a9c87)) (q (w 0x18e631c8e3312d2 0x2442722c51f191d 0x1f3a31cce330c72 0x148c6628cdd1c36) (w 0x221442f865f09a2 0x1adc35c88991126 0x18e634b86390d6a 0x15ac2ab8c3b0fb1))) (q (q (w 0x38ce4a7887308c6 0x15ac2ab88c11251 0x237c43988ad11ea 0x2d7412486da9183) (w 0x2fd470a87b90e7a 0xe5c1cf83991182 0x1cac28f86b90d12 0x118c5c342498332)) (q (w 0x1082723c94f1183 0x29ec36d8d570496 0x664395851f018e 0x92c72389548497) (w 0x1adc35a868b0492 0x391e1fe8d488493 0x1ae464788e511f6 0x390a724c3990d2e)))) (q (q (q (w 0x249c36d4e438d6a 0x9247218e490496 0x147c31c86970d16 0x23044b042498e56) (w 0x1adc35a869712e6 0x147c1248e3b0492 0x25402542498e56 0x29c41e88a7b055e)) (q (w 0x391c4438399024a 0x2214063801f1136 0x92444688911132 0x1a24345872b0332) (w 0x1ae435a86390d2e 0x2a7c38141258a3e 0x11046a342498b7a 0x31643c089b909ca))) (q (q (w 0x1a2c12483970497 0x1ad4487851f0d12 0x1e044dc8e148493 0x221e0f783d1863e) (w 0x1a2c3748249121a 0x2444063851f0d12 0x1a5c09289071112 0x2ff45f941258c72)) (q (w 0xa8418683fd0ad6 0xe6443b88b111f2 0x92c3748397073e 0x259c344868b0d62) (w 0x147435c88e30d6a 0x2b6c1118c888493 0x1ce46e885ed0806 0x1dfc32f86051a92)))))) (q (q (q (q (q (w 0x30e466b81ef063e 0x1a2c374824912ca 0x1ad44b388950d6e 0x254406386b911c6) (w 0x18e4092890b12d2 0x181433c41258d2e 0x14b467642498cbe 0x4400487f28497)) (q (w 0x1c64124857f0c86 0x197c2628cc315da 0x2f7c4af86e90c0a 0x1adc35a86b112c2) (w 0x29c62b1887a8c73 0x1ac437487190cbe 0x49434b85810d6a 0x197c71b83909913))) (q (q (w 0x25cc30284630f56 0x16042938c8911d2 0x49435c86b50c72 0x28fc38141258d2e) (w 0x1a2434586e90c7a 0x1a5e26282488723 0x2bca51fc30d151d 0x18146f14a8f8cbe)) (q (w 0x21fa644c4630cbe 0x378e3598ced8ad2 0x1acc4ac86b312ee 0x4c00487f09c2b) (w 0xfcc6a44e378022 0x1ad443d812510ca 0x292271dc5690d72 0x23a44b98e438cbe)))) (q (q (q (w 0x1ae435a81251c76 0x4c21c4e3b9c2a 0x115c24b8e498022 0x390c5ef445b88b6) (w 0x173c01284749c97 0x1f6422a8c7d093e 0x16bc26b84d9087a 0x2c2c02084630c02)) (q (w 0x255472188de893f 0x1ae435a81251c76 0x2410b4e3b9c2a 0x1bc437489a89c9b) (w 0x32ea70ace151c76 0x1adc4b188eb0d62 0x38ee59686b312fa 0x25dc71d888712e1))) (q (q (w 0x31c35986890d16 0x23a2443ce150a3a 0xe444b94e3b9c86 0x147406386b51c9f) (w 0x18dc2ab8c609ca3 0x38ec2de83bf13c6 0x385435c81251ca2 0x32244b04e3b910e)) (q (w 0x38ec37489731ca3 0x221c35b86b5024a 0x4946448e4a9c77 0xd041e84e53910e) (w 0x1ad418c86890d16 0x394c1a0c51d018e 0x39421e8ce151c76 0x38ec1a083d10dd2))))) (q (q (q (q (w 0x385435b8125110e 0x2400980148683 0xd0439d43d18022 0x4400987f28683) (w 0x118c4c548878012 0x3ae07584ee9317 0x224c35a8c891131 0xd0444e81250d6e)) (q (w 0xc446b641258d66 0x181c4a28a188683 0x2cb447582370d62 0x1acc35b8963024a) (w 0x261c593826a928b 0x2cc43e3875900ae 0x1a2c35880f3021e 0x44457280c7024a))) (q (q (w 0x155c43f4a19824a 0x32e41ae818f0b1e 0x1aa435585b71432 0x20ec35884630bde) (w 0x1adc4b188eb046e 0x25644bb897d0c0e 0x494489896b128a 0x258c6c186b3165a)) (q (w 0x20ec4758b2d0d6e 0xd724a2c1250d66 0xecc1c74a198172 0x35b622d85ce964f) (w 0x8cc0474e158de6 0xc3450c8b269c77 0xe6443a88f707fa 0x19244434a198dd2)))) (q (q (q (w 0x16bc55b85530c6e 0x137c4a689a89ca3 0x8dc1a08d0a9ca7 0xff4186835c9cab) (w 0x396626f8b289caf 0xf4272dce3512e5 0x8dc50c4e5d8aca 0x1ac45ef895f12c2)) (q (w 0x394a50cc6b70d6a 0x396c11b86071a82 0x1ae435a86b11cb2 0x100c5728ada9cb3) (w 0x25843748d491a62 0x197c6e886b717be 0x87c1354e5f8c0e 0x383405086450012))) (q (q (w 0xbc42c386810cf6 0x17c2730ce2b0e32 0x397c731c65f046e 0x492732c125128a) (w 0x39543574e599cb2 0x395630185af15ee 0x294a733ccc31cc1 0x365c1a04e698de2)) (q (w 0x365e35582370bde 0x39ae35a86b712bd 0x38d2736c6370ba1 0xefc6944e358d6a) (w 0x1adc50c89089a53 0x155c2b58c6e9433 0x39c66a489449cdf 0x39ce483839911e9))))))) (q (q (q (q (q (q (w 0x49273ac65f0be1 0x35047334e779cc6 0x1ac4303865f0722 0x46450c851f0632) (w 0x39cc0638125046e 0x39644a28e7107fa 0x23be1cc88ee9ccf 0x2c001800d0ff6)) (q (w 0x39c44a283fd1cce 0x118c61d8e6e9ccf 0x286473388650c12 0x1ae44a281250232) (w 0x13c608826a9ccf 0x212c68382e3040a 0x1cac1cc8a7711fe 0x21f409289110a3e))) (q (q (w 0x23fa73cc6b911d2 0xff473dc9110732 0x23a411b88371cf2 0x1ae44a281251cce) (w 0x1ba471189109ccf 0x22711c6a30d4a 0x51c10282e31692 0x30241c787f11096)) (q (w 0xff41868bff1a0a 0x21ec45a88fd0542 0x239c4b9839f0732 0xe5c7118e67121e) (w 0x251409286b30d62 0x371a5a4c6b90d6a 0x7c2ce841d012a 0x66453d8b310842)))) (q (q (q (w 0x1d7409282430e56 0x1e0439b879b0f9a 0x1a2428f868b18b2 0x396446b88df0b3b) (w 0x39823e6cb490d72 0x350466185eb0b5e 0x1f436d85f50cbe 0x241c4a789fd0e56)) (q (w 0x1adc72c83190d62 0x1ba409282370a3e 0x1f347388403080a 0x39dc4844a7b928a) (w 0x29ec5a486b70b3a 0x253a53dc7cd128a 0x29ec488859d1cea 0x39644a28125046e))) (q (q (w 0x1f363e68b490d6e 0x1f344aa859d121d 0x167635a8e591692 0x259c4ad8e6311c5) (w 0x1ad44a281250b3a 0x21922cec6b90d6e 0xefc6f347cd9bce 0x399453dc8e910ca)) (q (w 0x1fc2598c59d0d72 0xafa5a4c00b0006 0x21ec1df82bf8dd2 0xd9458d8b4912e6) (w 0x167459888e707e6 0x1ac44a286b50d72 0xe64433459d824a 0x2e2450c494590d2))))) (q (q (q (q (w 0x4643588e071c46 0xccc2ce81250d66 0x371e1fe8a9c9663 0x25dc7118a191cf6) (w 0x46435883331662 0x28662ce81250d66 0x167435c856310c9 0x1ae44744b319432)) (q (w 0x286650c8b311bcf 0x243c1cc8dc711f9 0x1ac41998e230d6a 0x28645968e6b0b3a) (w 0x1ad45d34b318d66 0x167250cca191662 0x14745c74b318ab6 0x2cc44ac8b8f818e))) (q (q (w 0x492598c6b31432 0x312c2f74ba79cbe 0x312e293860908c6 0x2cc43748b89174d) (w 0x25da598c59d0d62 0x2cc65988b898d66 0x34c44c68ac5011d 0x37442f586a3098a)) (q (w 0x167432f86090d62 0x2cc65988125046e 0x20762f9881d0bd5 0x2f7a5d3c5811895) (w 0x23ac2ce86b10496 0x12ec637424b9662 0x118c5758c3b08e2 0x139422085270c12)))) (q (q (q (w 0x147462c87811372 0x92c35c8bdf11be 0x1a2c3588b3111d6 0x28642ce81250d12) (w 0x2b942a68b588497 0x141c0888611098a 0x1ac429084d11c5a 0x2cb47358581024a)) (q (w 0x1ad435c88e70b3a 0x2e3c4aa44bb8496 0x286412586b50976 0xd94603871c8497) (w 0x368a25dc23707e6 0x12ec1a983550b0a 0x139611b83f306ca 0x30b2344c5271315))) (q (q (w 0x366469e89c105da 0x2cb46c189629317 0x494359883b11d6 0x2f7a50cc6b70496) (w 0x1a22272c6b109ca 0x1ac427285810976 0x167450c81250232 0x2d244c544bb8496)) (q (w 0xd9438e8b1b0d4e 0x39ac473858107e6 0x1ad435c8a190976 0x1ac4092859d0496) (w 0x28ec0178266824b 0x92e0298d6f026e 0x365c68f8a3b0261 0xda411b835306b2)))))) (q (q (q (q (q (w 0x155c14f44bb80a6 0x16760d6813a89cb 0x1672344c05b011d 0x41c047459d80b6) (w 0x2e7c1aa83570476 0x13409d498b9b36 0x71604081c49433 0x29f2539c22f14e5)) (q (w 0x303a598cd9b173e 0x17ba5a4c08f173e 0x119c1244b8f8472 0x9265c3863d1a8e) (w 0x19e4603c0a70cf5 0x13140dd85a49897 0x160428386a51c56 0x207268fc10b0a52))) (q (q (w 0x2b944c04d3d8cd2 0xd5c38a85069b47 0x4a6e3c6a70d4a 0x246a54e07889a) (w 0xec61d887029a97 0x1fa2711c55508b5 0x396600480110026 0x23a057c0af0191)) (q (w 0x4440640c9835a 0x39962ff8c2a9cc3 0x161c38c4e678b5e 0x69c0474e718de6) (w 0x33c21d4e778372 0x39f637a8d049cf3 0x30ac02d82c9011d 0x39fe2d786011616)))) (q (q (q (w 0x3a0611b835b04dd 0x23a741c2f30d05 0x150422d4e858b16 0x41c5304e8789de) (w 0x2f5e2648bd69d13 0x3a2e1b4823706a5 0x2974746c34106b1 0x342e7468d0a9d1f)) (q (w 0x1ac45c4897d1975 0x1acc35b896311d6 0x8dc25d8d0a9713 0x2e5c4ac4cbb86d2) (w 0x25c42fe872b1bc6 0x1acc48989770d66 0x181c25d8e8e9a17 0x22741b482371bc7))) (q (q (w 0x20ec358896b1a16 0x1adc4b188eb0216 0x342e359812510ba 0x157c2a780091261) (w 0x181466e8d43038e 0x1acc35b896311d6 0x1adc4b188eb0216 0x2e24685812510ba)) (q (w 0x14ac35989770d66 0x258c092885d1713 0x21fa685c6b30d6e 0xd041ac89310196) (w 0x42c358836714ba 0x217435b896311d6 0x303a498c6b3024a 0x272e1b383f11396))))) (q (q (q (q (w 0x272c09c883b1cfd 0xd9c6b781351262 0x1adc4b18d0b0216 0x23ac359812510ba) (w 0x88c51b86889cff 0xc7c3bf8739049e 0x39fc4b885fd03de 0x20ec34589311396)) (q (w 0x4d405f8139008a 0x1adc4b1810b1ade 0x21744758d0b06ce 0x2ed2498c6b3024a) (w 0x24c444e8e8b00b2 0x258c085883b0272 0x217468583670d6e 0x14ac47586b3024a))) (q (q (w 0x49442e86b712c6 0x8ec51b49318d66 0x24c45c483671cee 0x20ec35b89630216) (w 0x1acc475812510ba 0x23ac32f8e6491d7 0x4942d786b710a6 0x1adc52c88529263)) (q (w 0x2edc00449cb824a 0x275c406858708a6 0x118c6a18cc50c0a 0x13444e5810f0cbe) (w 0x1adc42988eb0d62 0x272e09286b9108a 0x2b4442d8e47108d 0x211442488eb0f06)))) (q (q (q (w 0x1b6a423c1250d72 0x272c395885117d6 0x215c2fe884910aa 0x2d7a4e5c1251262) (w 0x1f6c2e1844108c6 0x17f41218bf9108e 0x272c343893110ae 0x1a1e09286b710a6)) (q (w 0x1adc4a78c2912c1 0x3a1c68d8e78908f 0xd0435786f10e2a 0x16bc0858d5d0a0e) (w 0x26cc38ac4d115be 0x23a435c86b111d6 0x1ae435888eb0e2a 0x8e424f47158d0e))) (q (q (w 0x2b4c3008b0b1876 0x1ae446f88eb08c6 0x1c5634388470e2a 0x1adc4b0824911d5) (w 0x24c60d68132908f 0x375a4d9c0d7009a 0x8e431e843d08aa 0x33743008b0b0082)) (q (w 0x230447549cb95a6 0x23c0288008946f 0x8ec11c858b087a 0x1eac61d84d70082) (w 0x2b4c66e86011616 0x23ac028c10b08c6 0x334a5c4c8470d0e 0x1cac28c86db0bea)))))))))) (q (q (q (q (q (w 0x1c5435c8b8911c6 0x1c5402888d68e2b 0x1a1c47586b9108e 0x1adc2b488748e2b) (w 0x225c4c6b712c2 0x25e46474bb78ad6 0x256c4ae872b1712 0x38ca5c4c7150d6e)) (q (w 0x357447586b70c0a 0x15a439d4bf988c6 0x1ae45fc8aac998b 0x3902556cb890d0e) (w 0x23ac2318bf99a3a 0x342e06d873a99a7 0x1ae45568cd311d1 0x1b6a556cb890d0e))) (q (q (w 0x23ac2318d1d1c7a 0x2fe26ebc5190e56 0x23ac35b8dd719ae 0x17f43958b9697f3) (w 0x2fe447288e31baf 0x2e2438a86870d72 0x334c46b4715955a 0x1a1c35b89090d72)) (q (w 0x18e447547158e2a 0x2462846398e2a 0x160450d84d70abe 0x2e262af8c6e955b) (w 0x1994556810b0a9e 0x1ba431c85810e32 0x1a1c47586b90d62 0x1adc4b046398e2a)))) (q (q (q (w 0x286c3528a8e955b 0x2ab42c0810b17f3 0x1bcc0094aad91d6 0x2ab44744c518de2) (w 0x1ae434386390e2a 0x143c4238e308c73 0x24244ad872b0c72 0x49442985330d6e)) (q (w 0x1c0a343c6390d6e 0x28dc3434715994a 0x4946478856908f 0x18e429586390a1e) (w 0x2152423c8470d0e 0x211a51bc1250a56 0x1a1c31c8a370e56 0x28de3958968908f))) (q (q (w 0x494423852b1091 0x1a1c29386870c72 0x1ba472546398c72 0x3982343c8eb0c72) (w 0x2112423c0090026 0xef45064aad9c86 0x23ac6448686941b 0x214a343c6390486)) (q (w 0x23ac35b81251912 0x23aa669c6390486 0x1d1435386391c86 0x1adc35889610216) (w 0x18e41f98cd30d0e 0x32245ef468791d6 0x18e412188eb0d0e 0x1a1e2b288468c73))))) (q (q (q (q (w 0x214c644ce7511d5 0x18e441f82370d6e 0x397c4494cd3824a 0x38c631c88eb0d6e) (w 0x2b4a028c52b00a1 0x34746154e3389a2 0x2e5c2fa8a690a56 0x225432f8e331122)) (q (w 0x23ac7188cd30c72 0xd643568ad294d3 0x29a471ec369046e 0x334c3588e310216) (w 0x2ab4395884894d3 0x1cac4ad4aad90aa 0x1cac44a4cd39212 0x334c0858e3d1112))) (q (q (w 0x390c31c86b70d62 0x1ae40928a69155a 0x2ba2534c8eb0dd2 0x11e424d8c6f0b0e) (w 0x17c3048b5b1876 0x19ea556c52b08c6 0x2b947068e711796 0x1ba432f86071a62)) (q (w 0x3a1438e4ae99026 0x221271ecaff1c63 0x1ac45348bdf15d2 0x29a631c88eb0d72) (w 0x226a574c6b712c2 0x2ba2534ca690c72 0x29a653482371912 0x2212574c1430179)))) (q (q (w 0x29a45ef8845155a 0x23ac35c81250d62 0x14a45fc4a698c72 0x20fc449810b0b02) (w 0x18e447586b7024a 0x1aac5984aad94d2 0x197c303881d131a 0x1ac44298369046e)) (w 0x29a447586b7024a 0xbf9955a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776133339972999802994985281808532812906500),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(15,217903139613398485610763853829),(19,1026937276964839561),(20,35893375083005421655375114166913409169),(26,1261056275853246471),(28,10847144907794660253730),(35,89464347758918368374235141),(36,1787942247279435780),(37,23575750763100529028571140),(40,9408879935014305194137),(48,756688309946753156),(61,14610172612439680614406),(65,139103925723293),(69,74355727132375418844422291),(70,9113493306615820222627),(71,95668115996806),(86,93696104699460626340290579),(87,207993875130467734962172903428),(92,117658147291287),(97,128654404575399),(100,6420192104062886551686),(117,38884340976856865366318887820170854552),(126,10256777031044749778962),(127,1744480360882367976155257424183302),(128,64382199801014222205427859),(137,819742003801809042),(138,963857191877664914),(139,963870386419859607),(146,7986389017),(165,986391685037916307),(184,6491148538203333280464840870477855),(194,1135006073687089211),(202,96718788372538105631531039),(206,237708063293524588112805756934),(207,237708063957665923211175526406),(225,1008911880453062808),(226,8265006132368407511196),(227,8560329700476840099990),(235,9224480046622017118371),(237,7932955736791659724953),(268,1026919682631073957),(270,1026919682362613907),(272,9224241334949502181530),(277,1031423831812915353),(286,819750800968704162),(287,1035923583082487970),(288,1035927981531652258),(290,421996660355358394052522362193109764456468),(292,140204712976613),(293,4381473423100591276289134458617989),(296,257522660409556646080314417160),(306,130855843791017),(313,69826908061761),(325,465521676315952699018382164108),(331,1396185707433091110),(333,2787889910604064962307989634666988805807022213),(335,1144042962843959422),(336,102815948365981),(351,77078355922232001445683334),(364,97318390186118),(383,14499438109751106387972),(395,619044377214654560521313239220),(412,1396149973036613654),(416,109413689352324),(419,42207978913407579235233598328937062583),(425,855785096552431766),(429,609124836751509062139663032454),(453,855787295844155546),(456,631425893042779327992701558804),(468,842274297536159913),(472,1139548160517431469),(488,1053965472738410592),(494,11437512782895235981337),(496,115457138711701986201788447),(500,869299743993495686),(501,64877696319553),(524,215421214094099937019488895001),(538,1459212463857246212),(540,887298196832829572),(541,109412279795844),(542,950348591616016516),(543,1022406185653944452),(547,12913288357932669026334),(548,1459221260487139332),(557,1053968221517553861),(558,1026937276964839556),(560,21878194247),(562,15436792007),(577,28683330126454147512456834814838543505086860214295),(578,846777347407552660),(579,923326993851793540),(582,70375656841257),(583,824258248618221716),(584,986377388634980484),(585,1058434982672908420),(587,128657491853447),(588,15680218895398507937804),(591,579425762301217889728882557012),(601,7121271974300132548761),(602,11437445230550092947478),(603,6936804533563036999813),(604,7859159754946901352605),(605,4990047236498757693006849277739141),(607,1135012670756855861),(615,1531273906991308820),(622,981902380739747986),(626,9372085528806728900734),(633,193132549882357630730099539972),(634,103367511432038939215175750),(635,2393557092557860895820887300947988),(638,8228216245156708540552),(640,11843206029682604687380),(642,999917878962077846),(645,626461740068109465145184551058),(672,140204243116222),(674,1144037465621422271),(696,138554237419676),(699,115457138711704186634117151),(700,56494137167416082127179947678214782982),(701,1648378493627318318),(710,1008928926708973726),(711,1144037465621479582),(712,1144036915530088606),(718,7969822188495894118545),(725,13134563722822712401961),(732,11437373172956055117849),(733,1053968771944571042),(736,70375657218103),(748,7748197419632891469099172897472551),(751,108203214782563847118823462),(752,11437553318590417379366),(758,1071984270166769830),(760,1071983719336976550),(778,1044961019779457187),(790,69822587350213885338714246),(796,127001579397161),(810,1648386740300103726),(811,8560158545546373832840),(819,9408965512754416304303),(821,1144045712696983726),(824,732932745024293793421989322790),(835,9335106463470900674584),(836,783713206849839238),(839,1531291499177353236),(843,140203572125921),(844,2474746155116667824822939088732185),(862,963869284827586612),(879,2576170576490284032236265043787782),(880,9334881263146218397865),(882,234970917046957106232311789917721866099207076770349062),(894,959372835784401053),(895,89464348029142592689324040),(903,14093889002892771967038),(904,1540282755446382614),(906,1139548157295493164),(911,140203706269886),(912,70375254433847),(918,1004400035360940166),(919,14352044320389790793794),(920,14499438098204019703812),(921,15385134061506068627506),(922,15089787958356128956422),(923,3449141),(924,3481897),(925,156),(926,3547417),(927,10330793722806957973526),(928,3579069212452561485833),(929,846777347407585433),(930,74356059205296692592320662),(931,14462598659850004201478),(932,3481959),(933,70377267798041),(934,886458763938104537794700689430),(935,1031425481080356997),(936,27204003916432668312657938),(937,9076798002144061104275),(938,3350807),(939,2810137),(941,3449113),(942,3514649),(943,869292046472691846),(944,3219739),(945,8560118009301034107025),(946,1076460377775333538),(947,7969714099904672096277),(948,10883930309550351187974),(949,3350823),(951,2924841),(952,257507548283359593711190442004),(953,3547433),(954,69825901404225),(955,3481901),(957,11400484171913575448596),(958,631419546219453162339865665670),(961,3547445),(962,2393542229418190921537392270819348),(964,3449143),(967,3547447),(968,3383611),(969,3416379),(970,89070240825423),(974,887309743919513732),(976,26642923591),(979,9334894775594569318548),(981,1040453574210543766),(982,2150158270771006118235229424582662),(983,7121289988698977632404),(984,3514711),(986,3416405),(987,1008889888005603413),(989,3383639),(990,35666780062882019718774804),(992,774708206148550700),(995,75566940325728392431321220),(998,12617957430),(999,756693807639068712),(1001,3416421),(1002,7859114700806403817619),(1003,3481957),(1004,1053962173800874068),(1006,3383655),(1008,3449191),(1009,1144003375592931454),(1012,1026909785281298532),(1014,89070912028804),(1015,15237560108916392214578),(1016,1035916984536039526),(1017,963859390498111574),(1018,810737003167514676),(1019,11437373172956055093273),(1020,1148547662922703024),(1021,864780198695960640),(1022,819744202422255670),(1023,3383679),(1024,70376663851049),(1027,47152018080079915230937104),(1028,954852191243370580),(1030,729666712316706840),(1032,1396215947962236935),(1034,837765198806908986),(1037,126456052408487),(1038,74357719596934553090203814),(1039,138549337931908),(1041,12617996332616766644249),(1046,564532698138107373520033136656),(1047,31132238197548901095252000),(1059,1053962173263577112),(1061,75564763632451740893315206),(1063,8449568168490229342342),(1077,140204243247326),(1078,77078356111406828315222185),(1080,128657491853468),(1091,1053962173935091798),(1093,539798683283568282616250826892),(1095,58337681405931214381228185),(1107,9408947487359112798391),(1109,57430765657770610398552216),(1120,140203236565207),(1122,292180146544152111757304176665),(1132,1139538264443338965),(1134,6936804533563372544133),(1141,139653479850037),(1143,56221028014758256244662325),(1145,7932955738440927092889),(1152,11437512784544503603238),(1154,96718788228420168709496880),(1162,11437512784544503603222),(1163,1130522268021588116),(1165,15385071002865149321257),(1167,58337570662409229239976070),(1168,554626153516774707917492453380),(1169,1112493574183149722),(1170,129757876101284),(1171,1026937274548166740),(1172,1148521271623344298),(1174,334877232196516829649340327820251194769554),(1176,65287787225962336526409864),(1178,1139511323186667673),(1180,15906586797),(1182,1139548160517480635),(1184,96718788507646094385520672),(1186,864793393506000949),(1188,9076640358562769715350),(1190,16980459733),(1212,123159665344601),(1213,117657945514073),(1214,16980598910),(1215,886458763938104537795170590761),(1216,8523224525002375504008),(1217,1013405584475791494),(1218,1071986465498382424),(1219,3416373),(1220,70376663867493),(1221,631423777496674764895307374736),(1222,1071984269763879057),(1223,1139548160517480629),(1224,64878166073429),(1225,986394433817075869),(1226,77078097843478997297979561),(1227,1387141674270367764),(1228,70377267830825),(1229,93997782959210404656783396),(1230,1139548160450330797),(1231,1026915284316102803),(1232,8707894628271988703377),(1233,64878166155349),(1234,3383607),(1235,2629943),(1236,16913350740),(1237,792721505616273548),(1238,33249445000048514215288873),(1239,9224480046622621188243),(1240,14563590248),(1241,7969700589106730508421),(1242,74357129233564152391524505),(1243,584378427639960483573290868876),(1244,3514709),(1245,11363649245956488470569),(1246,8560118005452541993105),(1247,1044961022799421613),(1248,1013416030708703366),(1249,61964385010237664622903430),(1250,11363649245956354228269),(1251,869289846375587976),(1252,11363464594523139973161),(1253,76473081517830425466560665),(1254,7859159751647963676829),(1255,1013405584475758726),(1256,2793781),(1257,9408965512753543913655),(1258,26297272793356932942602248),(1259,9076798002144061595846),(1260,8560320677881603981457),(1261,886400735498763035597200613417),(1262,3137847),(1263,9335160511064274591922),(1264,9076770979996407218326),(1265,140204713017532),(1266,609131183648982553635815882898),(1267,1004422574141300882),(1268,9224480051569819533475),(1269,84628054283725385901482004),(1270,1044952224827121797),(1271,1071984268623225001),(1272,1396185707433091094),(1273,7859141737247776358536),(1274,128105185050676),(1275,8301904129062719373448),(1276,567045152502920110435027959940),(1277,14563672182),(1278,954858789118541908),(1279,70376663736405),(1280,1044958823105216648),(1281,64878166155329),(1282,531481387657338945),(1283,7859141721854412218504),(1284,2629941),(1285,8449401514412490408072),(1286,1139548160047718573),(1287,97318120980524),(1288,869298094323474579),(1289,846777897163366547),(1290,9334921797192333541524),(1291,7859141725702904266888),(1292,65288783381669163501232261),(1293,9408839395470833500310),(1294,129757943177392),(1295,12544177830023884120084),(1296,1531271707766587412),(1297,70126110225840184721735812),(1298,139104999669933),(1299,1031427681110368419),(1300,846777897163497635),(1301,4706083584322330994628697533776004),(1302,869292046204256390),(1303,1062978720045375657),(1304,64878166056985),(1305,102770058257956385413570580),(1306,6899911046515867852950),(1307,138553498542145),(1308,74355727132375418508853392),(1309,105015240040582),(1310,7010591510957722460310),(1311,9408947465916891193494),(1312,869295345141883030),(1313,257522057164172485525500239908),(1314,139104060219580),(1315,70125667260751747770007684),(1316,1148555359906439351),(1317,1603338098971279396),(1318,1387138925356941332),(1319,9076626847213192241302),(1320,1044961022799683748),(1321,9224480051571094864050),(1322,8590975064),(1323,129208187396292),(1324,1040450275608510614),(1325,1148557008704118918),(1326,5152341173534668555019712390946966),(1327,70126220757662197494259848),(1328,9408668240540568117398),(1329,8560118012050081652872),(1330,8590655575),(1331,1139536614974103716),(1332,127008626368565),(1333,1062977070912282820),(1334,8590786615),(1335,9408812373323179147414),(1336,139103657795686),(1337,70126146975197199200444552),(1338,70376663818327),(1339,1135001668459929653),(1340,8560118008751278309512),(1341,12953501750),(1342,609123930057148854766536884358),(1343,74355727132375419045830806),(1344,8560118009301034098824),(1345,1148524020670529670),(1346,77076142290422957528449158),(1347,837764093053476917),(1348,6980034645),(1349,65289853292827638014066824),(1350,9224218816401341014189),(1351,1148555359436939479),(1352,115457138711690440658632763),(1353,16845856894),(1354,846779546632364180),(1355,77078097798434753948926102),(1356,70376663818325),(1357,9371810715761507786807),(1358,1148555359034204350),(1359,1139541010738348096),(1360,7121298999747529744544),(1361,1148522920890466438),(1362,8590655543),(1363,828759099802173576),(1364,8449437547608159887508),(1365,1135009365041324077),(1366,1040432130511790133),(1367,1062977070777532579),(1368,1130530514962931862),(1369,7932955736791659724950),(1370,1139516821281636376),(1371,1062977070778040533),(1372,70124745022643749386526856),(1373,75564800543959785789448349),(1374,1144037465016746073),(1375,9335065917327674777753),(1376,1603340847884836900),(1377,725165861937872960),(1378,1148545462288375977),(1379,32644797613770723155132457),(1380,94905362591999278646181930),(1381,139653010940059),(1382,9335110950025413558412),(1383,101166412513425),(1384,1387144423317872676),(1385,1040449725516931225),(1386,69826907930689),(1387,972894631594500229),(1388,106114751643782),(1389,9408965504504119541894),(1390,130857454403729),(1391,8449581680390569140357),(1392,9408965512754617917659),(1393,1139548160517480621),(1394,97318121750662),(1395,1130522268021661844),(1396,63475505413778654446649491),(1397,9076811514592278274246),(1398,1139541563380924624),(1399,1108014716520554694),(1400,8523546689),(1401,1148555359906701527),(1402,1148557008972873936),(1403,8560320698775009304709),(1404,127008962683044),(1405,1148557009039663285),(1406,869297544769216676),(1407,869299193029795985),(1408,6936800029964349284516),(1409,11363577188362316185625),(1410,89464311135655545251635236),(1411,819754649997312054),(1412,11437445230550093021225),(1413,127008962699430),(1414,74356870835014338048475289),(1415,1387141124380270633),(1416,2548021),(1417,1044961022799282309),(1418,119859250946199),(1419,71334187369106840803901597),(1420,96718788228421268221042729),(1421,9076653869361651851427),(1422,129756332163241),(1423,455615133428830169469295992983),(1424,8590647381),(1425,1531332181107580948),(1426,8707903660214080315556),(1427,76473782318448895560229018),(1428,12214501430),(1429,1130533264211386532),(1430,17047535735),(1431,130307496640556),(1432,631423775762676315617599103120),(1433,1052319159060041127353035169833),(1434,7969961829224420925593),(1435,6980042807),(1436,1144013821423296638),(1437,1008905833206161504),(1438,8449455562006669402260),(1439,8449478083853298319529),(1440,15369781453),(1441,1582191373794443236556237485244420),(1442,74357461157846844609806505),(1443,64878099079256),(1444,631414406587574302241830600838),(1445,65289927187904617560309896),(1446,14698586196),(1447,76472417272896590869577881),(1448,14563672168),(1449,108203214782563847118823494),(1450,74356833937021490886369432),(1451,11363649243207575085076),(1452,1044954974814601392),(1453,70126220906306276112539801),(1454,10330559516384881221640),(1455,1040455223477846212),(1456,7932901677101242024083),(1457,11437512780696078565398),(1458,1387144423317872660),(1459,217895582757101217208311382024),(1460,32644797613767974040444964),(1461,842272647731773588),(1462,35893456212645044486814573693890527364),(1463,11400524734550818103316),(1464,26599504347342530817703956),(1465,9334921800491069710505),(1466,628947897159993720095179522198),(1467,9408965504506401276067),(1468,1148545463832297670),(1469,8560118009301034123417),(1470,9408708775135029731462),(1471,56826413396899792099238028),(1472,8707908163813707686021),(1473,131403183644834),(1474,869299194036560032),(1475,140203236565190),(1476,9335106467319527161910),(1477,1013431976379154592),(1478,9076798002144061571095),(1479,74357498236005667501957283),(1480,129757943013552),(1481,138554237518036),(1482,103367511405016791560798230),(1483,70375724294229),(1484,56631627620417),(1485,10957834409676634619940),(1486,65289927187904618030112904),(1487,1148522920622030982),(1488,6980165720),(1489,130857723273424),(1490,35665599345142918407176212),(1491,77078097838972098397413542),(1492,129208119943341),(1493,11363464595622852927529),(1494,1026915284315185189),(1495,11437841569857289994281),(1496,8560230603689764896913),(1497,869298644482179126),(1498,869299743725060230),(1499,1139539363216203909),(1500,127557846016198),(1501,7969822195093433688214),(1502,1108005919353659590),(1503,7121289990347640987785),(1504,7822230225905956069522),(1505,56825896815999337094086801),(1506,55617339931263982684496008),(1507,7969822190145161576469),(1508,1531271707766235156),(1509,9335119974269179052086),(1510,64877964754985),(1511,55531243233321),(1512,7121289985950198530201),(1513,1148541612990931078),(1514,1148547111555825837),(1515,140203236130961),(1516,123159664853081),(1517,8264871011734195830873),(1518,869298093987987519),(1519,14362787959),(1520,986392784616775858),(1521,123159664336981),(1522,11437445230550093045801),(1523,1135037413259428052),(1524,9335106463470901002304),(1525,123155503587413),(1526,1044961020786090153),(1527,9408906959908926619835),(1528,70376663719961),(1529,5071211538141933587907239252213922),(1530,576507485104668697),(1531,15973589168),(1532,1040449173948653621),(1533,140204243247294),(1534,8670825501389309190301),(1535,8670825501939333521581),(1536,57430765657768410838335546),(1537,8191327264457341984921),(1538,1391671665398423588),(1539,1071986469257224337),(1540,855784546460819582),(1541,923341289516540074),(1542,1139539361068720186),(1543,7932955736791659724959),(1544,15637413976),(1545,71032730632416633300484259),(1546,8744815141316982169778),(1547,9224227824150619988131),(1548,70374448881689),(1549,74356870862036485904154771),(1550,1026919682362122292),(1551,8449410519962276364451),(1552,70377267798101),(1553,70375522623529),(1554,6789181034780523896965),(1555,138552827887735),(1556,139103724937429),(1557,1071984270166999255),(1558,9408708773487305949344),(1559,7895936130260004798553),(1560,628947897159993720095984803990),(1561,58337570702943275355152518),(1562,1148547663124029610),(1563,1062977070509195409),(1564,1026943871617933408),(1565,1148547113166889158),(1566,465521675725584822268471689356),(1567,837764099160416317),(1568,56830784998207272559928974162472091673),(1569,74357461333478982599090322),(1570,1053962173263855674),(1571,1139548708125474840),(1572,257522660298858164490768556068),(1573,130857723297937),(1574,74357719601440902033899735),(1575,1053962173263740972),(1576,140204578537635),(1577,1396198906136059959),(1578,846777897163399315),(1579,1135006623913361540),(1580,11363577188362316300313),(1581,11843079940439588315177),(1582,1053962173263904832),(1583,1053962173263806516),(1584,1139541013557887076),(1585,1139541013557887020),(1586,9224480037823776596131),(1587,13208332683067693391913),(1588,1044961022799421573),(1589,1035932928931324066),(1590,1044962122512638125),(1591,1053962173263822902),(1592,76471679362600695548346502),(1593,107598382910851810972770345),(1594,7121289989799294533766),(1595,2941237),(1596,38690311993429270745841684),(1597,139103792046268),(1598,129757876101325),(1599,869290396399935622),(1600,1053962173263708200),(1601,9076843046387409870887),(1602,11363577191111498047513),(1603,70377267699737),(1605,139100905971756),(1606,58035376132517817715196052),(1607,70375522893865),(1608,869298094457921684),(1609,139100905971776),(1610,96718788507646094385455145),(1611,815240603533221912),(1612,1139514622057291834),(1613,869298094457921700),(1614,100067638698036),(1615,11363577188362718978073),(1616,1139548708125704244),(1617,139104126992484),(1618,139104126533676),(1619,1139541009933041716),(1620,16980123837),(1621,1139541012483932224),(1622,1139548708125802560),(1623,8590975080),(1624,96718751479049958346686489),(1625,1139527266642337876),(1626,138554170360012),(1627,140204645933158),(1628,1040453574143393942),(1629,4990047236500454856520821634154630),(1630,777463219196383572383053897751),(1631,106115557138476),(1632,11437445230550361497641),(1633,1071984270166646947),(1634,2072789),(1635,140203504943319),(1636,10920972448372451778596),(1637,815240603533221972),(1638,954869236559683668),(1639,127008962420909),(1640,1035927430970384486),(1641,1008923977161121878),(1642,77077581321130277935513686),(1643,1040454672580345942),(1644,12953559221),(1645,815246651317002387),(1646,1040450275608289427),(1647,6715430083433273114678),(1648,56826302738952797752950828),(1649,106115556081708),(1650,28412966877252667945926681),(1651,7121271974301072072852),(1652,869295895300382880),(1653,71335183677956398759051412),(1654,139654957015166),(1655,8560320693277451124884),(1656,64878166073369),(1657,32644797613767974040477737),(1658,1058448727910678691),(1659,8523368657785120546969),(1660,9076622342513851834518),(1661,2941239),(1662,1044958821762670728),(1663,571993586896374400416123781254),(1664,11437553318590417379350),(1665,5071142201107727433211534411808914),(1666,9224227824150619857043),(1667,76171550863545237931008132),(1668,959382182505422996),(1669,14295441557),(1670,631407757458650414535966695558),(1671,292179541232683067103909191702),(1672,139104060530876),(1673,7121289990348245016721),(1674,29319661241962540315353113),(1675,1139538264443093156),(1676,9224480051571229081778),(1677,1040435979809480854),(1678,8375794705194437501081),(1679,77078097811945000927436934),(1680,1112507869512106132),(1681,118780098020886115820675078),(1682,2596462902913983726132705387397142),(1683,9408884439712303333544),(1684,9334921796641772249222),(1685,4605438757239141006403171110384577788753887270),(1686,1387141674270367780),(1687,8590778409),(1688,140204511649951),(1689,7121289985950198505625),(1690,139104060399804),(1691,139105000054972),(1692,8523427204578195865762),(1693,130857454805168),(1694,631423777496863933121885970598),(1695,7564011842069960360093),(1696,1108014716520554662),(1697,15772475607),(1698,107598382910851808959569961),(1699,139103724937412),(1700,140204712976574),(1701,631420150498008126055739801686),(1702,7969822189595405746312),(1703,8523220017553987543176),(1704,65288746528717261757423752),(1705,64877696311361),(1706,8560081976655388672039),(1707,11843386204456374149140),(1708,1148555359436677295),(1709,7933059333877612617876),(1710,968391031162069145),(1711,7859141738347287961736),(1712,139103590383780),(1713,1148542164492017842),(1714,1148557008569860269),(1715,4989935807690343668851409366941830),(1716,16845996219),(1717,8560118005452542083217),(1718,70730720768154582065520804),(1719,7969822190145161576581),(1720,9076838516946373992598),(1721,1148553160010981566),(1722,9408708775686396182662),(1723,77076142290422958602297478),(1724,1144045712898310318),(1725,1139541012483776675),(1726,1148555360443285679),(1727,1148555360443310255),(1728,1139538264443068597),(1729,8523364142088851890310),(1730,1031443076219551892),(1731,869295345544437908),(1732,1139515171880214682),(1733,1026920231715643492),(1734,6899911045416557453465),(1735,129207650386076),(1736,70126146975193350909526149),(1737,1031425481550143621),(1738,74357461130824696754151574),(1739,609136625549169268745078964393),(1740,9408668240540568248489),(1741,1107986675685277831),(1742,7785341243557791547526),(1743,64383085249239957564981382),(1744,56825417187140972093513861),(1745,69822255308815611099938950),(1746,619044376919506660841263349906),(1747,7121285486748617646214),(1748,1148553160883134647),(1749,9076626847213796245663),(1750,1148556460290687180),(1751,9076798002144061472947),(1752,9076640358562769789097),(1753,819747499144962088),(1754,1139548160047554717),(1755,1139548160450666684),(1756,1148543813288624172),(1757,1040457421293019305),(1758,1112518865903722660),(1759,941344691298836612),(1760,75566534542408513138040986),(1761,6789217068525546578053),(1762,139652943757470),(1763,631425289207495738173727105174),(1764,841875700385885745652760748052),(1765,1112518866104737967),(1766,6510272577),(1767,1035944474742546516),(1768,130857454854279),(1769,58336906516562834594365585),(1770,8707908163812835139732),(1771,454916894383153193),(1772,9408947490659057287334),(1773,819750800968704165),(1774,31133566412661804620914708),(1775,9335106460171761852500),(1776,138554371776730),(1777,23204081798745632893491867720311469444484234920070),(1778,9371972910221762240575),(1779,16912924791),(1780,9335178504570183852086),(1781,8080529691580627828893),(1782,56826413396900891879309452),(1783,1058473471150669988),(1784,1058471821681655972),(1785,1144040755968016425),(1786,69826908004440),(1787,129757741858980),(1788,130857722839185),(1789,76473302802191516427329620),(1790,576525630268178473),(1791,8449455562006669320340),(1792,69826908061793),(1793,1058449279075770522),(1794,576525630469578837),(1795,1053968221517422755),(1796,1035927978443997238),(1797,576525630402502744),(1798,130857454641328),(1799,1148553157863235759),(1800,1148553157863170223),(1801,56826302743461345316978742),(1802,631425288764845945698136006820),(1803,139654956302432),(1804,139104999809212),(1805,972894631594532997),(1806,1878057676240879652),(1807,139102448779348),(1808,869298094323605667),(1809,1053968221181878429),(1810,104465954168967),(1811,11437512780695071825939),(1812,1148549307223376006),(1813,77078245480473182778556550),(1814,1108004270019068039),(1815,8590778469),(1816,631424986976036317172239302790),(1817,1040449725718257817),(1818,139103657697399),(1819,1053968771273293926),(1820,139104194724045),(1821,6752269531134546804870),(1822,42374213577176592578925210477708648582),(1823,139103255044192),(1824,140203236540614),(1825,1148555359436677303),(1826,576516284150521881),(1828,8634058123378244501636),(1830,579421832369809290518511001762),(1831,5172583970564641190475612008390676),(1832,76473118420332918899122262),(1833,1917141),(1834,619044377104023640624369950889),(1835,9408947465916823945366),(1836,1053967671761666148),(1837,15436783718),(1838,9335106466769771602016),(1841,1148544913002389673),(1843,130857387729111),(1844,9408947492308190380210),(1845,15436791927),(1846,9335110973118714773668),(1847,1139539360800284726),(1848,1148553160883396823),(1849,7822284280641524047925),(1851,869290396399902854),(1853,1135012671696379957),(1854,9408695264887715373203),(1856,40878466961400845889198586502919028870),(1857,1062977069368483985),(1860,9408668240540568117401),(1861,8523251546599669833878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ab45fc8237174d 0x2ab635888eb14d2 0x1a9416389b5011d 0x2a3c5d3898d0e3e) (w 0x14a42c0865f0c0e 0x2f7c42288851026 0x23ac31c8a69155a 0x18e635c81250d62)) (q (w 0x114427780db10f5 0x2164735852509a2 0x221635a8639024a 0x4cc01e805b1c55) (w 0x1c0c05f887b02ca 0x1ac4374863d0722 0x49442c810b165a 0x1ad473586b911ce))) (q (q (w 0x255428c89730c72 0x14ac35a8639110a 0x1ad409288591cd6 0x18e471a43918c72) (w 0x221631c86b512e6 0x17f44428b9712a9 0x1cac44c839112da 0xe4635a8639121e)) (q (w 0x37c1a08a7f0fe1 0x357402f8a07026e 0x22161b4810b0a4a 0x255428c8e4f1659) (w 0x1ae44738391110a 0x1ac4735812510b2 0x38aa475c6390d6a 0x4dc4dac03d00b2)))) (q (q (q (w 0x29a61b4810b1b8e 0x1c0c0b289b50261 0xda408586e90c7a 0x23ac05f887b12e6) (w 0x1ae44738391165a 0x1ac4735812510b2 0x2cc2475c6b50c72 0x17c5118b6d0682)) (q (w 0x17d443d80cb01ae 0x1cac18c8a690db6 0x243c596810b06d2 0xe4444289550a32) (w 0x49442c86b911ce 0x1ad447586b11cd6 0x49442c852b0c72 0xe4631c8e6b0d6a))) (q (q (w 0x1a9c1a98d7f047d 0xfcc3a28367061e 0x42c1c886b1165a 0x239c09288591cd6) (w 0x221635a86390d72 0x1a9c4428a411c79 0xfcc1b387451c4a 0x42c59686b10722)) (q (w 0x1ae4473812510b2 0xe4631c8e6b0d6a 0x160428280431a3d 0x14a435c88e70216) (w 0x1ac409288591cd6 0x1ad41c88967165a 0x1af446941258c72 0xc423a4391824a))))) (q (q (q (q (w 0x16dc5c74639804a 0x15542b38c5e8d7b 0x43c61880bc910b 0x120a475c31109b2) (w 0x27441904483997a 0x8ec1fc835c936b 0x282464a49d18d9e 0x11640194a6995a2)) (q (w 0x29a60f48a6888b3 0x29fe06580d71011 0x2a3e06580d7103d 0x1c0a556ca0915a1) (w 0x143c1f54b6d8dde 0x2e9e73d88d0971f 0x227a477c8ef0fe9 0x2a1e54388bd0736))) (q (q (w 0x35c253bca7711a1 0x18cc6314bf98d9e 0x318e06d8a7e9863 0xdc01d8b951049) (w 0x32f639389fa9913 0x143c5c78ad512d5 0x347e39289fa971f 0x2e3e5c7890b1226)) (q (w 0x1fd26b8c50f15e1 0xb442104dc781ae 0x15d62ba87108843 0x38d606680dd0ff5) (w 0xa9a40ec2cb1039 0xb0411f4e3d85b2 0x106a723c35d071a 0x5b2725c39f05a2)))) (q (q (q (w 0xaaa61ecc3d030e 0x36dc0414e4f85b2 0x397e10c83b30dde 0xd0c72f8cf50105) (w 0xd740ea838c8687 0x397e31e8df683ab 0x23a730c64318bd 0x2f0e00581431786)) (q (w 0x4a344c03d0d11 0xe340a382830ad6 0x39961d986ef164e 0xa7a73ac1d51c8d) (w 0x39947234e798ad6 0x2ede2ab8bb69c8f 0x391a732c1a102d9 0x28ca723c6ef061a))) (q (q (w 0xec2519c9870f6a 0x190472743b18dde 0x393e2ab83d08c83 0x1c0c73fce190c66) (w 0x27ee39489fa9d0b 0x1b4a635cc6b19f1 0x1ca436b4e878e4a 0x389471d83529d1b)) (q (w 0x3260d080c89c77 0x3a3e02c81ad0261 0x3a3c09881a1011d 0x3a4e02980d71d23) (w 0x3a4c3fd80cb1d21 0x8cc53c4e919032 0x17dc4868a731d22 0x17c1b486d30bea)))))) (q (q (q (q (q (w 0x7e410487f29d23 0x7e410488089d2b 0x35c06580149d2f 0x3a6e5728d929d33) (w 0x106c04b82cf0339 0x2b941334e9d883a 0x3a8606e80149d3f 0x3a8e0fc82090029)) (q (w 0x218a752c23304cd 0x7142044ea78732 0x32c3f841c58302 0x3aae572826e9d53) (w 0x99c16a82e3011d 0x2b945404ead83ee 0x17d43694eaf8c22 0x2ab655689409d63))) (q (q (w 0x2cd2210c39f0841 0x1f1a759c6ad0682 0x7ac5604eb5839a 0x23c34489309d6f) (w 0x391a498c3fb07f2 0xc3473a4e478766 0x3ae628c8e8c9ceb 0x3ae444485fb1c01)) (q (w 0x391c02189309c03 0x1bbc55d86d116ea 0x34ba498c3b3061a 0x361444b4e478e52) (w 0x373444984d11732 0x38047238891171e 0x3ae406d885e9d73 0x38067008e471122)))) (q (q (q (w 0x4ca75cc5150db5 0x14f4234858f0306 0x2784268850709de 0x14545784ebb8da2) (w 0x3afe0f78ad09d7b 0x3aea6eac60b1ba9 0x1c946974ebb8216 0x28e2700ce011112)) (q (w 0x42c09b8135013a 0x1464578409d8da2 0x3b0e02a83409d83 0x1b5a762c51907d5) (w 0x37344a74ec792f2 0x3b2e4bc8af09d93 0x11c2766cdcd1125 0x277a767c4510c16))) (q (q (w 0x25246cd87c703b2 0xc34368810b09a2 0x373443a41d98dde 0x27476181369da3) (w 0x3b0e368810b14ba 0x2252769c7251c09 0x34ba76ac7271a5e 0x3b544854ed78e4e)) (q (w 0xa841a14e019c02 0x4cc026843b1a36 0x2744021808f035a 0x42c475893116ea) (w 0xc343778abb0da2 0x50473243438766 0x15162a2838e91d7 0x1b5c28c8ebb12a9))))) (q (q (q (q (w 0xd0c04e493192be 0x39444ae4343861a 0xd0e1a1897913a3 0x17d4367834712ad) (w 0x221a1a3c30d013a 0x37545a086310aaa 0xd1c4bc895d0b5e 0x17d42fe85190686)) (q (w 0x24c439d86d50dae 0x37345c78e010e52 0xd8c6c6873a8687 0x127a1a1c30d0686) (w 0x29642318d430d7a 0xd1e2fa86d1124e 0x42c49886d519ee 0x3b047008b8f09e2))) (q (q (w 0x17f44e8449f8e52 0x31b445749d18bea 0x17d42fe8a6912ba 0x1b5447b89311192) (w 0x2e3c24f8ecb1b9a 0xd0e39483431c02 0x373436a89d112bd 0x13bc26a87f29263)) (q (w 0x257422882150402 0xcb46e686d50bfa 0xc141b1809d1d96 0xd0e3948b8f0686) (w 0xd0e1a1849f1d99 0x25e44aa810b068d 0x3b0436b86d51a16 0xd0c3948e01171e)))) (q (q (q (w 0xd1e2a584dc8687 0x241a24fc7251531 0xd0c392854b9532 0x145467b890893a3) (w 0x243c5c789d10dae 0xd0e1a187251c02 0x2fa24e8c0dd0875 0x272c61c4b758aa6)) (q (w 0x254457886d517c6 0x1c9c7008967171e 0x23624e5c3431216 0x1b542fa8c390b5e) (w 0x38044b389cb11b3 0x25a41a1890b0e4e 0x1c9c46c43438686 0x272e0858a5c91b3))) (q (q (w 0x4da52ec4c908f1 0x10225f1c1030196 0x2140438e251292 0x3a6a4a4c03f0082) (w 0x29cc52380d71a9a 0xda402f8be30c1e 0x293c06b843a97d3 0xda40858ec31396)) (q (w 0x346c6e6895c9a37 0x2e3c02f8be317d2 0x2fa61a183691292 0x3c42e380b70d5d) (w 0x2946c9827108f6 0x1bbc4798a391476 0x17c0858139061a 0x364a078c60f06d2))))))) (q (q (q (q (q (q (w 0x3acc11985070e5a 0x4e41ab83530d5a 0x171e1b4805f0216 0x3c46c98a0703b1) (w 0x25242e381c51476 0xda402f810b0272 0xda45c78ec310f2 0x4e40528a3881e3)) (q (w 0x1154523879d0206 0x183c539847908ee 0x21e40e2c05f06d2 0x2e3c5f480f108ca) (w 0x3c61a183691292 0x346c0ecc5691d95 0x17c1b48b8f17c6 0x262443d45c78686))) (q (q (w 0x3c62e380f10e52 0x29722e3ca81148d 0x1b44765472d8c22 0x3b425f4c0f10ad2) (w 0x3c65f480f10da2 0x17c228860f08ed 0x2b944f685c697d3 0x346a2e3c05f0c22)) (q (w 0x346e1b48ec30196 0x1b3c1b4810b1bc5 0x25240ec8d8d846e 0xd0c07883690d9e) (w 0x16dc40e41d9971e 0x378e75e8874903b 0xda436789491b1a 0x297a700cb8f0686)))) (q (q (q (w 0x8dc36786031886 0x76470080f09ca3 0x1b4468d886881e3 0x35c3fd41d9971e) (w 0xda45f18a4f026e 0x714705890c9c03 0x14547484e659032 0x17d47554e918e4a)) (q (w 0x3a4408383510da6 0x145402f88191cca 0x242443483690e4a 0x2e3c48781d908ca) (w 0x41c6d141d98686 0x20641b48e0106a3 0x76402f88690d9e 0xd0c5c780f103b3))) (q (q (w 0x281c06f843a81e3 0x1b4468d887c940f 0x13ba700c343171e 0x14c51c86ad0f3a) (w 0xda409b81351d1e 0xfc2e34e6581b6 0x17c5f181371a9a 0x2e3c578897901b6)) (q (w 0x3804232834306d2 0x3c47008de301e2 0x36c455688f681e3 0x4ec04781e10322) (w 0x17c304859d14be 0x41c57885151192 0x1ca41b480db1cca 0x36346f18ecb0d9e))))) (q (q (q (q (w 0x2e3c07886cf1292 0x346a078c34306d2 0x14546fa4a5f8da2 0x2e3c07881d8955b) (w 0xfe447c40f18686 0x68463c8a3d011e 0x2fc74c8191035a 0x20ac1b481370272)) (q (w 0x31e6578890a83b3 0x21da68dc5f504e1 0x171a6f1c97914be 0x119402f8be31a9a) (w 0x20ac1b48a5f01b6 0x2e3c63c8de310ee 0x522e3c0f10686 0x1b3c5fc83590622))) (q (q (w 0x23c40e8b1a97c7 0x2f8c0818107002a 0x20ac1b4805300b2 0x76240ec2370d9e) (w 0x21dc415836906a2 0x363440e890b0e4e 0x3c446585c71056 0x3542078c343171e)) (q (w 0x2b9417881071472 0x40c09b41d986d2 0x293c4e84351819a 0xda40858ec31396) (w 0x288c10482708b8f 0xc141b4861103b2 0x25242e38465038a 0xd0c1b480f106a2)))) (q (q (q (w 0x10421c41d9971e 0xda41158a7308aa 0xda41a884771446 0x1b442328dc30c22) (w 0xda4078830503b2 0x13ba0eccb8f0686 0xfc0fc8d9d0872 0x38409b832d1b86)) (q (w 0x25246d58da28457 0x8ac0ec86cf046e 0xd0c1b48b8f06a2 0xd0c02f80f1060a) (w 0x17c1a8822a81e3 0x244a0ecc30506d2 0x3c44b5851907d6 0x25d2115c0f112b2))) (q (q (w 0x244c4b5872b1a5e 0xd0e078889d01e2 0x2e3c67b8abd0dad 0x244c4b5872b0456) (w 0x258a115c34301e2 0x8ac4b58a5f1b9a 0x21fc0788913171e 0x136457440f181e2)) (q (w 0x85410087ce8457 0xd4676088908687 0x50c68286a50179 0x207622285c28b8f) (w 0x277a4a4c64b0761 0x7343b249cb860e 0x242a3b2c5ef0bd2 0x102a4e8cd1f197a)))))) (q (q (q (q (q (w 0x316c72549df8302 0x4141154a5f873e 0x1e9e18387a68457 0x242a115c3150455) (w 0x154c72e4abd95aa 0x8ae065822a95ab 0x397a574c6a11b5d 0x1b3430085af0eca)) (q (w 0x1ab42a2460188c6 0x15163d58a591596 0x255430089270da9 0x2e3e39285191a5e) (w 0x1f4c5ab84e10b85 0x2f942d48787130e 0x2e3c6fa45c38bf2 0x255a1a8c35101e2))) (q (q (w 0xd461a88df50a32 0xd461a887251d8d 0x2e3e10082150fe1 0xcf25f1c20f065d) (w 0x2e3617b86ad171a 0x2e3240ec1f11039 0xb4c20f4b8d8d42 0x29d44a7419b8336)) (q (w 0x31e6112829698b7 0x152a2efc2250bbd 0x421a8c72506a2 0x152e18a81431b82) (w 0x5b403885570021 0xe4c13e827713be 0x32c18a81431a0a 0x1f6265ec6ef0766)))) (q (q (q (w 0x1c0c2ab8cf78c66 0xc544d74d8d9c32 0xa5c4ee870c935f 0x1a445844d9d8dc6) (w 0x5360c3814c8d23 0x174a6d7c0550065 0x33141a84dc388aa 0x38066858d849bc7)) (q (w 0x1ca4700880112dd 0x27446f1889b09a2 0x1ca449849d186a2 0x3b341a889d11c8e) (w 0x37344b0493193a2 0x24c64e889311bc7 0x5361c6814d0725 0x24c41a885691221))) (q (q (w 0x1b521a8c93110d2 0x18044b349319872 0x3c444a890b1dae 0xd444858ecb06a2) (w 0xd4448587271262 0x1c2a498c35112d2 0x23644b349d18d1a 0x242c44a87271a5e)) (q (w 0xd444b4893106a2 0x236631983d086a3 0x384a498cec111ad 0x380643283c518aa) (w 0x31540fc82090ff9 0x38064328e01078a 0x24c26f6c2d51bd9 0x24c607888df01e2))))) (q (q (q (q (w 0x1c3e25884af0e1d 0x384e1b7820b0651 0x28a450988dd0ff5 0x12da723cc9311bb) (w 0x28a450988091d2e 0x1d4225bccb306de 0xf8438680b10a72 0x1e443ff8d010702)) (q (w 0x1b8c17c83d9134a 0x17dc5a943e18732 0x2d4e5cc89528ea3 0x299c5c081fb1011) (w 0x15ac2ab87d90b62 0x2e642fa89530c7a 0x1c942a2895514da 0x392e11586ef120e))) (q (q (w 0xcc566844f1bbd 0x202453f820500da 0x126253fc05f0542 0x1cd436f87a30892) (w 0x16542cc82cf0e1a 0x7cc0fa82930522 0x34b40ca841d0836 0x29fc456839f0336)) (q (w 0x1e244c387971006 0x24543c3878b134a 0xd441158e4b01e6 0x24644108d1f0e4a) (w 0x241c49883d91266 0x127c4638df512f2 0xb346aa8d9c832b 0x24142fa81e10b2a)))) (q (q (q (w 0x1e5c5368ad11282 0x39cc0cdc3e10ef2 0x464439819511ea 0x241c49883d90e4a) (w 0xd446fa805f0a2a 0x23d20cac49f118e 0x6541cb83b30336 0x1c9408c88c710e6)) (q (w 0x1454483893107b2 0xd4424f8df500be 0x6561a8849f096e 0x24420cdc0d90e75) (w 0x6544ab81951d82 0x25ca0f9ccc5032b 0x11444b78b991a86 0x36c26884ef1352))) (q (q (w 0x7cc4fd84df0e76 0x14544b04195832a 0x6560f981951d1a 0x6560ca81f31221) (w 0x2af20f9c36f1c8d 0x2e02148c50f032a 0x39b2149c5b10c6e 0x5c474e43e18b62)) (q (w 0x1de439b87910f36 0x112670c8e4e82e3 0xcb224cca130029 0x5225bc30b019a) (w 0x16c414985cd03f6 0x155c2b583d10c6e 0x2bc44bc88770456 0x393a149c90b0c1e)))))))) (q (q (q (q (q (q (q (w 0x2b340198599889e 0x3a6400a820500da 0xce02f8cbd0542 0x245420e81731d39) (w 0x1de439b89a50f36 0x22c41cf81f51a5a 0x24ec1a881190066 0x3c447183d91052)) (q (w 0x259443b81951216 0x242c39383510526 0x115468b4033832a 0x15ac18b42938c1e) (w 0x2cac6de85b10aae 0x1b7e307863d1cbe 0x4143a98acb0179 0x1aa435585b3087e))) (q (q (w 0xa4c31e8e5f1b7a 0x34b418e81e1017e 0x20a449d811902e2 0x1b8c17c83d91056) (w 0x5c639383990c1e 0x5c445882070dbd 0xc644718af112f2 0x288a0b8c90b11f2)) (q (w 0x335c5ad8d430b32 0x5c44b285f712ce 0x25e42888a6d0522 0xcc02f861115e2) (w 0x3c447183510e4e 0x21dc0ca89511216 0x3a8c1984033832a 0x3641e28a1301e3)))) (q (q (q (w 0xcc465887706de 0x65471f819506a2 0x15dc4ee8d008067 0xf6420e8e9d02e6) (w 0x1ffc2ec85e082e3 0x25a20b9c3d9134a 0x2562019c1950066 0x244c4b5872b1532)) (q (w 0x6560198ced0066 0x2c22148c72b1549 0x37c4fc42939336 0x15de0f08b6a86a3) (w 0x13ba14fc633053d 0x16662288af9109e 0x176606e82150661 0x1ab41848ad70fc5))) (q (q (w 0x1b7e0708a130656 0xce019819512ed 0x65628f8beb10a1 0x1b5a386c1e117e9) (w 0x1e8e3938033032a 0x1c9c3d187b712a1 0x18cc42347a38066 0x15ac2ab88468f6f)) (q (w 0x38645f0856e909f 0x1bbc1d98d8c9263 0x241c24f890a9283 0x155c62e47a38f46) (w 0x28a464b499b8ad6 0xae433e49dd878a 0xc141b0832a93f7 0x2af631380c294ff))))) (q (q (q (q (w 0xa8406880e30f9d 0x3a7a565c85f1102 0xf1443b4acd9b56 0x107e280841e9657) (w 0x12a45fb82c5136d 0x38c40f45019816 0x84c32049b781a2 0x2cf435589be8c83)) (q (w 0xab41588d249703 0xde01b80fe855b 0x315401781fd103d 0x3fe1e083290656) (w 0x21941508cdb19bd 0xcbc56583611142 0xd8444d42b1860e 0x9ec1544acb91d2))) (q (q (w 0x59c2ab80831af6 0x103c26f87a282cf 0x804557427b8e0a 0xa5c641870a955f) (w 0x380a5f5c9a50ffe 0x2cac4b44bf782b2 0x83c0fe87ce9907 0x8243e0420f9102)) (q (w 0x83e107820303f2 0x138a3e7c6cf1689 0xd0a271c4cd0a22 0x2d41ca43438416) (w 0x2d162948c02816b 0x1194601c6111401 0x32f634e8628992f 0x371a66dc1f9103d)))) (q (q (q (w 0x8cc4e74cdf8196 0x42409c4ced8272 0x9c415d8ae5139e 0x184402f853304da) (w 0x31363668c4c9a03 0x18445728763011d 0x43409f80bc8ec7 0x1d8c1198268821b)) (q (w 0x117209fc61115ca 0x1bdc0084d178942 0x15442b0854b8a96 0xe60e480389a3f) (w 0x26dc43e41c986fe 0x5de0bb819c936f 0x21c2026c04d0151 0x386431b819d8a9e))) (q (q (w 0x2e6c5824d258e06 0x2e6e2d482d103d6 0xe5c37785631a49 0x34b63248c4e9a4b) (w 0xec26aac2f918b1 0x98434143b18c8a 0x2c363688b0c84c3 0x35ee01f8111011d)) (q (w 0x2c1a6c6c05904cd 0x18f46f04b07860a 0x12ce1b684b29b7b 0x2d326e3c3b91c41) (w 0x16f45974b4d89be 0x1af636786bc965f 0x395a51fc6cb147d 0x1b247384ddf8d96)))))) (q (q (q (q (q (w 0x2b562ad8ad49bc3 0x6525d3c40f174d 0x36466f41958b26 0x2406092890099bf) (w 0x359248ac1251229 0x6e46e94d65877a 0x31b62ff8c6c9ba7 0x2c9a453c6cb114d)) (q (w 0xebc2a54b278dde 0x1cb602e872c8a97 0x2aea6fac53115ad 0xc440864abb861a) (w 0x347e1d78d1e821b 0x1d2a687c1251a1d 0x1b14462474b8e4a 0x2d6e2958b5a918b))) (q (q (w 0x262a6cbc6a11b2d 0xda4598498b8d9e 0x171e18a85c69663 0x177a710c00d1d59) (w 0xc74945df8bf2 0x25062b489409c8f 0x190246ec36f11b9 0xf1c0b346418006)) (q (w 0x392e09286d682cf 0x2e9272bc1250db1 0x4943c24ba5824a 0x359e6cd8d668f0b) (w 0x12ea65dc6031975 0x1b2c71544bb8006 0x39563678e549c57 0x2f0a125c0030495)))) (q (q (q (w 0xc3c0ea4bc3875e 0x36761ef8d9c83ab 0x3a0272ec5f90db1 0x4940b94e6586ca) (w 0x2b366cd8acc82e7 0xa6a34cc6c50d31 0x1254496429b80fe 0x24b63048b5a8d8b)) (q (w 0x177a598c6cb1661 0xc346b345df8d86 0x32ee3678cba96b7 0x367225dc6cf0975) (w 0x1ad472e4d678d7e 0x39763678e649b3b 0x1b1214dc4890535 0x25c0bb46c58b6a))) (q (q (w 0x139a04bc41d0836 0x72414b41778886 0x218a0e4c2fd0dc6 0x1a242394443928a) (w 0x2400987c6928b 0x2ee05d83469ccb 0x36521a3c3611565 0x1f3a559c3610d9e)) (q (w 0x2c401b4d9586c2 0x42c42d403782f2 0x1dac3f540b192c2 0xad430b81c90af6) (w 0x1ffc14b8ac90e16 0x5e617e89a50f22 0x72605e869f1471 0x9ca15ac20919b5))))) (q (q (q (q (w 0x1c9c400457b8d66 0x85419646178d66 0x15542a5476b81ba 0x37c50c4ac98ace) (w 0x26ec5888be49433 0x15422a8cfc9623 0x1f3c64b4cdb8c16 0x14cc1b4805f11e6)) (q (w 0x39b60188438992f 0x17fc49285cb0d7a 0x6a46a84e718b5e 0x3a063078a729ce7) (w 0xd46528835119dd 0x265a746c4510c1e 0x16c46f74e918ece 0xca41848cca9bdf))) (q (q (w 0x1afc5f54e938662 0x3a6637c86ae97d7 0x174a74dc63f0b95 0x187c1c94e9f8c7e) (w 0x108650484209d57 0x184012802319dd 0x114423b84710142 0x282610183768143)) (q (w 0x33be220845f08e5 0xcf411482271685 0x17c53142278676 0x2d0e1868c9694c7) (w 0x103c019827b10a1 0x20f264bc6b30e0a 0x118c6014ead8ac6 0x2c001880c9d77)))) (q (q (q (w 0x2eee1b48bba9d7b 0x1af43e3844f0011 0x1ab435284d716be 0x350c5698cdd08c6) (w 0x18cc0ce4cdd8da2 0x34fe1018d3e833b 0x3ab664b8ead10b5 0x144402f8ebb12c1)) (q (w 0x1b5c2fb89730a1e 0x325c393889b0daa 0x185e30b8ead0d66 0x3aee46784631191) (w 0x325c760c5630e75 0x158c4b786178c2e 0x185e30b8879192e 0x298e1b7861114c5))) (q (q (w 0x325a761c61712ad 0x185c4398ec30ac6 0x3a7e2268e9e8c2f 0xf344748b4311fd) (w 0x3ab464b83d307b2 0x9bc0818cec9687 0x29cc0218ae5148e 0x336c02f8c031ce6)) (q (w 0x33b61b4860d0a66 0x39ce7568617192e 0x34061b7820b1a01 0xe541c6815b1355) (w 0x8b440d840b011e 0x3a74166816f04d6 0x1c9c382840f0836 0x24520adc31300be))))))) (q (q (q (q (q (q (w 0x1e644d289871d22 0x291c0fd815b0f2e 0x164c43e81b10456 0x20dc41a89471686) (w 0x33f42268d6919b6 0x258423186170c1a 0x39cc4748af10a22 0x3ab4299805f1806)) (q (w 0x3404468415b992e 0x14444b0815b072b 0x3ab430b8c9715e2 0x1e5c0b8415b906e) (w 0x1acc39386d502e6 0x25842318973072a 0x300c4748af10a22 0x164c299805f19da))) (q (q (w 0x251c30b8ead192e 0x23fc3718837106a 0x27442f2415b82b6 0x1e2c3c487491006) (w 0x179c22f85e112e6 0x23a446882230ca6 0x298c505867d1806 0x14cc262805f19da)) (q (w 0xb9430686b30e4e 0x2d0c0ad8b2f116e 0x56e7568617192e 0x34e45758e0716bd) (w 0x1b342318d4319ba 0x14cc3058d2f12e6 0x3ab430b8c970e4e 0x25840ad889b106e)))) (q (q (q (w 0x325c7608af10a22 0x5c655588b682b7 0xe563518b411ad1 0xe5c30a89b71701) (w 0x1bdc6e0440b82e2 0x185637b8eaa8bc3 0x2a2116c22d03bd 0x18f438149d180ba)) (q (w 0x38642b1819c9557 0xeb40cec6ef0e06 0x2d7e3938c869687 0x2e0601e804104d5) (w 0x30a062c0c502ed 0x77435740c38c4a 0x1c6c1c684dd1706 0x5de37a8deb1a0a))) (q (q (w 0x137648e88250f59 0x38c3d6c215065d 0x247607187c6904b 0x17ec27f86bd1169) (w 0x220436d88a70bea 0x323c45944ff86c2 0x2f8e0718be28d7b 0xa0c643c5610025)) (q (w 0x33761bb832a99b7 0x27424f3c54913cd 0x161471449d195ca 0x1b5a676c71d0e36) (w 0x1ad436b4cfd9cd6 0x34fe69f83769a03 0x33b44c1806b13a1 0x1c6c331871d0b0a))))) (q (q (q (q (w 0x3e43bd4dc18982 0x381e0638d550a26 0x179226ec93709b9 0x7c4904e2988c2) (w 0x3d471486930b5a 0x31c092811f066e 0x1d743bc87dd05f2 0x1cd43d48d550f02)) (q (w 0x27aa00fc8291276 0x1d5c01a40f582ea 0xd628984f11912 0x520bac51d1c95) (w 0x191c6828b170536 0xa841d782eb1386 0xa6e03584c31056 0xcde0c485490b19))) (q (q (w 0x16b637486f511fd 0x1c0c319854f110d 0x232447b83ad1c32 0x1a4e2d68a9d12c2) (w 0x38642c3865b07a1 0x25a41d6871d0e36 0x20c2b747578d92 0x24862c3865b17e6)) (q (w 0x161c32d8e6f0add 0xeb438e871b1c32 0x270e36488e91176 0x232a3abc72b0ead) (w 0x2a943abc7570e56 0x270e1e684df1386 0x270c46a829111f1 0x270e1e686930b5a)))) (q (q (q (w 0x1c0c5f08633110d 0x23dc1d683071c32 0x27ae2d689611192 0x1c7438d8e191241) (w 0x270c4f54921875a 0x23044b749c3879a 0x1b6c2fd85fd12e6 0xad40278d1a9183)) (q (w 0x43c40f8ae50db6 0xd1c58d8c0f1802 0x230444d8acb1b62 0xc3460486cb0666) (w 0x137c49083cd16be 0xc3436585ad079a 0x352468088ce809f 0x16b43ab804f11a2))) (q (q (w 0x326470c404f879a 0x1c6c2c3865b188a 0x16b447f88bd0e3a 0x1b2c1e689eb009e) (w 0x14741e686931386 0xf3454e8968809f 0x34044b9434792c2 0x226a349c3051b2a)) (q (w 0x1a4e1e686931182 0xd1c39588e912c2 0xd1e468804f079e 0x21f23abc5cf12dd) (w 0x15844b449218ac2 0x1a4c47449c390fa 0x2d044b74693879e 0x1a4c4908a3693d7)))))) (q (q (q (q (q (w 0xd1c37986f1196a 0xd1e02788d112c2 0x238c6a4872b1c11 0x1a4e5af897d153a) (w 0x3992490c3c50e75 0x150432d8b178022 0x1b245f9c56b0e36 0x30244be873b060a)) (q (w 0xf3c349830516be 0x1cac6804693879a 0x232c6a488cf1803 0xf345af897d153a) (w 0x1a4e1a3804f0d26 0x1b2c4be8bf310e9 0x23841828b5f1812 0xf341a386931192))) (q (q (w 0x13e28e804f079e 0x5dc1a3cbe31a0d 0xf3426f887d0756 0x23fc18385ad09e2) (w 0x33d46434693879e 0xc1c6f5832f136e 0x26dc66e4c0f8756 0x303c643c1cf056a)) (q (w 0xeac73e838d1036 0x16b41e6840f0232 0x1b1c1e788ff060e 0x1a4e43e88e90d26) (w 0x1a4c607cdcd12d1 0x32262fd86d88d27 0x25cc03589d11136 0x35cc32d865f196a)))) (q (q (q (w 0x1fc0da84cb0e36 0x1b2c35b883719da 0x144c1e68c0f00d7 0x25ba0dac87d0d26) (w 0x17f44b74693979a 0x33766de889b1933 0x1bc437985611969 0x21f40da8c0f19eb)) (q (w 0x82c4db832c836b 0xccc44d8acb16aa 0x72c1c14d01860a 0x111c37385390e66) (w 0x15e469187c90606 0x72e3da87470e6a 0x6d602781b511a1 0xf1438186191cdd))) (q (q (w 0xe0e24b8b168607 0xe342a48e190c4a 0x14e61838d89075a 0x219a2bcc65b1711) (w 0x2f2c3814733879e 0x17d457a47479c32 0x1c7c63785a11512 0x2d0c39945798af2)) (q (w 0x1cce2b188650ac6 0x2d7c4be830310c9 0x1f263958a648607 0x14e418183cf11f2) (w 0x144c1e6871d0e36 0x238a181cb5f12fa 0x2e0c38f45399b9a 0x30540a080830b1a))))) (q (q (q (q (w 0xf143818d89071a 0x18cc60648658aae 0xf14381864510ca 0x219c1d6893090cb) (w 0x21945af897d09be 0xc0c3508539079e 0x25f427883cd0e66 0x18641c1430396be)) (q (w 0x1b2c4be8bf28a73 0xc141e68b5f1812 0x14e438143038606 0x1c6c2a085399c32) (w 0xc0e181873a8e67 0x232a432c56310c5 0xc0c28988650f92 0xd1a027c04f036a))) (q (q (w 0xf3c47441b5860e 0xd1e2dd86ae8607 0x16ee36d85fd13d5 0x17d42fe840b12dd) (w 0xd7455e88a68817 0xe3c0da80b90176 0x6d618286cb071a 0x1f261978a090655)) (q (w 0x238a433c6cb0e65 0x2582453c8f9079e 0x1dea498c3cd153a 0x31c7258d55082a) (w 0x104436b477b8a3a 0x1474092877b0823 0x25a451b8a988ef7 0x3e4498c1251262)))) (q (q (q (w 0x1dee474804f0ef6 0x13a498c931009d 0xde41ab49eb82ea 0x13dc65a80f31b82) (w 0x1c6c6b985730cb6 0x27ac20a8a370e3a 0x103c08c8931099a 0x31c0928319079a)) (q (w 0x1b2c28e8837009e 0x11d2504c87d0ef6 0x1b6423284410bea 0x26e432f80451442) (w 0x1c6c5b38ced0996 0x13c420a8a370f02 0x2e9c4988e4b18b2 0xbdc350877b061a))) (q (q (w 0x49418c83cd1412 0x147441b804f018e 0x17dc31f896e8ef7 0x8dc12d89730d06) (w 0x17d41ab835d06f2 0x130408f86d901e6 0x1e0420a8a370eba 0xf3c6428e4b11d2)) (q (w 0x1bcc37885ad196a 0x14743bd86a70d36 0xc641e6840f0232 0x130602780c7024a) (w 0x259c0478091003d 0x35242c586530cc6 0x20ac364871d0e36 0x2d7c260897d153a))))))))) (q (q (q (q (q (q (q (q (w 0x13c1eb83d5079a 0x13c09288e30822 0x2d7c260897d153a 0x96c341401f879a) (w 0xd5c1ae837904be 0xf5e519875887ab 0x70c25482d90151 0xc3470c856b0792)) (q (w 0x47c02280f307aa 0x190c26183d716ba 0x161c2c5865b07a2 0x46438e871b1c56) (w 0x13c0638319081e 0x25f454e882b0d92 0x70e1e68b5f0982 0xc346f5829b07a1))) (q (q (w 0x23e455d884b17fa 0xe7c1cc88771162 0x20ac00f81c3072e 0x13044be8a9d009e) (w 0x392a00fc3cd16be 0x7e00f804f0e56 0x221a0e1c1251531 0x13142af854f15ea)) (q (w 0x392c66986d90bea 0x13040278125081e 0x392c027401f803e 0x7e28e801f082a) (w 0xd5c1ae825f06f1 0xa6e2898e4a84bf 0x15e21ebc5f71cad 0xf34471855f0a9e)))) (q (q (q (w 0xf5c3f844a98982 0x190c63080090022 0xde4117825b186e 0xd5c1ae825f19da) (w 0x352436583191812 0x31c17b8b7084b7 0xf5212fc513099a 0x96c1e88643097a)) (q (w 0x3cc38d865b04be 0x1b2c38e857309ee 0x31c26681250a26 0x103c5af831912fa) (w 0x1b2c38e853d0232 0x1cac2548b5f12fa 0x13c1e68e070536 0x494208801f0982))) (q (q (w 0x7e027801f0a26 0x7e00f841513d5 0x13e250864914d5 0x96e32d856b07a1) (w 0x25da12fc51b07d5 0x155c14f429b9c2e 0xf144be8e190e06 0x21fc5af801f12ee)) (q (w 0x385a14fc01f16be 0x25dc0ba83d58e56 0x7c5af829f11a6 0xa7e32d8d4a803f) (w 0x1c6432d85610705 0x105660c88e88823 0x2a746b985611b59 0x154465a44a98d92))))) (q (q (q (q (w 0x1c6432d85610983 0x33d427bc5810d92 0x258460c8a370af3 0x26323acc87d11d2) (w 0x144c552477b8c22 0x23c26589d09097 0x26dc0a8815704fe 0x321c194832f06ee)) (q (w 0xe3c1c68d050282 0x546183887d106e 0x17d44c68cdd0cf1 0x132c2bf87170db2) (w 0x24c62fd8a8882af 0x1dec363889b12e6 0x154465a84110cb6 0x54455181570ac2))) (q (q (w 0x21f441b8a93060e 0x13020a8c4f1184e 0x55e2b0871f0cb6 0x169c2eb8b7912e5) (w 0x10422ebc5f508be 0x17dc2a889730d8e 0xcac1bb820b12de 0x17dc3ab49eb865e)) (q (w 0x30f44b9802d0056 0xc241858b79103e 0x1d5e2fa89eb0d56 0x260c51d82cb1a75) (w 0x1b7434780bf0eae 0x17d40ab85d70d32 0x1ec45ca86d908be 0x15cc3c3878d0f6a)))) (q (q (q (w 0x23fc17e8ce50fee 0x3e44258a3702a2 0x20dc43e88e9184e 0x1d6427884cd0a26) (w 0x7c5af840f0232 0x1b76378841082a3 0xc146cd83611015 0x1d661018b008eaf)) (q (w 0x1d62425c20f0651 0x34143e34759860a 0x315415a832893d7 0x32d2504cacb1136) (w 0x16042b085510dba 0x2302510c6cb0dbb 0x230628e8a21146e 0x36f2510ccf500d5))) (q (q (w 0x25bc34b865f15c2 0x28ce2fd85fd12e6 0x1b62208c5510821 0x1adc28e86cb1466) (w 0x2af618288c112c2 0x158455e86f31b59 0xc141998a09157b 0x28244608961181e)) (q (w 0x544199830510fa 0x1314562840682a3 0xb4c16781cb02de 0x1e4c3958b5f0832) (w 0x1b642fa81570f0e 0x15cc3fb84cd0d72 0x15e44b082fd19ca 0x24ac47f8c19146e)))))) (q (q (q (q (q (w 0x14744a3883511d2 0x5be207801f10fa 0x9d43b0813d06f9 0x65c22381cb0f8a) (w 0x1a3c060816f0326 0x1b642eb86990dce 0x1e4c3da87b109f2 0x1fdc67287870f1a)) (q (w 0x15e44b084cd01f2 0x147443e801f16be 0x1cac51b82fd0d72 0x23a449588ff1832) (w 0x25ca060c947106a 0x117c2fa85fb1a4e 0x1e343d884f90db2 0x258426680f90fee))) (q (q (w 0x28dc060889b0af2 0x23fc45b8c1905fa 0xeac1e0851d0d72 0x30600f887d11d2) (w 0x260209ec63f1745 0x25cc13a80370e7e 0x1a1435a837f0702 0x1e443ad86d70d16)) (q (w 0xccc20e87970f36 0x25a40cc8a37128e 0x2443658ae50dba 0x36644b08b4900fe) (w 0x22dc5328037906e 0x14741d588ff0782 0x2b2c44d801f10fa 0x54406083050666)))) (q (q (q (w 0x17dc65b898c82df 0x28845cf86d90bea 0x1adc41b816f146e 0xdc2788d0112de) (w 0xeac47f83c1116e 0x46400f887d0a3a 0xc141998acb0d96 0xde0a880c11136)) (q (w 0x1adc36b8abd146d 0x147401b88c112c2 0x544060830510fa 0x3061fe8354806f) (w 0x54637a83070821 0x2a745798401053d 0x5be27886f50aa2 0x22ea0c9cd570839))) (q (q (w 0x65e36b8aa5024a 0x2e2a0e5c65b0705 0x317a14fc4c50b02 0x162438e42cf8de2) (w 0xa7c562898285a7 0x25ca1bfc837098a 0x226c5f28a331562 0x147436c85f506fe)) (q (w 0x25844d286c90b02 0x355446280f30ef2 0x49400f88e91a1e 0x12a44b0437f91a2) (w 0x16b447f83fd00d6 0x17423a406b85f6 0xa7c27189608823 0x20dc2628ac51306))))) (q (q (q (q (w 0x106628e86d90bea 0x25bc3798dbd0d2d 0x17ec2fe8a3312e6 0x26e436c84191136) (w 0x4940358c590f02 0xdfc28e86cb018e 0x28dc0c9406b91a2 0x1ac4b481990a36)) (q (w 0xdc43e88d1018e 0x1ae7608037803e 0x1d1a0c9c63318c1 0x147446c872b154a) (w 0x2d7c4be8e190e06 0xdc1e2855706ff 0x155c31983828833 0x2d7c4be87031c32))) (q (q (w 0xc143658037078a 0x106639d806b0832 0x111e20c8865006d 0x22ec254c72b0e41) (w 0x13e620c84471196 0x307462f82371a81 0x233c32f8e671bc2 0x1b6c35a88c90bea)) (q (w 0x232c39583eb1b9a 0x218c01b856b0d96 0x106422388cb0a36 0xbec46a441989f2) (w 0xaf44c2444785f2 0x21ac38d858b080e 0x103c36483170cb6 0x256a18bc1250632)))) (q (q (q (w 0x2dc418b84cd07d6 0xdfc1d98701088e 0x158c28e856b0aae 0x2d7c01b897d0e76) (w 0xc5e20c80c7024a 0x38ac12d8c0715e9 0x20ac1e888d90bea 0x155c2b583eb0db2)) (q (w 0x1c6c202858c86ff 0xfac1e8825b10d6 0x14742b5855706fe 0x4945af803712fa) (w 0x1ac18b86cb0832 0xbe45b840378e76 0xc5e3198c3480d7 0xdfe3658b9f19d9))) (q (q (w 0x106631e8b230ba5 0x1a0227cc4c91639 0x197c3038ae51762 0x127413085d28a37) (w 0x9862b7863d0942 0x30622bcca3717e1 0x14745a34589946e 0x23c5518d7c8baf)) (q (w 0x2d7c12f8e168d0b 0x350c272425f806e 0x258c43f856b09cb 0x25dc12f86b7165a) (w 0x25da01bcb5f006e 0x8043e3425f8ac6 0x135c2c385068d17 0x2f420081168d1f))))))) (q (q (q (q (q (q (w 0x5ba08bc1431a0a 0x3e43c2416f8ac2 0x1b762c081508d33 0x1dea373c0bb0d5d) (w 0x20dc55181510e2e 0x1b74183839702ee 0xb945c0891c82a3 0xa841018b6b1a3e)) (q (w 0xdc26f861102a2 0x380c0094151860e 0x5de1cb8159136e 0x5dc19781170569) (w 0x1b2436585610aa2 0xe5c08c81510d3e 0x5ba08bc307006e 0x36920a8ca9d07fa))) (q (q (w 0x5de1c68deb03ba 0x73c0e986e70725 0x5dc1fe83770652 0x38c06887c702a2) (w 0xe5c26f840f0232 0x54601b8837060e 0x2e0c39185810369 0xff44948deb19b6)) (q (w 0xe5c207832b06ee 0x137c08c8151060e 0x5641c94151806e 0xcac19489b7039e) (w 0x4640a886cb06ee 0xc1c01b8397081e 0x5663588bf082a3 0xa845f18d1f103d)))) (q (q (q (w 0xdc1cb811702a2 0x2a944744117860e 0xe5c4db8a2906c2 0x54601b8a370a3a) (w 0xe4c1ff8b93050d 0x7e415a81431a0a 0xe5c26f8151065e 0x28220a8c037060e)) (q (w 0x3cc27f841f05a2 0xca41bb833303aa 0xe340bb81cf03ba 0x7c26f840f0232) (w 0x2fc183851d072e 0x5de01b80d1136e 0x5dc1fe858911d1 0x5444b48199146e))) (q (q (w 0xa1c24e89fa82ef 0x17d45c9856d17ce 0x37ac0e78b830db6 0xcac1bb83fd1252) (w 0x4640a88177191a 0x14741cb84df081e 0x56401b8a37060e 0x2a941584151946e)) (q (w 0x147412182030752 0xdc1cb828d146e 0x377c552881282ef 0x3443e3803f0082) (w 0x2f8c1508a370a3a 0x5441838037072e 0xff460489ea8333 0x5dc0cc832b06ee))))) (q (q (q (q (w 0xa845af840f0232 0xdc1cb815117c6 0x45c51b8159060e 0x1a644b0411791a2) (w 0x23a40ba841702de 0xdc063851d003e 0x15840044151822e 0xff45fe8deb1a0e)) (q (w 0x12fc1cb8151061a 0x15e408b840f006e 0x90208bc117024a 0x1aac1848e41058e) (w 0x17d4197815704d6 0x1b6405f804508be 0x1ec408f8123172a 0x33943c685730eba))) (q (q (w 0xb944b080f90fee 0x80c20a841709ee 0x1ae428e8397003e 0x5c447f88e905fa) (w 0x7e08b8037174e 0x7c44d840b0db1 0x2e9c47486b90a3a 0x2a9200fc117006e)) (q (w 0x1474474801f146e 0x2d246088d6a803f 0xcc44db822f16aa 0x46410183611b32) (w 0x48e41b83050d96 0x48c44d840b0db5 0x7c0b8851d072e 0x48e08b8037174e)))) (q (q (q (w 0x132c2b08bd50981 0x48c51b837f05d6 0x45c0b8801f106e 0x34fa00fc73b006e) (w 0x3fc1cb840f0232 0x28da07fc03710fa 0x32d435185bb0ac2 0xccc50486f30de2)) (q (w 0x32d443e80ff0d4e 0x1bcc3788ba702e2 0xe5c00f86a70dea 0x37a200fc51d006e) (w 0x147401b8397154a 0x3fe00f8b5f12fa 0x158c07f872b1d09 0x7c4be8037072e))) (q (q (w 0x218a07fc73b16be 0x219a08bc861073e 0x25f407f830d07fa 0xdc1cb801f16be) (w 0x30c41cd8c0c81ff 0xe5c38185570c66 0x7c01b80ff12fa 0x38c670412396be)) (q (w 0x25f41cb8a2482a3 0x48c61f8b5f003e 0x97a00fc03701fe 0x258a01bc01f16be) (w 0x2fc46e68b2d09ca 0xdc4b5872b0ad6 0x21fc5af801f12ee 0x179200fc01f16be)))))) (q (q (q (q (q (w 0x1e3c3a4833f0d2a 0xde36187c30f7e 0x9a207fc6a31c29 0x16c41c1412383f6) (w 0x116c74d41578d56 0x5be1888c1a82b3 0x13ba05ac3150169 0x37ec38141779c46)) (q (w 0x317a0ccc3c70ad6 0x147c55241b58cb6 0x75600f895683a7 0xa420eec4650e59) (w 0x147c1f542038a3e 0x94e0f7825284bf 0xa46182835f06a9 0xac60dd8e770065))) (q (q (w 0xd52175c60b14b9 0xd1a1bfc1cd03a2 0xd1e2c68547092a 0xea6073816514fd) (w 0x102e07381650655 0x1bc435786210e45 0xc143ea8011068a 0x1bc468c43458d96)) (q (w 0xc143658e53082b 0x25846e68910882f 0x116e61c86d8883f 0x1bf47358bd9083e) (w 0x15a41d4840b06c6 0x10e21d4c305082e 0xea2205c085021a 0x39c2ae84ef0a46)))) (q (q (q (w 0x80410a843a8753 0x159c0e5441795f2 0x57471e41cb8e46 0x273453f83450436) (w 0x2c00280e718aa 0x1abc313861b001e 0x1b2c26a83050de2 0x107e2b385550022)) (q (w 0x27441a2821b0659 0x107c1e0816b02be 0xea4291858d0992 0x13bc007800b000a) (w 0x159c2aa83050aba 0x2c5cf80e709aa 0x3144632416b880a 0x134429184ee8753))) (q (q (w 0xc144e6803101ce 0x72e2aa81ca883f 0x159c1c1865b0e31 0x1b2c2aa855d0b1a) (w 0x1bc472944c1860a 0xd740158eb48997 0x6240c6816d0faa 0x21420281cb0306)) (q (w 0x39c36584cb0982 0x382a260c305139a 0x107c40f44cb8d6a 0x130426883a90ad2) (w 0xc143658567139a 0x186c3138e3c883f 0x1f54357821b02ba 0x4408786f114a6))))) (q (q (q (q (w 0x107c002800b021a 0x29fc26084d10752 0x1b2c18280e7139a 0x72a0aec5670aaa) (w 0x1f540b5810f068e 0x1b2c18280e7021a 0x5ae0ae815f0aba 0x1bf44888a3716a1)) (q (w 0x23a0e5c5690aba 0x1f546cc810f03ba 0x366c20584390436 0xc1419183a90062) (w 0x57c1e085670d96 0x77607384ef02ba 0x1f541a2810f0b19 0x157418280e7021a))) (q (q (w 0x5740af85670aaa 0x259c28f8858821f 0xd8c36d86d50d6a 0x28dc0e581dd065a) (w 0x39c18286fd1222 0x245a0afc5690aba 0x125c009843916a2 0x105400883830012)) (q (w 0x159c4888a3702be 0xc1437e86cb0aaa 0x57e2b4855d01ce 0x4c351843b16f1) (w 0x105400883830012 0x17dc3f841cb8bea 0x1bc462880091cb2 0x1fc42fb87e8868b)))) (q (q (q (w 0x143c2918cfc868f 0x27a41c143a99c36 0xd160e58345068e 0xcb40b584ed03b9) (w 0x3c008810f0de2 0x57c0e583a9068a 0x15542b38911146e 0x39c18286fd0d96)) (q (w 0xd0a087c55d0ad2 0x2d442fa80ff0bf6 0x5dc21d8b870fe2 0x441c180090026) (w 0x244451b810f1cd2 0x1b2c37e830501ce 0x159c2aa855d0ad2 0x2e7c2ce89e481ff))) (q (q (w 0x1b2c6cd837f039a 0x25742fe8892821f 0x28dc36d86d70d6e 0x4ec5ec815f9222) (w 0x366c08787c7004a 0x854345410f8d96 0xcb46cd8d9f021e 0x15742b486fd01ce)) (q (w 0x1354268815d02ca 0xc1407f86a509d2 0x37c40af410f8d96 0xd841b1832317b2) (w 0x13442758383021e 0x57407f86a90d4a 0x15a42ae85550ace 0x3fe36586fd060a)))))))) (q (q (q (q (q (q (q (w 0x3742087c1711221 0x80421e415d8cbe 0x5963b785c482bf 0x33020afc21502bd) (w 0x8d469e416b879e 0x1b2c303899482e3 0x72e1178e2082ef 0x77624484950ca1)) (q (w 0x1b621a2c6c71bb1 0x102e09283a98a3e 0x358c2e886491cc9 0x1ba43d143e187c2) (w 0x2e7a20fc12512fa 0x13063658355159e 0x373442c8e6310a5 0xda442a83691732))) (q (q (w 0x13a62b4883c89cb 0x13ae18283611551 0xbec0fa839d0635 0x13de3798ae089db) (w 0x2db227fc5530d0d 0x1b2c0604547874e 0x15e629e858e8183 0x118c52c89d7031a)) (q (w 0x143c5ec86cd09a2 0x1de43dd84f48b13 0x16ee1ef8ba48b3b 0x171643486331335) (w 0x31ea2cbc5970dad 0x197c6d445e58c16 0x189e28b8d9c8c43 0x1a1e09286b71191)))) (q (q (q (w 0x10ea345c2231201 0x183c5f48af703f6 0x1bc433346999d1a 0x114c2258e488ccf) (w 0xcec0bd80fc8897 0x6e421940fd867e 0x10ac0dc83e88dbb 0x41428446e78866)) (q (w 0x365c3e7472189b2 0x1b8c3f746078c0e 0x12a396c12505f6 0xacc12280190126) (w 0xc7c090811f01ea 0x1e0c39e85b9067e 0x4943d987b9134a 0x6607c80c705f2))) (q (q (w 0x12e28c8a5912cd 0x3d601684a508b9 0xca090c60f1b85 0x135c2818aeb0b0e) (w 0x281c09b4245824a 0x1b440858d5d149e 0xace02f852506d2 0x9b2252c5af1649)) (q (w 0x1b522dcc05f0c12 0x1cfe2fe873d824a 0x19ea3a3c60b156d 0x3aa3adc6050cb2) (w 0x1d862ac80eb8a9a 0x1dbe318863f0011 0x1a9c06c836d19cd 0xca41848cd08ef7))))) (q (q (q (q (w 0x1da401c47858662 0xc447478b308073 0x2cc23b4c3690206 0xda4187822f1b1a) (w 0x7e410487f08f1b 0xd5a3d1c0d90ed2 0xc14007810318d6 0x2e3c4b647b186c6)) (q (w 0x3fc43d47b3991e 0x1fc09f47b592aa 0xc144198b310f46 0xc1419647a386c6) (w 0x1e8c44c87b10f66 0x36407f89550a32 0x243c395836310f6 0x7c3da47a38d96))) (q (q (w 0x25d448787a310b2 0x9ec2b489548f47 0x243c2c987a30d66 0x25ca3d1c97310f6) (w 0x1e8e3d1896714e2 0x11ca3d9c0cd1789 0x21ea3dac0dd1a2e 0xc141af809d01b2)) (q (w 0x21ea3e1c52b0f46 0x37ca3e2c7a30dfa 0xdfc44c896d07e6 0xedc3c28a29144e) (w 0xd7c007800701da 0x255428e86d10f46 0x33443e188590f8a 0x3b46c3887a81db)))) (q (q (q (w 0xb7c4e040ed8f46 0x21623c2c42b085a 0x144428b8955169e 0x257c3d1835f060a) (w 0x33f23e1c97301da 0x28b2076c7c301da 0x1f0e219842d07e2 0x1e1463a83ef1381)) (q (w 0x25d4076872512ce 0x20cc4b983b9057e 0x1c6a076c7a306be 0x31fc43d47858d92) (w 0x1f1628e8bcc8f47 0x1f1e37686eb1c6d 0xa7a3e7c6331c6d 0x14b476747ef97a6))) (q (q (w 0x15ac43d47f1898a 0x17f41d448658f8e 0x21ec2ab87ce90cf 0xee443287031c32) (w 0x23063c2895e90cb 0x702432c86512e5 0x163246ac0810112 0x94054491d8312)) (q (w 0x26063a588589253 0x1ae472d8a9912a9 0x243c39580ed11ce 0x29c44b340ed90ca) (w 0x3b64b980ed10cb 0x70a4b3c20b0ba5 0x3b446789838e56 0x261472d8954930b)))))) (q (q (q (q (q (w 0x42c4798e74930b 0x2c9c38e8deb123a 0x1bd418686cb0766 0x1f3c381491d87fa) (w 0x35823e7c5570ad6 0x14c41a8498d877a 0x1f1c381435188a2 0x25cc31e856b077e)) (q (w 0x25b443d8985121e 0x10c427c8bb48f8f 0x18f40818a411cee 0x8bc091496d85de) (w 0x26560298d908247 0x20cc02c8bb50861 0x243c1b282ef035e 0x26ac04749c1930a))) (q (q (w 0x28ac723802b020e 0x3b4419888f0776 0x9c40d787c70b7a 0xbbc1b289c10cae) (w 0x3aa2447c985121e 0x2ed41a68dd31c8e 0x195c540826f111e 0xd9417788331382)) (q (w 0x21ec3088985121e 0x1a046bc84f8911f 0x270626480810c22 0x392a447c88f1301) (w 0xefc43d49818a3e 0x31fc7088d0c939b 0x25d461686cb10f6 0xd941778833111e)))) (q (q (q (w 0x5e2447c985121e 0x2604467417987be 0xefc69949e581da 0x7842fa826893d3) (w 0x5e43bc831b0daa 0x2a0c16389750dc6 0x10cc47e81b91cee 0x49441986e70856)) (q (w 0x3b446782f90486 0x37d4515417986e2 0x25544af84d100be 0x1b5454c8a750bea) (w 0x21641b88179077a 0x1f1c2de812513ca 0x233c4c2890f05de 0x25cc44788e701da))) (q (q (w 0x25cc4f4887a82f3 0x9a64c2890f05de 0xbbc4198d7710f5 0x1c944ba8985121e) (w 0x3454460495f82f2 0x15a463f89550cc6 0x243c419842710f6 0x239c07688cf130a)) (q (w 0x1c944be8975111e 0x9a442c897302f2 0x9d401c442792be 0x240445a81f50532) (w 0x1ddc4e3862b00c6 0x132427c89d1134a 0x1de43bf80f700ba 0x15a44aa8c591a1e))))) (q (q (q (q (w 0xbe412189431062 0xfdc1e680ed119e 0x2a0c04883ed11fa 0x20cc4ba82ef085e) (w 0x243c3e3842710f6 0x25cc44788e7130a 0x9a442c81790e4a 0x1b245418e308073)) (q (w 0x25cc4e6803880c7 0x243a01cc985121e 0x3de41989850f46 0xe5c4b986ef0f9d) (w 0x197471b41798072 0x19142ab856b0cf6 0x23f41ce8973116a 0x233c07b88d502f2))) (q (q (w 0xe4177859301da 0x261448783710c22 0x5e62a98c3081ef 0x1c32134c3710dcd) (w 0x18944ba82a50e4a 0x19ec4aa8e370cb6 0x21642b485570ad6 0x25cc45a8d330c8a)) (q (w 0x3b4467839d10f6 0x243c01c839705de 0xfa213ac611130a 0x3dc2178b7d1382) (w 0xbbc13a88fd1b4e 0x26144878039072e 0xfa201cc87b1066 0x3de216843305e6)))) (q (q (q (w 0x4942b489a312a9 0x1f1c2fe80ed119e 0x21ec4b980391132 0x3b62958b9c8073) (w 0x4ea13ac53117d1 0x6bc1b8805f0a56 0x109e1de899c8533 0x1c361f3830d0719)) (q (w 0x1dde36586e913a5 0x21923d1c63d1439 0x19aa01cc9730072 0x198c579466b8596) (w 0xc4c4f3838e8f8f 0xc544f347cf801e 0x1f3c5c1838d0716 0x1f3e37a871b0e3a))) (q (q (w 0x1b9c21682ed07d1 0x52418c371074e 0x34001800b0e96 0x21c40a8ddf1076) (w 0xfc020808500fa 0xd9c01948339026 0x20546ef8833100a 0x104042807d010e)) (q (w 0x204c71286b1007e 0x21662b188369067 0x34001800b0fda 0xc00587ec90cb) (w 0x2194419487b801a 0x56c69286169067 0xc0058809003e 0x15a44fe488f801a))))))) (q (q (w 0x21c042807d04f6 0x3400580030ff6 0x1fb41d9819d1076 0x3400580030d62) (w 0x22d66178af09133 0x20cc1f38899106d 0x1f404388151bbe 0x204c01f8041010a)) (w 0x1067 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456776133339972999802994985281808532812906500),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(12,844301706370777187001479634969),(15,5704785945),(19,1026937276964839561),(20,35893375083005421655375114166913409169),(25,1144037463540572278),(26,4353823461293957480455),(27,103669447779559916049842198),(28,1884262),(35,89464347758918368374235141),(36,1787942247279435780),(37,554662427527155343217314701397),(38,62870636594534725597626501),(39,1139538264577581261),(40,9408879935014305194137),(48,756688309946753156),(49,77078245340849499098185862),(53,26599504347342530951946260),(61,14610172612439680614406),(65,139103925723293),(69,74355727132375418844422291),(70,9113493306615820222627),(71,95668115996806),(75,435582699254080346021562379847811234725894),(78,65289927187904619238072468),(80,70126147119328881896915096),(86,93696104699460626340290579),(87,207993875130467734962172903428),(88,1135007721545449496),(90,9224227823599723126931),(92,117658147291287),(93,117661972979867),(96,9408681751889541742758),(97,131403183644839),(98,12544182333624115470341),(100,783714856385847430),(117,38884482953724090928011855450929856664),(118,7932928714642595979400),(120,554653963902589314302353752160),(122,125358554259597),(123,7121289991998519115910),(126,6288235307460345269194200354848786),(127,1148535015250239645),(128,64382199801014222205427859),(134,7748456757111532191891),(135,1135012671697289277),(137,819742003801809042),(138,963857191877664914),(139,810742501396193341),(144,1062975417483559045),(145,70126146975197199670255779),(146,974901),(158,130857253339341),(159,6789226070776663490694),(165,986391685037916307),(166,619035913036677177452637946002),(168,465521072037501319193851764780),(171,9224480048272425828556),(172,70730720768154582065520845),(173,7821991491139132686360),(174,140203303690375),(175,8449559144797226287238),(178,10957852425724612870180),(179,9334831714203461722261),(181,11437445232199628939305),(183,9076766462650938220691),(184,77078097838972648086167721),(185,8376952117346093193693640469700661),(186,70374448865305),(187,1148544913740587177),(188,139104127459372),(194,1135006073687089211),(201,139104127500388),(202,116558433886297),(203,100067638771800),(204,9335178517763719405652),(205,12147957909),(206,139103321948347),(207,237708063957665923211175526406),(218,9408915957763271983156),(225,70375254433845),(226,609135718301465285956023296134),(227,8560329700476840099990),(228,3732416506929425325266455986593936),(229,55617339989819574940057736),(233,70375254188057),(234,138552692711449),(235,9224480046622017118371),(236,7969952807180618244249),(237,7932955736791659724953),(238,1135037413527871660),(249,9334917291942633218112),(257,53330676473881),(263,815242252061605928),(268,1026919682631073957),(270,1026919682362613907),(272,9224241334949502181530),(275,421969743184182849975524084990973204103172),(277,968376734759198867),(278,68310876637340193592213667),(286,819750800968704162),(287,1035923583082487970),(288,1035927981531652258),(290,609132695986992818824632541237),(292,140204712976613),(293,534847829968333896031388483717),(296,257522660409556646080314417160),(297,89464348029142593159110664),(301,77078356129417377795514464),(303,64877696131097),(304,5132024103121369329890029315891356),(306,130855843791017),(308,58337607614447471155159174),(313,69826908061761),(314,1031441425945141401),(317,1008876143438897217),(325,465521676315952699018382164108),(328,9076667383459068944550),(329,255046175757377596626382954532),(331,1396185707433091110),(332,7932969239342459592852),(333,17046683744),(335,140202833797280),(336,102815948365981),(342,2596462902913983509956074580336662),(344,76773209737630265895862390),(345,968391030155321497),(346,1135006623242428562),(351,77078355922232001445683334),(359,9408970000958800429108),(361,9408965512753342562463),(364,97318390186118),(373,1031443075212386440),(383,14499438109751106387972),(385,1135007166018084923),(395,1148557008972865706),(411,123160269340827),(412,1396149973036613654),(416,109413689352324),(417,1031423831544315944),(418,1148545463832297638),(419,8486529183691675041897),(424,8560320691624895258758),(425,855785096552431766),(429,609124836751509062139663032454),(447,9076653869361651818659),(449,9224480051020600803506),(453,855787295844155546),(456,139652339499127),(458,16846201019),(468,64878166155289),(472,16980074669),(488,1053965472738410592),(490,1144053402231095361),(491,56631627546677),(494,11437512782895235981337),(496,2843689420111343348356798588528796240803152006),(500,869299743993495686),(501,64877696319553),(517,57181114638361),(520,8560226107788530884753),(522,9408947492308324597938),(523,8523427203479825195154),(524,841875699832469876908464185364),(527,9335183027963034075189),(528,93394242224476089248718880),(531,1139548160450371757),(538,1459212463857246212),(540,887298196832829572),(541,109412279795844),(542,950348591616016516),(543,1022406185653944452),(545,864793395117391933),(547,102266795630643),(548,76473782516627620800733280),(549,1053962173867925638),(556,69218567076679453313663109),(557,8412724196294982893656),(558,1026937276964839556),(560,21878194247),(562,15436792007),(577,3501383072076922303766703468608220642710798359),(578,846777347407552660),(579,923326993851793540),(582,70375656841257),(583,824258248618221716),(584,986377388634980484),(585,1058434982672908420),(587,128657491853447),(588,554653963902589310454398484576),(591,69826908004437),(594,1062976521021759652),(596,53332018733111),(601,869294244891959449),(602,11437445230550092947478),(603,828761848245592211),(604,7859159754946901352605),(605,70126220757662196756037765),(607,1135012670756855861),(608,77075810226508334688944262),(613,70375657218136),(615,1531273906991308820),(622,529870376669163829950157144080),(625,186922815889428),(626,631417126707561918352190873624),(628,139102516346904),(629,1031424932129874068),(630,1387164214527172653),(633,193132549882357630730099539972),(634,103367511432038939215175750),(635,1148553160883445979),(636,129754184622225),(638,8228216245156708540552),(639,1139539362880618520),(640,71335257356830907565473965),(642,999917878962077846),(645,626461740068109465145184551058),(653,631419242290789703765602738310),(668,76473782570679064679907506),(672,140204243116222),(674,5152351079170898174805637737177238),(675,139104060186811),(677,8043699253277296402579),(696,138554237419676),(698,12618144956902162472982),(699,842272647731642405),(700,139653010940062),(701,8523677761),(708,9371986444117972549721),(710,1008928926708973726),(711,1144037465621479582),(712,1144036915530088606),(715,531478088719728673),(716,69823915664425223462224006),(718,93393873420218248523849798),(725,13134563722822712401961),(726,17114816570),(732,8523224517305122979993),(733,38385608647795939584688148),(736,70375657218103),(737,2089338279965793412653543290380324),(738,139104127287360),(739,57430913249726052638556307),(747,531481387657240601),(748,8449455563656138006661),(751,13208364209366676987945),(752,8670816494189718904986),(754,16980418748),(758,1071984270166769830),(760,1071983719336976550),(768,9335092958719466979496),(771,8523251547150365360297),(778,8744815140217403359386),(779,1026937271796375576),(784,1148553160413372599),(787,463926292795170841),(790,69822587350213885338714246),(796,1044949476048150661),(800,8449455557607280443525),(810,1648386740300103726),(811,8560158545546373832840),(819,1148553160681832623),(821,1144045712696983743),(824,732932745024293793421989322790),(834,77078245480457787938046086),(835,14362771575),(836,95668116070537),(837,1396207697866973237),(839,9408947483511224983702),(840,11437535325083098603561),(841,1135032458342498345),(843,140203572125921),(844,567044850271465191934327406726),(862,8412489987122113380393),(866,4990059617109847447528781114556562),(878,7121289990348714746001),(879,628938829810392122921621594238),(880,9334881263146218397865),(882,234970917046957106232311789917721866099207076770349062),(883,58337607614451869671432326),(894,959372835784401053),(895,89464348029142592689324040),(902,9224241334949502181546),(903,1720445434923180094),(904,1540282755446382614),(906,1139548157295493164),(911,140203706269886),(912,9076770979995400216723),(918,15237582615918338859061),(919,14352044320389790793794),(920,14499438098204019703812),(921,77078356178969066445701298),(922,15089787958356128956422),(923,3449141),(924,3481897),(925,156),(926,8590786613),(927,70375522607145),(928,3579069212452561485833),(929,846777347407585433),(930,74356059205296692592320662),(931,129757741859029),(932,3481959),(933,8523620377),(934,886458763938104537794700689430),(935,1031425481080356997),(936,13208400242012121243718),(937,9076798002144061104275),(938,3350807),(939,1107986125794893864),(940,846777347407716521),(941,129758144553136),(942,3514649),(943,869292046472691846),(944,4746640985562022818356423078150296),(945,6789185538380017156230),(946,609136625549358428175966994597),(947,7969714099904672096277),(948,77075773269958246540673171),(949,8449437547608159756421),(951,130307497607301),(952,257507548283359593711190442004),(953,3547433),(954,69825901404225),(955,1148557008100139191),(957,1130509621490065561),(958,631419546219453162339865665670),(961,3547445),(962,1148555359906619582),(964,3449143),(966,77075773301490041740353689),(967,3547447),(968,3383611),(969,3416379),(970,89070240825423),(974,887309743919513732),(976,26642923591),(977,1139538264443330736),(979,1139513522411446420),(981,1040453574210543766),(982,8449455562006669197445),(983,7121289988698977632404),(984,74357424232831849524830355),(985,55617340025843423485517960),(986,4624924243810295317860981438324872),(987,9335119974269178806296),(989,3383639),(990,35666780062882019718774804),(992,774708206148550700),(993,58337607600940520563802246),(994,531480287071510553),(995,1148555359034204335),(996,475425801314538005363451691156),(998,12617957430),(999,77078097654304170831085724),(1001,3416421),(1002,7859114700806403817619),(1003,3481957),(1004,1053962173800874068),(1006,3383655),(1008,3449191),(1009,1144003375592931454),(1012,1026909785281298532),(1014,89070912028804),(1015,1148541614467588230),(1016,125909182619846),(1017,963859390498111574),(1018,810737003167514676),(1019,11437373172956055093273),(1020,1148547662922703024),(1021,864780198695960640),(1022,819744202422255670),(1023,3383679),(1024,70376663851049),(1027,47152018080079915230937104),(1028,954852191243370580),(1030,729666712316706840),(1032,1396215947962236935),(1034,837765198806908986),(1037,126456052408487),(1038,107598235323386772274356229),(1039,138549337931908),(1041,12617996332616766644249),(1042,8449455562006669271173),(1046,564532698138107373520033136656),(1047,31132238197548901095252000),(1048,76471679376103796976590982),(1049,135798746202166),(1059,1053962173263577112),(1061,56826302738956095213371432),(1063,1139539359122522136),(1068,15100780679),(1074,1843335),(1075,531480287876816921),(1077,140204243247326),(1078,77078356111406828315222185),(1080,128657491853468),(1085,1278087),(1090,1053959422873935924),(1091,1053962173935091798),(1093,539798683283568282616250826892),(1095,76472860080324398998872129),(1107,8264979114614571147327),(1109,57430765657770610398552216),(1114,64683508779089959310057537),(1122,26297272802366881110859801),(1132,9335119977568653639776),(1134,7084396500551558438976),(1141,56826413320329801267052684),(1143,56221692169610204904169533),(1145,7932955738440927092889),(1152,1396149973036736550),(1154,96718788228420168709496880),(1162,1396149973036736534),(1163,1130522268021588116),(1165,15385071002865149321257),(1166,631425893080145748533397659801),(1167,58337570662409229239976070),(1168,16980091061),(1169,1112493574183149722),(1170,129757876101284),(1171,1026937274548166740),(1172,62870636617056572025176197),(1174,1040449724577292441),(1176,56630687997993),(1178,1139511323186667673),(1180,15906586797),(1182,1139548160517480635),(1184,139100771557460),(1186,65289668996545128644722841),(1188,139103590375597),(1190,16980459733),(1203,8707908163811694518441),(1206,5132016664599325343901191979032710),(1212,123159665344601),(1213,117657945514073),(1214,16980598910),(1215,886458763938104537795170590761),(1216,70375254171673),(1217,53332018733109),(1219,3416373),(1220,70376663867493),(1221,77077544224957612397109392),(1222,1139536612759543972),(1223,1139548160517480629),(1224,64878166073429),(1225,986394433817075869),(1226,70126146975193350909665413),(1227,1387141674270367764),(1228,70377267830825),(1229,1139539361471373376),(1231,1026915284316102803),(1232,8707894628271988703377),(1233,64878166155349),(1234,3383607),(1235,2629943),(1236,16913350740),(1237,792721505616273548),(1238,33249445000048514215288873),(1239,9224480046622621261971),(1240,14563590248),(1241,7969700589106730508421),(1242,1535760461839237140),(1243,138550613131413),(1244,3514709),(1245,11363649245956488470569),(1246,8560118005452541993105),(1247,1044961022799421613),(1248,1144040761001844881),(1249,16913113184),(1250,11363649245956354228269),(1252,11363464594523139973161),(1253,9335160511064274591925),(1255,1013405584475758726),(1258,26297272793356932942602248),(1259,9076798002144061595846),(1260,8560320677881603981457),(1261,886400735498763035597200613417),(1262,76471347307688872239079448),(1263,9371810785588483047585),(1264,9076770979996407218326),(1265,140204713017532),(1268,9334921792793481552025),(1270,1044952224827121797),(1271,1071984268623225001),(1272,1396185707433091094),(1273,7859141737247776358536),(1274,128105185050676),(1275,8301904129062719373448),(1276,567045152502920110435027959940),(1278,954858789118541908),(1279,70376663736405),(1280,1044958823105216648),(1281,64878166155329),(1282,531481387657338945),(1285,8449401514412490408072),(1286,1139548160047718573),(1287,97318120980524),(1288,869298094323474579),(1289,846777897163366547),(1290,9334921797192333541524),(1291,7859141725702904266888),(1292,65289853400915678338359429),(1293,9408839395470833500310),(1294,129757943177392),(1295,12544177830023884120084),(1297,70126110225840184721735812),(1298,139104999669933),(1299,1031427681110368419),(1301,4706083584322330994628697533776004),(1302,869292046204256390),(1303,1062978720045375657),(1304,64878166056985),(1306,6899911046515867852950),(1308,74355727132375418508853392),(1309,105015240040582),(1310,7010591510957722460310),(1311,1148520721666203798),(1312,869295345141883030),(1313,257522057164172485525500239908),(1314,139104060219580),(1315,70125667260751747770007684),(1316,1148555359906439351),(1317,1603338098971279396),(1318,1387138925356941332),(1319,9076626847213192241302),(1320,1044961022799683748),(1322,8590975064),(1323,129208187396292),(1324,1040450275608510614),(1325,1148557008704118918),(1326,1044953874094497928),(1327,38688024583650033143226409),(1328,9408668240540568117398),(1329,99517413531801),(1330,8590655575),(1331,1139536614974103716),(1332,38690311993429270745948201),(1333,1062977070912282820),(1334,8590786615),(1335,9408812373323179147414),(1337,70126146975197199200444552),(1338,70376663818327),(1339,1135006073687121981),(1340,8560118008751278309512),(1341,12953501750),(1342,609123930057148854766536884358),(1344,8560118009301034098824),(1345,1148524020670529670),(1346,77076142290422957528449158),(1347,837768498280669245),(1348,6980034645),(1349,65289853292827638014066824),(1350,9224218816401341014189),(1351,1134996177076560021),(1352,115457138711690440658632763),(1353,16845856894),(1354,846779546632364180),(1355,77078097798434753948926102),(1356,70376663818325),(1357,9371810715761507786807),(1359,1139541010738348096),(1360,7121298999747529744544),(1361,1148522920890466438),(1362,8590655543),(1363,828759099802173576),(1365,139105000005820),(1366,69826908004439),(1367,1062977070777671843),(1369,8523220020303370723478),(1370,1139516821281636376),(1371,1062977070778040533),(1372,70124745022643749386526856),(1373,9224218816401340883101),(1375,9335065917327674777753),(1376,1603340847884836900),(1377,725165861937872960),(1378,1148545462288375977),(1379,32644797613770723155132457),(1380,959369536578232467),(1381,1135008823070081064),(1382,609122116668419432823647404168),(1383,101166412513425),(1384,1387144423317872676),(1385,1040449725516931225),(1386,139103926132832),(1387,972894631594500229),(1388,106114751643782),(1389,9408965504504119541894),(1390,130857454403729),(1391,8449581680390569140357),(1393,1139548160517480621),(1394,97318121750662),(1395,1130522268021661844),(1396,999917878962077875),(1398,1139541563380924624),(1399,1108014716520554694),(1400,8523546689),(1402,1148557008972873936),(1403,8560320698775009304709),(1404,127008962683044),(1405,1148557009039663285),(1406,869297544769216676),(1407,869299193029795985),(1409,11363577188362316185625),(1410,89464311135655545251635236),(1411,99517815881782),(1412,11437445230550093021225),(1413,127008962699430),(1414,7932928714643804045465),(1415,1387141124380270633),(1416,31133566376635756515336233),(1417,1044961022799282309),(1418,119859250946199),(1420,96718788228421268221042729),(1421,9076653869361651851427),(1423,455615133428830169469295992983),(1424,8590647381),(1425,1531332181107580948),(1428,12214501430),(1429,1139533863712104544),(1430,17047535735),(1431,15906676780),(1432,9408663734191557648528),(1433,1052319159060041127353035169833),(1434,7969961829224420925593),(1435,6980042807),(1436,1144013821423296638),(1437,1008905833206161504),(1438,8449455562006669402260),(1439,8449478083853298319529),(1440,15369781453),(1442,8302034750497363517593),(1443,64878099079256),(1445,65289927187904617560309896),(1446,1794261),(1447,76472417272896590869577881),(1449,8412670117363917160513),(1451,11363649243207575085076),(1452,1044954974814601392),(1453,74355837817346209709605008),(1456,7932901677101242024083),(1457,11437512780696078565398),(1458,1387144423317872660),(1460,32644797613767974040444964),(1463,11400524734550818103316),(1464,26599504347342530817703956),(1465,9334921800491069710505),(1466,1139539362880946240),(1467,9408965504506401276067),(1469,8560118009301034123417),(1470,9408708775135029731462),(1471,56826413396899792099238028),(1473,131403183644834),(1474,869299194036560032),(1478,767589927709886194533274206263),(1480,129757943013552),(1482,103367511405016791560798230),(1483,70375724294229),(1484,56631627620417),(1485,257522661737762757282076401705),(1487,1148522920622030982),(1488,6980165720),(1491,1135009372758876221),(1492,129208119943341),(1493,11363464595622852927529),(1494,1026915284315185189),(1495,11437841569857289994281),(1497,869298644482179126),(1498,869299743725060230),(1499,139103925674117),(1500,127557846016198),(1501,7969817691493806317718),(1502,1108005919353659590),(1503,7121289990347640987785),(1504,7822230225905956069522),(1505,463042169349179571497212215443),(1507,7969822190145161576469),(1508,1531271707766235156),(1511,55531243233321),(1512,7121289985950198530201),(1515,140203236130961),(1516,123159664853081),(1517,8264871011734195830873),(1518,869298093987987519),(1519,14362787959),(1520,986392784616775858),(1522,11437445230550093045801),(1525,562187348620351752458955774320795462361143),(1526,1044961020786090153),(1527,9408906959908926619835),(1528,70376663719961),(1530,576507485104668697),(1531,8670816494188712140949),(1532,1040432681274597526),(1533,140204243247294),(1535,8670825501939333521581),(1536,56631359111233),(1537,1013428676703101064),(1538,1391671665398423588),(1541,923341289516540074),(1545,71032730632416633300484259),(1547,9224227824150619988131),(1550,1026919682362122292),(1551,8449410519962276364451),(1552,70377267798101),(1553,70375522623529),(1554,6789181034780523896965),(1556,139103724937429),(1557,1071984270166999255),(1558,9408708773487305949344),(1559,7895936130260004798553),(1560,139104127500332),(1561,58337570702943275355152518),(1564,1026943871617933408),(1565,1148547113166889158),(1567,837764099160416317),(1568,56830784998207272559928974162472091673),(1569,74357461333478982599090322),(1570,1053962173263855674),(1571,1139548708125474840),(1572,257522660298858164490768556068),(1573,130857723297937),(1574,8781695141207789469911),(1575,1053962173263740972),(1577,1396198906136059959),(1578,846777897163399315),(1579,1135006623913361540),(1581,7896161297045354455124),(1582,1053962173263904832),(1583,1053962173263806516),(1585,729669461565677652),(1587,13208332683067693391913),(1588,1044961022799421573),(1590,127008962683053),(1591,1053962173263822902),(1592,76471679362600695548346502),(1593,107598382910851810972770345),(1594,7121289989799294533766),(1595,2941237),(1596,11437553339481406758953),(1597,139103792046268),(1598,129757876101325),(1599,869290396399935622),(1600,1053962173263708200),(1601,123157987369056),(1604,64878098972713),(1605,139100905971756),(1608,869298094457921684),(1609,139100905971776),(1610,96718788507646094385455145),(1611,1008922873286893592),(1612,138553766780969),(1613,869298094457921700),(1614,100067638698036),(1615,11363577188362718978073),(1616,1139548708125704244),(1617,139104126992484),(1618,139104126533676),(1619,1139541009933041716),(1620,16980123837),(1621,1139541012483932224),(1622,1139548708125802560),(1623,8590975080),(1624,96718751479049958346686489),(1625,1139527266642337876),(1626,138554170360012),(1628,1040453574143393942),(1629,69823915515782244624154758),(1630,9224484556820459643050),(1631,106115557138476),(1632,11437445230550361497641),(1633,1071984270166646947),(1634,2072789),(1635,140203504943319),(1636,10920972448372451778596),(1637,815240603533221972),(1638,954869236559683668),(1639,127008962420909),(1642,77077581321130277935513686),(1643,1040454672580345942),(1644,12953559221),(1647,729669461565677620),(1649,106115556081708),(1652,869295895300382880),(1653,71335183677956398759051412),(1655,972891877848703045),(1656,64878166073369),(1657,32644797613767974040477737),(1659,9335119974269716103252),(1660,9076622342513851834518),(1661,2941239),(1663,571993586896374400416123781254),(1665,5071142201107727433211534411808914),(1666,9224227824150619857043),(1668,959382182505422996),(1669,14295441557),(1672,139104060530876),(1673,7121289990348245016721),(1674,29319661241962540315353113),(1678,8375794705194437501081),(1680,1112507869512106132),(1682,1139536614907142205),(1683,9408884439712303333544),(1684,9334921796641772249222),(1685,4605438757239141006403171110384577788753887270),(1686,76473302901284455144849452),(1687,8590778409),(1688,140204511649951),(1689,7121289985950198505625),(1690,139104060399804),(1691,139105000054972),(1692,8523427204578195865762),(1696,1108014716520554662),(1697,15772475607),(1698,107598382910851808959569961),(1699,139103724937412),(1700,140204712976574),(1702,7969822189595405746312),(1703,8523220017553987543176),(1704,65288746528717261757423752),(1705,64877696311361),(1708,1148555359436677295),(1709,7933059333877612617876),(1710,968391031162069145),(1711,7859141738347287961736),(1712,139103590383780),(1713,1148542164492017842),(1714,1148557008569901229),(1715,4722938491703327645734),(1716,16845996219),(1717,8560118005452542083217),(1718,70730720768154582065520804),(1719,7969822190145161576581),(1720,14563663937),(1722,9408708775686396182662),(1725,968374536876777616),(1727,1148555360443310255),(1728,1139538264443068597),(1729,8523364142088851890310),(1730,1031443076219551892),(1731,869295345544437908),(1733,1026920231715643492),(1735,129207650386076),(1737,1031425481550143621),(1738,8523251546600475345065),(1740,9408668240540568248489),(1741,1107986675685277831),(1742,56631627546665),(1744,56825417187140972093513861),(1745,69822255308815611099938950),(1749,9076626847213796245663),(1751,7231862351355605778565),(1752,9076640358562769789097),(1753,819747499144962088),(1754,1139548160047554717),(1755,1139548160450666684),(1756,1148543813288624172),(1757,1040457421293019305),(1758,15906676954),(1759,941344691298836612),(1762,139652943757470),(1763,1139516820744904867),(1764,841875700385885745652760748052),(1765,1112518866104737967),(1766,6510272577),(1767,1035944474742546516),(1770,1062975420436258964),(1771,454916894383153193),(1773,819750800968704165),(1774,31133566412661804620914708),(1775,1148520721598955670),(1776,140203706245335),(1777,138552827191361),(1778,9371972910221762240575),(1779,16912924791),(1782,56826413392396192471875724),(1783,129208187396260),(1786,117112082473093),(1787,129757741858980),(1788,130857722839185),(1790,576525630268178473),(1791,8449455562006669320340),(1792,9334881263696175505462),(1794,576525630469578837),(1795,26297272793356932942659609),(1797,576525630402502744),(1798,130857454641328),(1799,1148553157863235759),(1801,8449455562006669369497),(1804,139104999809212),(1806,1878057676240879652),(1807,139102448779348),(1810,104465954168967),(1811,11437512780695071825939),(1813,9408965495708496035974),(1814,1108004270019068039),(1815,8590778469),(1817,1040449725718257817),(1818,7084364964907732607040),(1820,139104194724045),(1821,57430765657765662059315344),(1823,139103255044192),(1824,140203236540614),(1825,1148555359436677303),(1826,576516284150521881),(1827,55617007930405251917725829),(1829,8590655541),(1830,579421832369809290518511001762),(1831,9335106466768831619168),(1832,69823915515782244624121992),(1833,1917141),(1834,75566387153117803982545065),(1835,6980042805),(1836,1053967671761666148),(1838,574474000815766656490729963654),(1839,139103590695076),(1840,9335119983066211582004),(1842,619044377214654560520776073350),(1846,887299847174111366),(1848,71335146784458353721622662),(1851,869290396399902854),(1852,9372085528807668424830),(1853,1135012671696379957),(1855,76473782530138419682844768),(1856,8449437548707067486344),(1857,1062977069368483985),(1859,572022030842208344),(1860,9408668240540568117401),(1861,8523251546599669833878),(1862,69218973125737003147796614),(1863,55616823408919120069165201),(1865,6936804533563037032532),(1866,7896021708000048857174),(1867,7822234731705210650708),(1868,9076816018191502762162),(1871,127558718431396),(1872,67706524349441178915192928),(1873,8264956589474239889504),(1874,55617340003333672759754888),(1875,810733699196231739),(1878,954846692409614360),(1879,6789163017082942587014),(1880,128101695537240),(1881,7969961814379738636420),(1883,13134568225872583958569),(1884,70375724294231),(1885,896315288739037236),(1886,89070643503128),(1887,11363649248705535975465),(1890,64877696294977),(1892,963886875000078401),(1895,1031443076219535558),(1897,572022030842208341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd741f388b50ff5 0x340058003061a 0xfc0208ddf1076 0x17d42878a009133) (w 0x10c01e86d50dae 0x1c9c44c80330d66 0xd741f387fb0d66 0x340058003061a)) (q (w 0xfc0208ddf1076 0x1fb40d88a8a9133 0xf4019888f0a5e 0xd741f387fb0d66) (w 0x340058003061a 0xfc0208ddf1076 0x14842bc850c911f 0x7c4fe89e109a2))) (q (q (w 0x1f4021888f1d7a 0xf9c3fd8087010a 0x2c001830d06ba 0xfc0208ddf001a) (w 0x7c0ad488f9132 0x20da44cc80902b7 0x1f440a8833111e 0x20564098087010a)) (q (w 0x202a419c5811689 0x6c43f6488f86d2 0xd7c6cd48b58266 0x23064098003160e) (w 0x20da467c5fb1cad 0x15a43f648d58ab6 0x239e00680030016 0x5441b872512f9)))) (q (q (q (w 0x34001800b10ca 0x2194392801491fb 0x243e006800b0006 0xe44a1c5fb0751) (w 0xd9c4058ebd1c86 0x1f8c1f98e2506ca 0x23044078125121e 0x2c43280151026)) (q (w 0x23f647e800d0006 0x5447e872b0ff5 0x34001800b10ca 0xde407f87ec90cb) (w 0xc00587e31026 0x37344134379801a 0xde440980431aba 0xc00587fb0486))) (q (q (w 0x2f6c7254379801a 0x202c3ab8369101e 0xc432881306f2 0xde62c9800d0016) (w 0x33e43abce4b101d 0x202400f8519100a 0x204c020803f06f2 0xc00587fb10ca)) (q (w 0x23544154379801a 0x20cc413480b86f2 0x33e44078e4b0a22 0x202c404801f100a) (w 0x10401f83791056 0x1fec43288130086 0x34001800b0fc6 0x1444759882686f3))))) (q (q (q (q (w 0x7c40286d70a1e 0xc1440781250006 0x156c41548059026 0x143c4f088270a2a) (w 0x27f436b8043007e 0xc144078125100a 0x10401f837906b2 0x204c043808500fa)) (q (w 0xc3fd8865106e 0x226203ec00d0016 0xd7418288ef11ce 0x1fec03e87050812) (w 0x34001803f0016 0x204c04380850082 0x1f641b881506f6 0x341b381751d79))) (q (q (w 0x1f4460875682eb 0x1444413435d90ca 0x1ab41ae850f1c5a 0x2c404817506b2) (w 0x1040068003007e 0x230440788651026 0x10641b88e700fa 0x38642ab8633092d)) (q (w 0xefc020869b0e06 0x30ba03ec83710f6 0x1b445788d2f111e 0x1fec39386cf0072) (w 0x20ec006800b0006 0x21403e84091c4a 0x20541bd80410d96 0x20aa020c813010e)))) (q (q (q (w 0x10c01e85191402 0x300a03ec5f50a1e 0x1b52043c043007a 0xc005880900fa) (w 0x1f602086b9001a 0xf439e85f51401 0x5d6407850f0086 0x1f40ba80e11169)) (q (w 0x3401e803f0a1e 0xd1a01ec0030016 0x2c2fa80870142 0x1b54021800d0006) (w 0xf461784d114b2 0x34001803f0016 0x1f428780410d72 0x14143648578807b))) (q (q (w 0x5428a882713c2 0x2c287807d007a 0x10c0068003007e 0x10435c86d7010a) (w 0xfe3748a24807b 0x1a0a021c5fb166d 0x13da03ec2ef0c1a 0x102042c6c70cbe)) (q (w 0x18c433c4041966e 0x31ec0ae8346810f 0xefc39287e30bea 0x5441b872b1032) (w 0x34001800b10b2 0x7d4526403d807a 0x1464020415d818e 0x5441b85691012)))))) (q (q (q (q (q (w 0x34001800b10b2 0x2c00687ed007a 0x7d460240038006 0x1e12005c2f9138a) (w 0xe2006c3ed0dea 0x1754232403d8bfe 0x5d62d780388083 0xe21a3c5b50071)) (q (w 0x17a401c43598cbe 0xde62f7803886bb 0xe2232c5eb0071 0x17cc01c44978bda) (w 0x9062ea824089ef 0x206a11fc5d5047d 0x181401c45798baa 0x16d636780388b5f))) (q (q (w 0xe22f4c6090071 0x17543be45eb8c06 0x17be36680388bdb 0xe22f9c6c70071) (w 0x16dc01c4237846e 0x17fe32c80388b6f 0xe2301c6650071 0x198401c46058cd2)) (q (w 0x118e23180388c13 0xe211cc2390071 0x179c01c42318462 0x8d611a80388bcf) (w 0xe211dc23b0071 0x21b401c465994b2 0x198658580388cbf 0xe20e3c1c70071)))) (q (q (q (w 0x2ddc01c466595f2 0x1b1e61d80388cd3 0xe2366ccc30071 0x249401c46cf8ff2) (w 0x1df663e80388eaf 0xe23f6ccd70071 0x296c01c462d8c5a 0x201669880388ff3)) (q (w 0xe2405cd470071 0x350401c480f9a92 0x20566a180389027 0xe240cccff0071) (w 0x29ac01c481b9a72 0x20ae6938038904f 0xe2419cc2b0071 0x333c01c483795b6))) (q (q (w 0x21666ac80389077 0xe2432cc430071 0x2b4c01c45f18be2 0x21ee65c803890db) (w 0xe2447cba90071 0x31b401c48999b06 0x1eae3d58038916b 0xe2362c6c50071)) (q (w 0x397401c48c19976 0x12ee25d803891ab 0xe2473c92d0071 0x390401c42498492) (w 0x243e72a803891fb 0xe234bc6970071 0x175459649259d16 0x25566d18038925b))))) (q (q (q (q (w 0x373a4afcbd70071 0x30a401c49738baa 0x146028803892eb 0xe24c2c98b0071) (w 0x38cc01c498b97f2 0x18063008038933b 0xe22a2c5450071 0x394401c47658eca)) (q (w 0x16662cc8038938f 0xe24e6cdbb0071 0x2acc01c49d19b2a 0x2796738803893a7) (w 0xe24f3cc4d0071 0x353c01c49eb95de 0x27f65f5803893f7 0xe2027c04f0071))) (q (q (w 0x146c01c4317862e 0xd161a280388a37 0xe220ac4150071 0x105c01c417782ee) (w 0x181e3038038882f 0xe22dcc5b90071 0x129401c45898b12 0x5c60b88038894b)) (q (w 0xe2310c6210071 0x17543d8475b8eb6 0x24762ea891c8f63 0x19aa4e0c5d51381) (w 0x21401c45d58baa 0x198c1fa871e8073 0x19ae2b98712810b 0x28061dc836b0865)))) (q (q (q (w 0x17a42da823706f1 0x18442648410940f 0x28262c98ad48823 0x7c40484931299) (w 0x148c0504a218006 0x2886510881e9453 0x34941088563187d 0x56c2de81930ba2)) (q (w 0x124c50488090c2e 0xcc21f84390922 0x288440686b30e0a 0x23ba2e8c003081e) (w 0x20240ad8397033a 0x203435987050066 0x28242e8840f1442 0x124c38286b30066))) (q (q (w 0xc510880d081e 0xc2498e52833b 0x23be29185028ba3 0x3acc08583671add) (w 0x28ce15d823c9413 0x17b2047c003011d 0xc4fc45ed8006 0xfa600183e893f3)) (q (w 0x273a51bc0031509 0xc56c49cf8006 0xb6600182d894a7 0x2df252cc00314f9) (w 0xc5414a5b8006 0x29c60018aa294d7 0x28ea53ec003173d 0xc5da4a3b8006))))))) (q (q (q (q (q (q (w 0x2a0e0018c3294ff 0x121a48fc003123d 0xc21e44878006 0x124e0018492887b) (w 0x1242523c003148d 0xc21f44918006 0x10e60018438887f 0x31c23afc0030ebd)) (q (w 0xc63a4a858006 0x2a760018ae49517 0x1e72316c0030c59 0xc3fc479d8006) (w 0x2a8e0018c7e8ff3 0x20da40cc0031031 0xc1ad48378006 0x2aa60018d7486b7))) (q (q (w 0x2262516c0031459 0xc46048998006 0x235600188d49183 0x2552558c0031c55) (w 0xc73b49558006 0xafe00182be9567 0x16620e2c0030389 0xc09f45998006)) (q (w 0x279600189e4827f 0x3aba3b1c0030ec5 0xc7464abd8006 0x2b660018e6495a7) (w 0x1a1228dc0030a35 0xc37346858006 0x1a6600186988dcf 0x39b21f0c00307c1)))) (q (q (q (w 0xc2604adb8006 0x32600180c88983 0x57a225c0030895 0xc158415f8006) (w 0x1fbe00187ee8563 0x25b21a8c00306a1 0xc031496d8006 0x9a6001826880c7)) (q (w 0x20c207bc00301ed 0xc69448318006 0xe00187c295c3 0x1f0e26885ef0d5d) (w 0x532572c36d169d 0x2bae00782790542 0x8b6189827f0459 0x1bfc157809509e5))) (q (q (w 0xcfc5f2817b160a 0xabe11282f9024a 0xaec0bf80a3011d 0x229c5f240a3885a) (w 0x41c04744f391c6 0xda411b85b895df 0x2bce08383528b73 0x13da57cc56b1c9d)) (q (w 0x12c3d586a90e2e 0xcec48a822301e6 0x1b242878125079a 0x2634458404b85f2) (w 0x7840f781e912ca 0x1bac5a083d089ef 0x21da3d5c6a30dda 0x2c0663d898d877e))))) (q (q (q (q (w 0x11141574b078c16 0x1ce43bc89a51496 0x71a222c77f0fae 0x111411180f30b5e) (w 0x1de44d2829713e2 0x10cc1798a7e9617 0xd9c58ec42d162f 0x2c2e5858b0e964b)) (q (w 0x15145b4862b0a8d 0x42458588f90dde 0xb341748a531162 0x13dc4b588291276) (w 0x103c5618b2511c6 0x2be22a2c855077e 0x10bc1e685c3102a 0x2b0c59288e30a8a))) (q (q (w 0x143c4bc8877077e 0x2c1c4b28c390db2 0x21542078951024a 0x38722a2c4f70486) (w 0x377436c87df09c2 0x2b0e2fe812518ce 0x10ca57cc3671859 0x35fc03182f3131a)) (q (w 0x2b0a4c6c6e90d92 0x16c07a847308be 0x1fe429589ab0992 0x238c27b89510b7a) (w 0x2acc03182f315f2 0x2b0e37486c91afe 0x15041e8860b1721 0x2aac1df84231b1e)))) (q (q (q (w 0x263456189650c7a 0x35fc559806305e6 0x922211c6e90d92 0x25e422d895b1262) (w 0x25a412185450846 0x108e42a8951024a 0x116e17789e910ed 0x2aca2a2ca7f0861)) (q (w 0x24c6592842b07de 0x2154211845b1129 0x176c2f9442392d2 0x310419f8b951462) (w 0x14743bc89a50f76 0x378446c445b81f2 0x176e1ac86cf1c1a 0x17dc4b2863d09f1))) (q (q (w 0x17d46bf80630bb6 0x116c4ad8a310d92 0x1b3a22dc6e905de 0x191451885f50bee) (w 0x35844b281f51162 0x29344cb81e1072e 0xbbc063812508b6 0xfa41c7445b85f2)) (q (w 0x1b3e3768ae28bb7 0x256c2b984d710f5 0x27c4462871301e6 0xe9c47c86e307be) (w 0x26943ff8d35072e 0x22c40fa8a4d0ef2 0x17fc25e83d10d9e 0x1a0c22d896b0bee)))))) (q (q (q (q (q (w 0x28c42fa867b0ca6 0x1b3e1778125018e 0x17d43678b0112c9 0x21ea367c1251462) (w 0x17c426b86530cd6 0x231411180f312b6 0xf7c2f8c29713e2 0xe5c1d388f90dc6)) (q (w 0xe742f8466b824a 0x17c609286e307be 0x44c0c5817f085d 0x135c29e887a931b) (w 0x1fdc384882290f7 0x52c4c6887b12b6 0x1ffc33585f111f2 0x29343bc89a50f76))) (q (q (w 0x259445885f703ea 0x18f4321864511b2 0x25ac5f88a310d9e 0x49419982f908b6) (w 0x116e17780c70232 0x116c4718ae110ed 0x116e211895112d2 0xc43ce853f0d5d)) (q (w 0x5d43d583bf0ade 0x31ec3be88270eae 0x17ec61c85b50c7a 0x22544a88a310bea) (w 0x116c2118969024a 0x1d9450f87ec8a7f 0x209c3ab81750882 0x182c4dc85fb1b92)))) (q (q (q (w 0x18f452687811462 0x238c5e7896509ee 0x147422d88950a7e 0x4944b48423018e) (w 0x92461c442392a2 0x101a22dc2430bf6 0x63c53882bd14fa 0x1c6c38c867b1896)) (q (w 0x894209877089ef 0x11ea209c2f917ca 0x132402d83d10942 0x238c0858ab10d1e) (w 0x335427b865b0826 0x7c42a860b0c7a 0x1b64288850f0daa 0x9ec4b586c908b6))) (q (q (w 0x11e2209c1251216 0x94a29fcb330fda 0x195416687e70092 0x194c66486130cfe) (w 0x1104239845f0bba 0x2b04525881d0c56 0x16c29f85af0b52 0x215409280910992)) (q (w 0x12a024c7d70e72 0x238c222880f0fda 0x104c4b280491562 0x1de43bf89a50fba) (w 0x143c00f88291276 0x25ac22d86d90a22 0x126092890b04f6 0x23e443b891d0c41))))) (q (q (q (q (w 0x1245268b6511c6 0x116c36c89790d92 0x25ac00f8855083e 0x2544092890b04f6) (w 0x13ca024c42312d2 0xf44287868f0216 0x5d422084a109ce 0x1b2430585cd0ba6)) (q (w 0x26944dc84e312b6 0x363c5b287790f02 0x25243258db511f2 0x7bc0f489651162) (w 0x25a420f804903c2 0x9ec4b5801f10aa 0x254409284231216 0x73c12d86288093))) (q (q (w 0x172c2e68031042e 0x155c2b583d10b62 0x18f43058db50486 0x49413d896b0632) (w 0x16bc1ac84f68097 0x1b246a28a4b0c56 0x1dfc4bc84e10fae 0x30e40f78ebf1cae)) (q (w 0x25ac20f804b12ca 0x90c092890b04f6 0x1c0a025c95110ee 0x190c72742538766) (w 0x23e420f82530c66 0x108c02488770096 0x193c727404992d2 0x25e427a404b8c76)))) (q (q (q (w 0xf446f0845f0fda 0x20dc16384970c66 0x201438c8a9d0ae6 0x17cc3218359101e) (w 0x1eec3eb8ac10bd2 0x7d427687790efe 0x2544092827b12d6 0x191445842538c56)) (q (w 0x12c4b4441384a6 0x23e41d98e7e8097 0x107c31e89650826 0x2254211890b12d2) (w 0x13da209c8770092 0x17d42fb84458be6 0x1384525881488b7 0x96c22d86d912f2))) (q (q (w 0x7d4276877f0fae 0x25ac2b5855707a2 0x23e4092890b04f6 0x21dc20f87030766) (w 0xb7414244e192a2 0x96c33d81fb0c52 0x1c0c1d9860d14ce 0x15ac2ab83d10b62)) (q (w 0x107c270896509e7 0x494485827b12d6 0x1386458895110ee 0x14fe1ac85e909ed) (w 0x104c27083c70e05 0x108c4b4841f10ee 0x1aa209c049112a 0x256c4bc88e3099a)))))))) (q (q (q (q (q (q (q (w 0x1ae4a886c90d96 0xda459881e11341 0xbe43c188e30642 0x138c5b887b905ee) (w 0xff447944cd899a 0xbe417d88e311f2 0x1d4c29e801089c3 0x7ec23d8015097a)) (q (w 0x139c20c8441041a 0x138418e87811372 0x196c266895b0a56 0x17dc02f84f712ca) (w 0x7c42a86d90bea 0x242c13d896b0a7e 0x98409b4419824a 0xf2438b853d016a))) (q (q (w 0x13cc1438753020a 0x83410381fb002a 0x2544485801f10aa 0x25ac27b86630cb6) (w 0x1d4c29e83d0816b 0x174c2d9843f0942 0x17c05a8e5f0242 0x2544485801f10aa)) (q (w 0x25ac30884f70cb6 0x2ee412d856e816b 0x16a42ee845f048a 0x1f7405a89650bee) (w 0xc7427b87790ca6 0x143c4bc84e10c22 0x7c42a83190832 0x25ac1cb806b0a7e)))) (q (q (q (w 0x2544092890b04f6 0x1ae20f8703083e 0xe7c43b804b1161 0x2254209806b1216) (w 0x12e4b484230092 0x37840fa8ac106b1 0x18f432188d912ca 0x1dfc3eb86451162)) (q (w 0x7c42a84e1063a 0x2544092827b12d6 0x2a744af40b58c56 0x17dc407880514e2) (w 0x259412988f91cae 0x25ac322863d1162 0x25e44a8812504f6 0x104c035804b016a))) (q (q (w 0x242c20f8049112a 0x25a471f89690846 0x12e2878e568093 0x1a62035c50f1c95) (w 0x17fc31440b58a62 0x30e2129c6eb068e 0x96e44a85fb12ea 0x98631b85eb104d)) (q (w 0xb4e53582d3011d 0xcac198830b1d45 0x232c1b589690772 0x37424c44138092) (w 0x104a20cc0491196 0x1244658dc71676 0x2f6436c441392d2 0x15a44b4441f8d72))))) (q (q (q (q (w 0x242c42a801f12a2 0x154c46c44138826 0x108e4b487031c32 0x2bc436a85f70b11) (w 0x126635c87050e4e 0x21da266c5230cb1 0x315407844138826 0x12446583c513ba)) (q (w 0x4641b7887712d2 0x3c602488cb0826 0x112470c853d0add 0x104e4b486e90846) (w 0x1c6416183171656 0x203c1ac8805080e 0x25a401986e90be6 0xccc20780491196))) (q (q (w 0xf3c149837b0d72 0x225416882fd03d6 0x16bc415431781e2 0xccc24c87ed12d6) (w 0xbf40f583cf0526 0x17f420f84f105a2 0x7c4a880f1112a 0x2542149c31710aa)) (q (w 0x21541bb801f0972 0x18ac3814317881e 0xffc6ed86c486ef 0x1ccc2b484490e06) (w 0x364197899f0be6 0xcc2de828d060e 0x1ae40788333062e 0x23e437783ad081e)))) (q (q (q (w 0x25a402488cb0526 0x7ac168837716d2 0xeb437780f1112a 0x232c4b4829311f2) (w 0xd6438c42938092 0xa4e1498876862f 0x22542fe857b12d5 0x7c4a8437b81e2)) (q (w 0x25a449a80ff10aa 0x27207fc0491196 0x3fc43b44078a4a 0xa4c471837b01ff) (w 0xd8c182876a8527 0xa4c124896486f7 0x17ec624441f92d2 0x23e445382fd083e))) (q (q (w 0x33425b87a703c2 0xb444b480491196 0x7c42a80f1112a 0x112607f88e312a2) (w 0x18f409d8aaf1d41 0x11436c850f0c16 0x23e441782510322 0xb4402488cb12d2)) (q (w 0x7c42a829312ca 0x22542fd88e30d72 0x289c20c449981e2 0x232c4b483ad0f4e) (w 0x18f43ab44198092 0x106424c82488973 0x25a414989650892 0x3fc4a8801f10aa)))))) (q (q (q (q (q (w 0x1ae44bc8c888833 0x225420f80ff11c6 0x11341e8444981e2 0x3740a680150506) (w 0x57c19783e101b2 0x1ba46b189cb09b2 0x232c4b483ad060e 0x1eb20a6c6c90092)) (q (w 0x104c3a940dd81ba 0x54644850f0d92 0x5342d885b301ba 0x232c18383ad0892) (w 0xa4c4b289690092 0x1ae44a8801f10aa 0x238c0788895083e 0x41400a414d81fe))) (q (q (w 0x25e455784550266 0x1b6430585d30a1e 0x18f438183250646 0x20bc1288191008a) (w 0x107c2fd814d11f2 0x3fc47186b90832 0x232c4a8801f10aa 0x3c444a82d10092)) (q (w 0x25a4374829312ca 0x12464188ca802b 0x544b486e90846 0x18dc2d88746802b) (w 0x2b54359827b12a2 0x25ac359827b12a2 0x25a41498965002a 0x3c412d857a802b)))) (q (q (q (w 0xfc4b540f192d2 0x215400f895101e2 0x25a400a88b10786 0x108a01fc0491196) (w 0x22c41e180f112fa 0x1244658969002a 0x325c4be8a2481e3 0xf0c01f811901e2)) (q (w 0x232c4b480151162 0x118c39040158092 0x3c601e8d80807f 0x3fe49881a714a5) (w 0x155c1e888d91a21 0x242c1dc88770ad6 0x25a402488cb002a 0x1260c7842c802b))) (q (q (w 0x35620b80d50b31 0x1c6a0a6c1750d5d 0xd12128c5f306b2 0x2dea12dc03d02ea) (w 0x16cc21f427b86e2 0x134406784ee8507 0x7ec1068041148e 0x114402f8ad304ea)) (q (w 0x2b3c53f86068527 0xc8e11b836505de 0x23f2192caa314b5 0xf46231852b1a3a) (w 0xf861b4805f12a9 0x104e2f4805f11a9 0x4c220cc1b90c59 0x294c41b441f8192))))) (q (q (q (q (w 0x11261d086e68847 0x2aa421581b914d5 0x13863078b128933 0xc9670783250f9d) (w 0x108e40288590845 0x22a271c1750e8d 0x40c51f408b8622 0xb4e37982d289e7)) (q (w 0x290229fcd7f00c5 0x16265598233163e 0xb8e17182d5011d 0xcaa2f8c5fb1461) (w 0xed61af8305076a 0x181e228853113f1 0x11dc0508ceb0046 0x8e30584510e8e))) (q (q (w 0x217464b856910b5 0xcc41e81250066 0x159c6b44621824a 0x1cac4c086208acf) (w 0x49412f4621802a 0x21243a589128c97 0x49401980150c42 0x18861ef89fc8067)) (q (w 0x177625684b10bb9 0x54335c56310dd 0x34bc39589470d8b 0x16942c18a528d9f) (w 0x6f4262860b143a 0x14642888015126e 0x181c55b46e78a1e 0x134456f87098c16)))) (q (q (q (w 0x1dac02080228ed7 0x240c12186e71266 0x49436c850f0d9e 0x18f44a346cf8bf6) (w 0x295c3b046cf8d9e 0x182c228855d09a2 0x145c00a8933126e 0x1b3c42683a91462)) (q (w 0xc642fd86d90a1e 0x157407546cf824a 0x14b452b804109a2 0x251a075c4510fe2) (w 0x7c48182ef0f46 0x3aa373c60d1266 0x183418c86e70ab2 0xefc43740eb8232))) (q (q (w 0x251c481863d13c6 0x147c3a583eb1296 0x3ae09280eb002a 0xa4a373c66b128d) (w 0x2a6436b89330a1e 0x19ec3318ab28527 0xdc42f6863d0862 0x240c4a3894b05de)) (q (w 0x54149872b0e4a 0x494075884d0dce 0xbbc13d40eb8c1a 0x1b3c075888c8527) (w 0x543f7893681d7 0x21ba2f6c5190a22 0x1b9e49986cf8ad2 0x17dc36c894b0bda))))))) (q (q (q (q (q (q (w 0x251c09280eb127e 0x251c39286c48bdb 0x144449b45ed8bda 0x252c2ad829f1266) (w 0x24dc3e389ce853f 0x1b1600f8511109a 0xa7c362855b1265 0x251c00a894b12fa)) (q (w 0x240c39587270db2 0x3ac49f85f70bda 0x24fc2fb86d5024a 0xcfa075c12501d6) (w 0x13ea14fc5e319f6 0x12c425680f9006e 0x31dc2ef4037895e 0xbbc3d144b19376))) (q (q (w 0x17bc231837889f7 0x23c41ce85ba8bdb 0x20c445480f3017e 0x2afc46d89f70276) (w 0x17c46a8371037a 0xe7607585e90a66 0x24dc55884e5159d 0x1ba41f58a750a3e)) (q (w 0x49448180330e56 0x8dc3358015127e 0xce075832301d6 0x1d2c111827b1099) (w 0xbbc4a587251ace 0x3ac2f484af0ff2 0xcc46d866b002a 0xe9c17782688067)))) (q (q (q (w 0x1fe43a5894a84d3 0x2134335801501d6 0xce01988f104d2 0x1cac54c85691265) (w 0x494019890310de 0x252a019c66b002a 0x240c39282698ff2 0x243ca427b8e56)) (q (w 0x13ea191c0130022 0x139613d80150bd2 0x1c9c4a5863d0d2d 0x9ec00a84e51206) (w 0x24ca272c0eb0066 0x98400844fb82b6 0x114434c85650aa6 0x213454c89330a62))) (q (q (w 0x240c335801504be 0xcc0758175024a 0x443ca425f89ca 0x15942a981fb04c2) (w 0x17a4332845115ee 0x19243be426182ea 0x19ae2ab886e8b77 0x21341ce8a990029)) (q (w 0x252c3ab81e117ea 0x19ac191865f0c6e 0x139409282611266 0x3ac01985bb04be) (w 0x97e07589748067 0x49412f8801127d 0x2ada12fc033111a 0x97c49942618c6e))))) (q (q (q (q (w 0xe762ad801484bf 0x3ac499825f04f6 0x13962ff8aec84bf 0x153c191856b10dd) (w 0x156e00a84c509ca 0xc8a32fc0eb04f6 0x1a5c01c86330c86 0x9ec00a87271296)) (q (w 0x3ac2d7865e8073 0x198c00683368cbf 0x1a841d281b30bb6 0x2a8c04286f51afe) (w 0x247a006ca5b036e 0x5219bc08900fe 0x6dc00a452d8a5a 0x14be2978014836f))) (q (q (w 0x522cfc59f0029 0x6c400a45638ac6 0x15762ae80148363 0x522afc55f0029) (w 0x156400a45618ac2 0x16062c080148ab3 0x522bfc57f0029 0x160c00a45858b0a)) (q (w 0x16862d080148b07 0x522d1c5a30029 0x131c00a44c5898a 0x14ce2998014898f) (w 0x52293c5270029 0x148400a45298a52 0x6f60de80148a43 0x522a6c54d0029)))) (q (q (q (w 0x154400a454f8a9e 0x15f62be80148aa3 0x520d5c1ab0029 0x69400a41a98352) (w 0x6fe0df8014834b 0x520ddc1bb0029 0x164c2c640158b4a 0x163e2c9858e8b1b)) (q (w 0x15ba2b6c5930ad9 0x164c0e0456f8b26 0x14d62c985348383 0x2fb22c9c39d1c3d) (w 0x20415845a58c1a 0x4f625e813c8563 0xfa001c3650005 0x1844149403f8a56))) (q (q (w 0x3fe1b380fe8527 0x1622192c3ed0649 0x7bc2e1458986e2 0x56624481588b87) (w 0xab2244c07f0a35 0xdc44b642ad8d7e 0x89e36182268a37 0x197c0928a990ab5)) (q (w 0x2b6a2adc5af04be 0x134419884ef03a2 0x384572836d1422 0x146442684dd1266) (w 0x1dc03a851f0a2a 0x120423f847d00f2 0xc8a0e8c50f0772 0x13742af854f102a)))))) (q (q (q (q (q (w 0x7441ce89330a22 0x11f403c807700ea 0x156c461848108fe 0x19ae3758d368cbf) (w 0x1a5e2ad88c30772 0x386434cc54f0645 0x1bb42af83228d8b 0x1a5c3b5c6c50ec3)) (q (w 0x1a5e2ad88c30772 0x252c21583cd0e1d 0x22343fc836b05de 0x166c3e587ff0bfa) (w 0x197c2ad88c30772 0x12ae25786970956 0x197c36986b304d1 0x12ac078882c84d3))) (q (q (w 0x1e403b807504d2 0x230c240847f08fa 0x13943b540f18ab6 0x3c413d85af098a) (w 0x3c62ad88c30772 0x201a134c569100d 0x118c47e427b878a 0x1d43548b2109ba)) (q (w 0x11fc23e807900ee 0x3c448180390902 0x1d413d832a8957 0x11fc23e807900ee) (w 0x126c004427b8902 0x161c2adc47908ee 0xfc281812d087e 0x2c8426e84630cb2)))) (q (q (q (w 0x1054357866904f6 0x11f403c807700ea 0x1ba401c848108fe 0x3c4481801f109a) (w 0x252c36789330956 0x161c227832284f7 0x118c28186c708ee 0x1e5402a8b2109ba)) (q (w 0x12ac13d830b0612 0x11f403c807700ea 0x252c01c848108fe 0x1b3c499801f109a) (w 0x201a13dc0f11206 0x1e403b807501b2 0x2134240847f08fa 0x240c3678933003e))) (q (q (w 0x2c8449b441581e2 0x213420a827b0a56 0xe43678933003e 0x2b6a13dc0f11206) (w 0x202c26e8201007e 0x2c8442681751cbe 0x1d426f801f0c2e 0x11fc23e807900ee)) (q (w 0x3c448180390902 0x154c2c7839c882b 0x9ec20a86e6889f 0x24cc53a839c84f7) (w 0x1ac42f789371642 0x105607889030072 0x9ee20a85af04f5 0x252c1e88c2311b5))))) (q (q (q (q (w 0x11f423f8b2109ba 0x120403a807900ee 0x223412f801f109a 0xe413d88c30066) (w 0xc8a1e8c0f11206 0x20b401e85bb0d8e 0x118c122894b07a2 0x2c8426e852b0bde)) (q (w 0x1dc23e847f0072 0x2134240807500f2 0x3c4481825f003e 0x27921e8c27b1186) (w 0x185c2de86010326 0x14ac01f824507a2 0x213426e85ef08c6 0x97c26f801f1642))) (q (q (w 0xe413d88c30066 0x1dc03a80f11206 0x120423f847d00f2 0x154c31983228067) (w 0x3c626286828073 0x17dc4468193153a 0x97e01985f50bf6 0x9ee01986c10db1)) (q (w 0x9ec288839d1265 0x15fc2c2893704be 0x168c024859084f7 0x89401b40498a9e) (w 0x213444688db0a2e 0x1241b6836b06be 0x1b0407588c30772 0xde13d8033126e)))) (q (q (q (w 0x1c9c1ce8b211265 0x252c49b80371206 0x6a412f403784f6 0x1b6429980150a9e) (w 0x7c288884d098a 0xcc360839d1266 0x62c5e387bc8093 0x29c499808f0a22)) (q (w 0x12bc2568015073a 0x10b421982bd0d82 0x240c1b683b9037a 0xcc07588c30092) (w 0x360441640a78a66 0x28c412fc5f50bee 0x29c426839d1266 0x1d401b80491206))) (q (q (w 0x11fc23e807900ee 0x1b0407588c30902 0x97a01bc033126e 0x11f403c807700ea) (w 0x3ac461848108fe 0x2aac41640498066 0x177439285a912fa 0x1d41dc80490da6)) (q (w 0x11fc23e807900ee 0x1d2407588c30902 0xdc28a84f50f7e 0x12bc01989370d82) (w 0x354c01b40a7895a 0x97e01989370d82 0x29e12f80a71205 0x25f457d8e190071))))))))) (q (q (q (q (q (q (q (q (w 0x230c1dc87251296 0x1b4a01cc03301d6 0x1b0401c80498092 0x24dc01b85150066) (w 0x24da01cc0a71266 0xe4481872b1d72 0x18f44b34037806e 0x17dc446882d08a2)) (q (w 0x24cc01b85f50bf6 0x1e403b8075014e 0x230c240847f08fa 0xca01bc03301d6) (w 0x1ad402440398bf6 0x3ac46181d10066 0x24fa024c9030066 0x1c944be8aab1b3a))) (q (q (w 0x240c1dc81d10092 0x223401980eb1186 0x1cac01c86da8093 0x24ca01cc88d0092) (w 0xe4024c51904d2 0x11f403c807700ea 0x12201cc48108fe 0x11f403c807700ea)) (q (w 0x982024c48108fe 0x17d441680a78b62 0x154c36d8b990646 0x1d454c89330aca) (w 0x11fc23e807900ee 0x12401986b50902 0x38c40340498e56 0x1dc03a82090f5e)))) (q (q (q (w 0x120423f847d00f2 0x12448183b90072 0x74601980eb1186 0x7443ca8c55100d) (w 0x11f403c807700ea 0x371c1dc848108fe 0xe4024890306d6 0xe601980eb1186)) (q (w 0x230c1dc8d370d89 0xce01c803301d6 0xe401986eb0ec1 0xe42af86988067) (w 0x1b242c0886a8093 0xe5c27d894b00eb 0x12437586330e06 0x240c01c8037073a))) (q (q (w 0x118c47740338066 0x8540708dbe806f 0x166423b84710416 0x14b406a84510cca) (w 0xcc4a34039807a 0x15345298b588067 0xdb40de8135031a 0x4d2024c4c501c2)) (q (w 0x112c2384077837a 0x14b42be8463102a 0x82c25b4079898a 0x118c293847081ab) (w 0x746262801481d7 0x97e26381bf0029 0x23a130c663011d 0x7c45242698356))))) (q (q (q (q (w 0x59c42d427b9082 0x38c00f880d03fa 0xc8e06c827b01a2 0x1fec0fe81671221) (w 0x28c2071c0d101c6 0xc8c07141678d72 0x1d7a071c0d904f6 0x7f6216843307e2)) (q (w 0x393207fc0ff1649 0x15ac43943238026 0x4c004819c87a3 0x326a0cecc5d0022) (w 0x182c6c044158772 0x11f63598a308897 0x85a23fc1bf14fd 0x8fa240c005001e))) (q (q (w 0x32a42f244ab839a 0x1ee019807a895b 0x1cba257c0330e69 0xcc0cf44b78066) (w 0x120e0198482833f 0x25a26ec0330dc9 0xcc11340978066 0x660198018844f)) (q (w 0x21ca019c033055d 0x1a8c5a042af82b6 0x25f437586ed033a 0x29a445644ad895a) (w 0x56c46388f51122 0x139a27ac727150e 0x173422081e1136a 0x24c0cf44e78b96)))) (q (q (q (w 0x1fdc70389d507b6 0x1de44d283dd16de 0x24e09282fb063a 0x67e2ae856312ad) (w 0xc761d58bf71995 0x18540cf87030ad9 0xcbc10088090286 0xc1c37b831d104a)) (q (w 0x67e46387d90756 0x111218ec6b714e9 0xda1edc5f50bf6 0xc5a01bc5ef09a2) (w 0x17fc04343178be6 0xc142da86ae810f 0x13ee2a8873a888b 0x28c21dbc3b718a9))) (q (q (w 0x17f472b4599824a 0x17ec49686d88b37 0x23bc2d780788b9b 0x1e626885ef08c6) (w 0x2d0452b854d0645 0x114401c8665116a 0x157439d45dd82ea 0x18566f78d6c8c03)) (q (w 0x9a073c0e70e75 0x118c07584791772 0x197e26285af0a4e 0x4a334c5490b1d) (w 0x3ac40d844d177a 0x131440a85ef08c6 0x76a075c5af0a66 0x4e4504805b14fe)))))) (q (q (q (q (q (w 0x1a5e0858367037a 0x223c24081cf15b5 0x295c31886f70c52 0x1a660ba85ff1bde) (w 0x21ca360c1b110e5 0x21ca0ccc4ad0332 0x90c18c84f51282 0x67c2b744f58332)) (q (w 0x52e46383ad0296 0x1c2c4a786531065 0x1b8c3cb87ff1522 0x52c47a83d3192a) (w 0x13d44638aaf15b6 0x397c4138199115a 0x1c9c35989570c7a 0x5d45a085f5120e))) (q (q (w 0x52e2fd8243124e 0x13940ccc54f0fb1 0x2d040a584c512ae 0x17d42fd892702ea) (w 0x157c0ce414b8486 0x145c4a7419f8a9e 0x18c431f87d889eb 0x1b1654e86808c7f)) (q (w 0x2962367c05d04d5 0x1644048a7d0622 0x1e341b4827100a6 0x160438e42718d96) (w 0x184407846d38d92 0x1b9e0db842e8dcb 0x131c00a470b874a 0x191475b88ac8e1f)))) (q (q (q (w 0x162c4ac472f8c56 0x1b5422f87250a0a 0x6543ee810918ce 0x93436c876d0a1e) (w 0x294c26288ad03d6 0x19ec33c82cd05d2 0x141611285fb0d6a 0x117c39ac4c508f1)) (q (w 0x256463380450e4a 0x1dcc1278e2f0a1e 0x7ac6ce8de10fba 0x22b43ec87d10fb6) (w 0x190c32286330e5e 0x141611285fb0a0a 0x254166874101e1 0x93c1268a4b0c5e))) (q (q (w 0x1dcc11281eb135a 0x1b643ef87d30fca 0x3c62fd86b50bbe 0x25644be866300c5) (w 0x1a0c26484c50e4a 0x1b5407888ad05d2 0x177c3ef87d30e5e 0x17ec35a85050ca6)) (q (w 0x2acc5ee8be481e3 0x256457d8663118e 0x109a282c1950e4a 0x153c2af87d90dd6) (w 0x1f943c783bd0a0a 0x194c2ef86d90daa 0x14164a985fb0d6a 0x14dc397c6eb0fb1))))) (q (q (q (q (w 0xee425b87030abe 0x1d0421a88c70f3e 0x18bc04a801b1376 0x93c1268a4b052a) (w 0x22b40f589ad0b56 0x1dcc3e986d90a0a 0x177c3f287df0f06 0x2464329866d0ce6)) (q (w 0x254c11285fb0d6a 0x12de53688de886b 0x662282c74b12b1 0x6663818e190c66) (w 0x1b5a29bc64319ed 0x6fc04745ab832a 0xb6433f466d8356 0x17bc2318bbc8e83))) (q (q (w 0x1dae32289568ec3 0x1bb41e8c3d10fb1 0x1dac38187718dd6 0x278a3b5c9570786) (w 0x28b44cf43c38786 0x10b40db81ab0a16 0x142e1af8c9b0856 0x10ac21681ab1459)) (q (w 0x315474b477d86d6 0x15bc0de47959d26 0x2a2c23f850a8f3f 0x142e3b589570772) (w 0x241c3bac77512a5 0x89e04882268f47 0x1bb43d3c55f0fb1 0x6623d5c1990dd6)))) (q (q (q (w 0x255c1dc855f0e5e 0x14cc0de80150a7a 0x1ed409d472f898a 0xae465e86668f5b) (w 0x2e6c46f47b5857a 0x11cc3d6844106c6 0x184444887b50d12 0x1f6432d8af50cfe)) (q (w 0x255c2af853712fa 0x254c2fb876b115a 0x160402085850a7a 0x25642628533002a) (w 0x46439789070c2e 0x1dae3088ac48e5f 0x1262360c6c10e5d 0x241c1b68a530772))) (q (q (w 0x254c36089571732 0xdb41dc8aa88933 0x1b044ab8b53120e 0x1eb61828e888e5f) (w 0x2e644838ab30e5d 0x126404486c112a6 0x333407f84b68933 0x1b0439289530bee)) (q (w 0x256408c8617120e 0x33343be44998932 0x1a0448386190baa 0x184426287750dca) (w 0x6040e044b792b2 0xee450087950856 0x12da0e0c36b12ae 0x214444889590e96))))))) (q (q (q (q (q (q (w 0xbbc3d144b78932 0x12de4488959096e 0x544a78a3b0da5 0x161436c850f0a2e) (w 0x25f436a872b098a 0x2a74177890703aa 0x21444a985f70d6a 0x12dc38288910932)) (q (w 0x1b9438081988bab 0x22440ea897d0baa 0x12dc382849910a2 0x254c2fb86b50752) (w 0x2d62360c49910a2 0x1604364825f05a6 0x1b642878517129e 0x17dc35a876b0752))) (q (q (w 0x184424c885112a6 0x241c2ea84b71122 0x70426242d38d82 0x224424c82d30992) (w 0x70636089070baa 0xb4e0e08d9d12a5 0x1bb421a85370cfd 0xee446f819901e2)) (q (w 0x7044a989570a16 0x13144288517129e 0x3c624c82d3032a 0x97c04282690029) (w 0x520ccc4c50b02 0x10d60d582698b06 0x131421a8a5301e1 0x143c28b8195129e)))) (q (q (q (w 0x3c624c885105a6 0x21ac4ab854f0f4d 0x253a169c5810d92 0x1dd44ac82d30c4e) (w 0x241c24c885112a6 0x3672078c1c101e2 0x70407882d3832a 0x21ca078c9530932)) (q (w 0x14f429b41c18aae 0x126637483170e06 0x32cc4ab80f10a0a 0x32cc4ab44b792ae) (w 0x12de4ab84b70f56 0x255c0788cb30931 0x1c0c0e085368933 0x256430b89070772))) (q (q (w 0x1dc425b89570932 0x32cc2f241c192ae 0x66224cc1c112ae 0xf1438141998a4e) (w 0x284c2ec8808896f 0x5ac4d38b188a0b 0x289c282450b879e 0x694134894e8a0b)) (q (w 0x21440ca8517098a 0x24543b38b64834b 0x1e5c3cc89a5130e 0x354446f83cf120a) (w 0x9a61cc80c900be 0x231c13481a51c95 0x2a7416e82cd0932 0x1ae24c88c700d6))))) (q (q (q (q (w 0xa3c0f380af06f9 0x106c6dc801d05f6 0x261c3c9879716ca 0x237c4808787134a) (w 0x78413582710446 0x231c1cc88211232 0x214402f860d0932 0x3cc48a88de815f)) (q (w 0x69609d813306d2 0x1e34135868b11bd 0x143c0d28c6303f6 0x1e6c20e86d70322) (w 0x2b443bc8737134a 0x231c1cc8125015e 0x17c30688730932 0x318c3b440af90a2))) (q (q (w 0xda4539820d1012 0x2bc1e788df04e2 0x214402f860d10e6 0x8cc081841e815f) (w 0x2654137880918c6 0x25a0d2c36914e6 0x3cc6b382ad0b2a 0x64413581330446)) (q (w 0x106c20e81e1017e 0x1e5c2878ad116ca 0x1cf40b986d70ef2 0xf4c37181a511be) (w 0x214402f80af12b2 0x231c1cc81251042 0x21cc035860d0932 0x1b942a8863e812f)))) (q (q (q (w 0x12644638e4b032a 0x21cc03580970232 0x1ac4c4895280d7 0x231c47a81251122) (w 0x11ca035cd2f0932 0x1cac2c94097898a 0x2612035c06b12ae 0x164c4ab40af8912)) (q (w 0x14dc6f08ec882e7 0x17d44ab86e909ee 0x1264463840f0e7a 0xd642f981730e56) (w 0x8c422a8808834b 0x5d42f6803f11ce 0x253c30b88910bde 0x1d2c2fa814b032a))) (q (q (w 0x256436a86d714ea 0x4940b9872b034a 0x69624c88c7081e 0x79e4608103138d) (w 0x12ba0d2c06b0349 0x1bfc3f580fb012a 0x19544a7833f160a 0xadc3c289a50e72)) (q (w 0x194c3bc877f079a 0x208425889bb1622 0x89417c895912e6 0x126446381ef11be) (w 0xe5c38140fb8bf2 0x12c430980fa84d3 0x237c4ab897d04d2 0x3ee3158499118e)))))) (q (q (q (q (q (w 0x249c0a5825b12b1 0xf544bb42698486 0x3561b780d484e3 0x32c747810d011d) (w 0xb74120410d8206 0x14c4ca837b04da 0xa3e105836f000e 0x762156cb390659)) (q (w 0x36ac4aa41d98a62 0x29e215bc305046e 0xac451c437d846a 0x11ea1e9c0ed0216) (w 0x183c52843d5898a 0x107602f88188837 0x166a20fc5571cf1 0x260c2b144898a32))) (q (q (w 0x1c0a257c56912b2 0x107c319897d077e 0x14dc25789128a6f 0x12bc25b88d2895f) (w 0x107e4be841f0c66 0x11a257c12516c5 0x19c155404783e2 0x2acc09d44b785ce)) (q (w 0x176c0a4808e8a6f 0x6f42184149862a 0x1c9428a8aa48b27 0x17c298813a8b2b) (w 0xeb41dc88ec8bab 0x138610684e0875b 0xe9c2a38be10325 0x176638285cc8a8f)))) (q (q (q (w 0x216a2fcc2db1565 0x131433c46138e96 0x28630580a08c4f 0x8c62db82310bd9) (w 0xffc20081ad1785 0xebc0658d0514e2 0x6ec38744018dea 0xe5c1cf87148c7f)) (q (w 0x137c30b815b0b7a 0x12b430b4655803e 0x1a2e00f84df12fa 0x79a360c4d50879) (w 0x17c15982750082 0x6ec0d4808e84eb 0x151602c85448353 0x29fc1b485890861))) (q (q (w 0x9741ad46ff80b2 0x10c212ec6a10dfe 0xbbc13385890692 0x163212ec36904ba) (w 0xfcc57f435b8a7a 0x162212ec25d1662 0xefc54745898bf2 0x29fc21289c08bf3)) (q (w 0xc12e8369170a 0x4e212ec4130b12 0x23322c4c05f0a66 0x29fc1a946ff8c1a) (w 0x9741b4825700b2 0x2904559813084af 0x3a1c297470186d2 0x33c380470f8a1e))))) (q (q (q (q (w 0x14bc09d47158206 0x28b4540472f837a 0x14c44f68d51148e 0x1c5432b8ab306d2) (w 0x104e20982b30082 0x23c137834d15fd 0xfc45794715945a 0x7345408a2d0e6f)) (q (w 0x1c5239ec25d06d2 0xda40178701020e 0x195e308865704ba 0x40c38080cb10e5) (w 0x1cf420986571012 0x95421844138c22 0xda41198ab304ba 0x28ac28d83ca8caf))) (q (q (w 0xf9c017825504b2 0xda432b85f91782 0xc9c20984df045e 0x21f21e5c70104ba) (w 0x8bc2fc83cb150a 0xda41198ab30e02 0xf2e1198ab30006 0x2acc1e5834d0861)) (q (w 0x97412a83690466 0x1cdc5168aa68797 0x15121e5c3cb06d2 0x98c1b482570252) (w 0xa22094c25d0796 0x41c1a983fb1bde 0x48c15c8a9d05ca 0xc3c11781fb183e)))) (q (q (q (w 0x144472b412386d2 0x9761878b3084af 0x23a131c2d51d49 0x9743f942d587f6) (w 0x253a12ec05300b2 0xe5c07083cb82b6 0x4a44848e1309d6 0x76430b4413860a)) (q (w 0x24244b181190826 0x35c44b141d98252 0x258a209c1291212 0x13ae09489090af6) (w 0x104c27585f70839 0x4642de861701b6 0x21d4094890912c6 0x25844a488f68827))) (q (q (w 0x24241cf8399115e 0xe6413a83ca8733 0x764464841312ba 0x766094890912c6) (w 0x1a0a209c2f11329 0x1fc17887630b92 0x1e742358b311b32 0x7141b4860f08aa)) (q (w 0x1b2c02f81e70082 0x13843f9441d83b2 0x104459886ab0622 0x79c5398041083a) (w 0x7641b4805f0c1e 0x11dc2fb804a883b 0xc140bb88c90082 0x10744ae81d90d56)))))))) (q (q (q (q (q (q (w 0x10411b404b80be 0x12c59884c10822 0x12e30881d906d2 0x5de0028d5f08b9) (w 0x128c12c82550d05 0x2cc402c81770936 0xda420e81d90622 0x40c530813f0096)) (q (w 0x5de0ec83690622 0x5dc56d8369027d 0x764598807f0096 0xd2c723887484ab) (w 0x8cc0bb843904aa 0x1c6a0bbc04b06d2 0x2b343398a7d0d4e 0x9b413386cb05e2))) (q (q (w 0x5dc045825d15b6 0x12c0ec86cb06d2 0x7641b480ae82ef 0x2be0bb830f045e) (w 0x78474a8a431191 0x2bc2d485f7159a 0x8bc12e80c111ee 0x11040bb800f061e)) (q (w 0xda420e895d0096 0x76436581291212 0x218c66f8e8e8097 0x306295809c815f) (w 0x293c09483051c6a 0x5de1b486d10216 0x42c1b48e4710d1 0x1c9475841d98252)))) (q (q (q (w 0x100c15e891304de 0x20404482331c76 0x4dc287852903b2 0x494085836900a6) (w 0x4de0948177117e 0x4dc3fd83110181 0x1b440858a4f0252 0x32c43440c186d2)) (q (w 0x32e02580c10252 0x32c3fd80d710d1 0x42c52781290182 0x30602583690da2) (w 0x32475984e110f1 0x1aac02f80ed0a56 0xda41a9823303b6 0x302065c04b0216))) (q (q (w 0x24942fb86b51406 0x32e065804b0216 0x35bc2c181bb1c75 0x32c2948eb30a0e) (w 0x42c1b481db0d5a 0x28e2065c04b0da2 0x35bc12581bb0692 0x32c368810b06d2)) (q (w 0x4e2076c04b0a52 0x5de02c81378376 0x3acc0bb8a390b11 0x42c1b4852901da) (w 0x2eea076c04b0da2 0x3aca0bbc04b0216 0x42c1b483490496 0x1aa0ecc0cb0096))))) (q (q (q (q (w 0x1ad41e98a3f1346 0x4fa035c6d10216 0x76404e802f0302 0x32c0bb83690096) (w 0x17d438b8680827f 0x1d4c35a806b07a6 0x3b40608a4f0876 0x27409780cb1476)) (q (w 0x1b440858a39014a 0x2c3411b82b302ee 0x4fc025836903b2 0x2cd4390843c80d7) (w 0x42c527813f00d6 0x1ae1b4804b0da2 0x234a04ec30513a5 0x1aa052c8c702b6))) (q (q (w 0x1c3a025c04b0a56 0x4c451d826f0bea 0xe4405288d301be 0x92c029804b09e2) (w 0x2bc53e406b86d2 0x1e1b4800700d6 0x2046128e47022d 0x45c51a8e4680d7)) (q (w 0x22f2040c369150e 0x391c0478ea707f6 0x1ac040820504c6 0x1e1b48053000e) (w 0xa841fd80af011d 0x1a7c086406b86d2 0x20a040c3690116 0x293c0fb869d1826)))) (q (q (q (w 0x2e9c04087f5061e 0x1ae1b4886300d6 0xc3c52781f70119 0x67431d8dca8107) (w 0x1a7c05e856b028a 0x1fd466f83110116 0x2e9c46984430106 0x1ac1fc84030586)) (q (w 0x185a035c12906d2 0x16474780db1d02 0x204469808f0fea 0x45c51f8a3507f6) (w 0xda408c806b150e 0x17c50b406b800e 0x4a41b484090302 0x1641588a168103))) (q (q (w 0x29404083fb011e 0xda452786b10d96 0x102415881008103 0x33c3ea8187011e) (w 0x22c35886cb014a 0xda404087f50622 0x20603580070252 0x20e1b4805f1abd)) (q (w 0x20c3fa805f1579 0x2040448403014a 0x1e1b4800700d6 0x32466f805f0261) (w 0x1ae119836910c6 0xd4a003c007045e 0xda40038a3d00d6 0x41c50283e0800f)))))) (q (q (q (q (q (w 0x12c00388cd0d6e 0xda454e826e80d7 0x26543fa40818466 0x20e1b48a9d0246) (w 0x40c083806b0c1a 0x14cc39a4007800e 0x1c37f806b80be 0x13c446080410b7a)) (q (w 0x1bfc041408d8096 0x16f40468103020e 0x23c30880808107 0x353409d81bb0103) (w 0x17c003852f06d2 0xd4c51d8aa6811b 0x1c29783690272 0x37c06787f5045e))) (q (q (w 0x202052c05f011a 0x20602f80a5020e 0x131c29782f10051 0x41c09381cb0102) (w 0x36c3fa805f014a 0xda404680df019e 0x16141304029800e 0x29f4353871b0e3a)) (q (w 0x234c36580071662 0x20c08c80290c2e 0x2a407a84108103 0xf8454e84c70082) (w 0x20c014804b09e2 0x2040dd805900fe 0x5c45774007800e 0x2cc453e86ab06a6)))) (q (q (q (w 0x16d402584f106d2 0x5f40e44029846e 0x29944b1408180fe 0x56c24c40838e56) (w 0x284c041808d872e 0x143c29585330a62 0xc140668081026a 0x2061b187ad020e)) (q (w 0x364052c397055d 0x185c0af832d0652 0xca2057c1190a62 0x10f407081cd011a) (w 0x2040578d6f026a 0x1a7c03f8a391b56 0x236083830506c6 0x143c29580830a65))) (q (q (w 0x20c59c81348107 0xc1434f8a39011a 0xd8c3d6810700fe 0x2be28885cc811b) (w 0x41c299850712c6 0x2f61a7818f113a 0x262c3f185331add 0x2340408107017a)) (q (w 0x2f61b187ad0302 0x258c2da80af1139 0xc1405e8b0d19f2 0x2be1b187ad020e) (w 0x1ad435b886d12c5 0x1eb404680af1d8a 0x12ac156408d86c6 0x2341a983570b6a))))) (q (q (q (w 0x1eb40838089060a 0x12ac2da408d86c6 0x4d2057c35306ae 0xcb405781810106) (w 0xc14046895901c2 0xd8c3d681070112 0x185c10088088107 0xe5c02a853102b6)) (q (w 0xcb42428131026a 0x41c1b183050232 0x2060c080830102 0x8442828c3f02b5) (w 0x38430b80d9064e 0x294194408d8232 0x20406c80e1011a 0xfec0418363060a))) (q (w 0x36407080a48103 0x204057832d0652 0x2241b183050106 0x110404b4081820e) (w 0x1a2409b40839496 0x2361a682c7011e 0xdec10882010f81 0x2962648638812f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3456776133339972999802994985281808532812906500),(1,869298094457823392),(3,6752319071829623316532),(4,128657491853445),(5,32644797613770723289374765),(6,140200686084253),(8,128657491853459),(9,128657491853475),(10,999917878492004448),(12,103064173140964010541621273),(15,5704785945),(17,8707894645867127816360),(19,1026937276964839561),(20,9408663729242681507942),(25,3457018417376734261552372058804909469046194180),(26,4353823461293957480455),(27,122060220833894),(28,1031441424803741792),(30,15638241382),(31,1108003716101988454),(32,14362927207),(33,56630754861097),(35,89464348029135995418124293),(36,574471583812812775807859761248),(37,100616656592982),(38,62870636594534725597626501),(39,1139538264443166822),(40,9408870920116321329254),(48,756688309946753156),(49,9408965495709167370384),(53,1044943976543756384),(58,140203504885856),(59,65289115531148881464295520),(60,118211795009632),(61,1783450743219552262),(62,1062975420101042345),(64,6752323574879898247233),(65,881478597270973145073543020580),(66,140202632290479),(67,1058473471150522470),(69,9076626847212990832787),(70,534847829968396946976263053408),(71,11678236816),(73,14457078617451731602601359737585041414),(75,69217755496510750480023596),(78,824258248953741414),(80,8449581680389763956888),(81,58337681405931764204232855),(82,1044943976275255429),(83,1139539913912131797),(86,93696104699460626340290579),(88,1135007721545449496),(90,8449626716384091381906),(92,117658147291287),(93,117661972979867),(97,131403183644839),(98,12544182333624115470341),(100,95668317429913),(106,1031423831812808851),(110,8449455562006669238405),(113,7084364962158684577836),(115,14295670933),(117,69218936092636716785778784),(120,1026937275420565588),(122,125358554259597),(123,869298094726381728),(125,524941587430864157750495707177),(126,6288235307460345269194200354848786),(127,106115490046105),(135,1135012671697289277),(137,819742003801809042),(138,963857191877664914),(144,1062975417483559045),(146,974901),(148,106115154387097),(158,15973785805),(164,75564985015906321267056784),(165,7822284248207340503081),(166,9224480048271284650086),(168,465521072037501319193851764780),(171,9224480048272425828556),(172,8634121187518869840077),(173,954832945695694908),(174,93091014735465544235196441),(175,1031440325292630162),(178,10957852425724612870180),(179,57180309348377),(181,11437445232199628939305),(183,9076766462650938220691),(185,14227865684),(186,15369789542),(188,139104127459372),(194,1135006073687089211),(201,139104127500388),(202,116558433886297),(203,100067638771800),(204,140202162528352),(205,12147957909),(206,9335106463470297022591),(207,1139539361471127648),(210,116560715481153),(212,95668317397088),(213,106113677910112),(216,88521223381088),(218,9408915957763271983156),(219,106113677893728),(222,106113677860960),(223,106113677795424),(224,125358554128468),(225,70375254433845),(226,74357387487971836664553625),(227,8560262145929385263206),(232,122060287508576),(233,70375254188057),(234,138552692711449),(235,9224480046622017118371),(237,7932955736791659724953),(238,1135037413527871660),(243,8449433037409784758374),(249,9334917291942633218112),(254,7121289990349184671904),(257,53330676473881),(263,815242252061605928),(268,1026919682631073957),(270,1026919682362613907),(272,9224241334949502181530),(275,6287906010875685696251216376569860),(277,968376734759198867),(278,8338770590665645785251),(280,1044953322392674406),(282,96218610196582),(283,100616656707686),(284,100616522457190),(285,100617059360870),(286,819750800968704162),(287,783718705347706983),(288,819750800901554279),(290,609132695986992818824632541237),(292,140204712960102),(296,140204511314022),(297,1139540463868788838),(299,57180443811893),(301,140203101831270),(303,999917877485248608),(306,130855843791017),(308,64080152736954920077000745),(312,139646634803265),(313,69826908061761),(314,1031441424938508441),(317,864785696656367660),(321,125909316288644),(325,465521676315952699018382164108),(327,70126146961678702662951015),(328,9076667383459068944550),(329,106114214838425),(331,1396185707433091110),(332,7932969239342459592852),(333,17046683744),(335,2393596711475411548228010010525718),(336,102815948365981),(346,1135006623242428562),(347,74355727132377068313051238),(351,9408978994413086113975),(359,9408970000958800429108),(361,7822104091027837820969),(362,860290345447309456),(364,11879686302),(369,97318390276254),(373,1031443075212386440),(383,14499438109751106387972),(385,1135007166018084923),(395,140204511576166),(398,8590729303),(401,70730204146705235658997925),(402,9408947469215694545068),(411,869297543829512349),(412,1396149973036613654),(416,109413689352324),(417,1031423831544315944),(418,1148545463496261734),(419,15772442726),(424,1044961021926867097),(425,855785096552431766),(428,17114718310),(429,122609909088353),(430,9076870068534930620518),(443,139104999669869),(444,9076843043636752203878),(445,1031424932129742981),(446,8560118008751278063718),(447,9076653869361651818659),(449,9224480051020600803506),(453,855787295844155546),(458,16846201019),(460,8449572661638120054837),(462,16980287584),(468,64878166155289),(470,1139514621720789050),(472,16980074669),(474,869295345544568980),(475,869295895300251795),(481,1148557009039564973),(485,7896161296493450895420),(488,1139539363216654420),(490,1044953873960206432),(491,56631627546677),(493,77078245444455931235344425),(494,11437512782895235981337),(500,106115691405456),(501,64877696319553),(512,9408681745840482754707),(515,64987621946024667106189460),(517,57181114638361),(520,108864805871761),(521,70126146975189501545160837),(522,1139516820879220900),(523,8449568161893159420006),(524,7121267469051036377190),(525,1031448573777354916),(527,139654956556414),(528,93394242224476089248718880),(529,140204511338598),(531,1139548160450371757),(538,7969961828124573556832),(540,108312768168068),(541,109412279795844),(542,116009349562500),(543,124805442584708),(546,9224389965831564861542),(547,102266795630643),(548,7121285486749423108249),(549,139103590424757),(551,1144053408540041374),(556,69218567076679453313663109),(557,77078245444455931235344485),(560,21878194247),(561,14430036070),(562,9076870068534930358374),(574,69825968381977),(575,869299743725199456),(576,810742502202318995),(577,427414925790639929054189556803552567246871),(578,846777347407552660),(579,112710814679172),(580,454916894383054889),(582,70375656841257),(583,824258248618221716),(584,120407396073604),(585,129203489095812),(587,1071984267951915110),(588,14228562004),(591,69826908004437),(594,1062975417483559014),(596,53332018733111),(598,16980599013),(599,1396146124611698710),(600,33249260523578037876727849),(601,869294244891959449),(602,11437445230550092947478),(603,71333744647247421903085701),(604,139103590187110),(605,70124449807171929561407590),(607,1135012670756855861),(610,1712224),(611,14026940512),(613,70375657218136),(614,968391031967105126),(615,1531273906991308820),(622,28682973269609710580377168462815193327465792667654),(624,125909249368197),(625,129757741752422),(626,1139539913911959654),(627,4787223139859364134121441946148884),(628,139102516346904),(630,1387164214527172653),(633,9408681751889541537939),(634,963886874463207449),(635,77078245480485830719766720),(636,129754184622225),(637,1794144),(638,8228216245156708540552),(639,1139539362880618520),(640,71335257356830907565473965),(645,38689426549713732821688361),(656,119311441764448),(659,14564384864),(660,119311441272928),(662,14564368480),(663,119311307055200),(665,14563876960),(666,977398781111894113),(667,65289115531160426537713800),(668,76473782570679064679907506),(671,9408965512753074151568),(672,140204243116222),(675,9334921800491271077988),(677,8043699253277296402579),(678,14698586208),(679,16980336736),(680,14698127456),(684,14295867488),(685,70730720718609487263498373),(686,14295474272),(687,16980222048),(688,13758603360),(689,16979828832),(691,138003005005981),(694,1135026967093543009),(695,981901280690798689),(696,138554237419676),(698,12618144956902162472982),(699,842272647731642405),(700,100067035111527),(701,8523677761),(702,122610245099616),(703,140202699612256),(704,140202699579488),(705,122609976205408),(706,140202699120736),(708,6789163015433339715680),(710,1004422578033639521),(711,1144036915529629793),(712,1144036915530088606),(713,7121298997547969486944),(714,69825498636343),(715,531478088719728673),(716,57180309331993),(717,55531243216937),(718,93393873420218248523849798),(719,14967054432),(720,14966988896),(721,14966595680),(722,125907236135081),(725,954846692477157473),(726,17114816570),(727,1908838),(730,16577388646),(731,15235047526),(732,824251651548455014),(733,139103590522982),(736,70375657218103),(737,255046176753636891193059483689),(738,139104127287360),(739,57430913249726052638556307),(742,139644889661481),(744,117108861190276),(746,7859141730651176378516),(747,531481387657240601),(748,69825901297705),(749,75564985015906321535549584),(750,8560320691625163276384),(751,13208364209366676987945),(752,8670816494189718904986),(754,16980418748),(755,131404995551334),(756,15637749862),(757,128108473950310),(758,1044959372793659494),(759,16577650790),(760,531481386583138329),(761,17114783846),(767,16040943718),(768,1744992),(769,140203773485158),(770,140203772993638),(771,1031449123533037700),(772,16040452198),(777,138548666687585),(778,8560320698775345209508),(779,1026937271796375576),(784,68626385329631267509746511711729836087),(787,130857723297888),(790,7121267469050499432550),(799,999917874800894048),(800,8449455557607280443525),(805,53330676457497),(810,9335178471028568891445),(812,972895731106103398),(815,1026938926768373856),(816,125908511146086),(818,125908376911974),(819,1148553160681832623),(820,1144036911503073377),(821,16980467900),(822,106114550341728),(824,732932745024293793421989322790),(834,9408965512751194816656),(835,14362771575),(836,95668116070537),(837,139105065934913),(839,9408947483511224983702),(840,11437535325083098603561),(841,1135032458342498345),(843,7969961819877565210720),(844,71032952223036796331950182),(862,8412489987122113380393),(864,117112149655684),(866,1071984268623028382),(867,1148547113166618726),(870,1071984266945257574),(871,8560081976655523119249),(873,1148555358362910816),(878,7121289990348714746001),(879,628938829810392122921621594238),(880,9334881263146218397865),(882,129754184622176),(883,7121298999746992775264),(894,959372835784401053),(900,1062975420436258948),(901,7121298999197236961376),(902,9224241334949502181546),(904,1540282755446382614),(911,140203706269886),(912,9076770979995400216723),(918,15237582615918338859061),(919,64382421166437909448949856),(920,14499438098204019703812),(921,77078356178969066445701298),(923,7121271975399778410649),(924,3481897),(925,156),(927,70375522607145),(928,1071986467646316702),(929,846777347407585433),(930,74356059205296692592320662),(931,129757741859029),(932,3481959),(933,8523620377),(934,886458763938104537794700689430),(935,1031425481080356997),(936,13208400242012121243718),(938,3350807),(939,129757741351014),(940,846777347407716521),(941,129758144102502),(942,3514649),(943,106114751766686),(944,120411020517478),(945,828758000290529438),(946,609136625364764877852272533606),(951,130307497607301),(953,3547433),(955,1148557008100139191),(957,1130509621490065561),(961,3547445),(964,3449143),(967,3547447),(968,3383611),(974,108314177724548),(975,65894279507324980532838553),(976,26642923591),(981,1139527266574532692),(983,7121289988698977632404),(984,74355690229874573739974759),(985,55617340025843423485517960),(987,9335119974269178806296),(989,3383639),(992,774708206148550700),(993,9224389968582357172326),(994,531480287071510553),(996,475425801314538005363451691156),(998,12617957430),(1001,3416421),(1003,3481957),(1004,1053962173800874068),(1006,3383655),(1008,3449191),(1012,1026909785281298532),(1017,963859390498111574),(1018,810737003167514676),(1020,140204712665190),(1021,864780198695960640),(1022,819744202422255670),(1024,70376663851049),(1026,140204511060070),(1028,954852191243370580),(1029,139103590449254),(1030,729666712316706840),(1032,1396215947962236935),(1033,1108014716520022118),(1034,15772344422),(1037,8449577159745693040742),(1039,138549337931908),(1043,1062977070777794662),(1048,9334921798840795529369),(1049,1071984269831364710),(1053,125906229502054),(1059,1053962173263577112),(1061,56826302738956095213371432),(1063,1139539359122522136),(1074,74357387276285060783947878),(1075,531480287876816921),(1078,968389380887748710),(1080,128657491853468),(1090,1053959422873935924),(1091,1053962173935091798),(1093,539798683283568282616250826892),(1100,968380035039043686),(1109,57430765657770610398552216),(1114,125908376985702),(1122,26297272802366881110859801),(1127,56630754844713),(1134,7084396500551558438976),(1139,968381683366830182),(1141,56826413320329801267052684),(1143,9076798001594171539654),(1152,1396149973036736550),(1154,96718788228420168709496880),(1159,75566313294082264026914918),(1162,1396149973036736534),(1163,1130522268021588116),(1165,15385071002865149321257),(1168,16980091061),(1169,1112493574183149722),(1171,1026937274548166740),(1172,62870636617056572025176197),(1180,15906586797),(1182,1139548160517480635),(1184,139100771557460),(1185,531481387388444697),(1186,65289668996545128644722841),(1190,16980459733),(1194,6789226070776260657254),(1210,139103590588518),(1213,117657945514073),(1214,16980598910),(1215,886458763938104537795170590761),(1217,53332018733109),(1219,3416373),(1220,70376663867493),(1221,828762947690086502),(1222,58337607591929471877439634),(1223,1139548160517480629),(1224,64878166073429),(1225,986394433817075869),(1227,1387141674270367764),(1228,70377267830825),(1229,1139539361471373376),(1230,968391030155190374),(1233,64878166155349),(1234,3383607),(1236,16913350740),(1237,792721505616273548),(1238,33249445000048514215288873),(1239,9224480046622621261971),(1240,14563590248),(1241,7969700589106730508421),(1243,138550613131413),(1244,3514709),(1245,11363649245956488470569),(1246,8560118005452541993105),(1247,1044961022799421613),(1249,16913113184),(1250,11363649245956354228269),(1252,11363464594523139973161),(1254,1031433178601300070),(1256,7010587006259187490918),(1259,9076798002144061595846),(1260,8560320677881603981457),(1261,886400735498763035597200613417),(1263,9371810785588483047585),(1264,9076770979996407218326),(1265,140204713017532),(1266,8707894635969509474406),(1267,8781695136259584483430),(1268,9334921792793481552025),(1269,1108014716520284262),(1270,1044952224827121797),(1271,1071984268623225001),(1273,7859141737247776358536),(1274,128105185050676),(1277,6752301057431114416230),(1279,70376663736405),(1280,9334921795542730481824),(1283,1017922379719188582),(1285,8449401514412490408072),(1286,1139548160047718573),(1287,97318120980524),(1288,869298094323474579),(1289,846777897163366547),(1290,9334921797192333541524),(1292,65289853400915678338359429),(1293,9408839395470833500310),(1296,729663412841750553),(1297,70126110225840184721735812),(1298,139104999669933),(1299,1031427681110368419),(1300,70126147114825282269544600),(1301,4706083584322330994628697533776004),(1302,106114751733918),(1303,1062978720045375657),(1304,64878166056985),(1305,819752450236145826),(1306,6899911046515867852950),(1307,9408708775686396182672),(1308,74355727132375418508853392),(1309,12819243169),(1314,139104060219580),(1315,8560262116790984835204),(1316,1148555359906439351),(1317,1603338098971279396),(1320,1044961022799683748),(1321,12953460894),(1322,8590975064),(1323,129208187396292),(1326,1044953874094497928),(1327,38688024583650033143226409),(1329,99517413531801),(1330,8590655575),(1332,38690311993429270745948201),(1333,140200686117008),(1334,8590786615),(1335,9408812373323179147414),(1336,140200551866512),(1337,70126146975197199200444552),(1338,70376663818327),(1339,1135006073687121981),(1341,12953501750),(1343,106115691372688),(1344,8560118009301034098824),(1345,7121285486199130292377),(1346,9334921797192467718304),(1347,837768498280669245),(1348,6980034645),(1349,869298094457921696),(1350,9224218816401341014189),(1351,1134996177076560021),(1353,16845856894),(1354,846779546632364180),(1355,77078097798434753948926102),(1356,70376663818325),(1357,9371810715761507786807),(1358,11879653534),(1359,1139541010738348096),(1360,7121298999747529744544),(1364,1148524020469530784),(1366,69826908004439),(1367,1062977070777671843),(1369,106114550341785),(1370,1139516821281636376),(1371,1062977070778040533),(1372,70124745022643749386526856),(1373,9224218816401340883101),(1374,828755251108757640),(1376,1603340847884836900),(1379,32644797613770723155132457),(1380,959369536578232467),(1381,1135008823070081064),(1387,972894631594500229),(1388,75566940577960761782321298),(1389,108312969625746),(1390,130857454403729),(1391,8449581680390569140357),(1392,1139516820879122589),(1394,9335011874132683276441),(1395,1130522268021661844),(1396,999917878962077875),(1397,75565907353110007013286051),(1400,8523546689),(1402,1148557008972873936),(1403,8560320698775009304709),(1404,9408708772937080242329),(1406,869297544769216676),(1409,11363577188362316185625),(1410,89464311135655545251635236),(1412,11437445230550093021225),(1414,7932928714643804045465),(1415,1387141124380270633),(1417,1044961022799282309),(1418,119859250946199),(1419,7121303503347157229728),(1421,9076653869361651851427),(1422,869298094525046944),(1424,8590647381),(1425,1531332181107580948),(1428,12214501430),(1431,15906676780),(1432,9408663734191557648528),(1435,6980042807),(1438,8449455562006669402260),(1439,8449478083853298319529),(1440,15369781453),(1443,64878099079256),(1445,65289927187904617560309896),(1446,1794261),(1451,11363649243207575085076),(1452,1044954974814601392),(1453,74355837817346209709605008),(1456,7932901677101242024083),(1463,11400524734550818103316),(1465,9334921800491069710505),(1466,1139539362880946240),(1471,56826413396899792099238028),(1473,131403183644834),(1478,767589927709886194533274206263),(1483,70375724294229),(1484,56631627620417),(1485,257522661737762757282076401705),(1488,6980165720),(1491,1135009372758876221),(1493,11363464595622852927529),(1494,1026915284315185189),(1495,11437841569857289994281),(1497,869298644482179126),(1499,139103925674117),(1500,127557846016198),(1502,1108005919353659590),(1503,7121289990347640987785),(1505,463042169349179571497212215443),(1508,1531271707766235156),(1511,55531243233321),(1512,7121289985950198530201),(1518,869298093987987519),(1519,14362787959),(1527,9408906959908926619835),(1530,576507485104668697),(1533,140204243247294),(1535,8670825501939333521581),(1536,56631359111233),(1541,923341289516540074),(1547,9224227824150619988131),(1550,1026919682362122292),(1551,8449410519962276364451),(1552,70377267798101),(1560,139104127500332),(1570,1053962173263855674),(1571,1139548708125474840),(1573,130857723297937),(1575,1053962173263740972),(1577,1396198906136059959),(1579,1135006623913361540),(1581,7896161297045354455124),(1582,1053962173263904832),(1583,1053962173263806516),(1585,729669461565677652),(1587,13208332683067693391913),(1588,1044961022799421573),(1591,1053962173263822902),(1593,107598382910851810972770345),(1596,11437553339481406758953),(1597,139103792046268),(1600,1053962173263708200),(1604,64878098972713),(1605,139100905971756),(1608,869298094457921684),(1609,139100905971776),(1612,138553766780969),(1614,100067638698036),(1615,11363577188362718978073),(1616,1139548708125704244),(1617,139104126992484),(1618,139104126533676),(1619,1139541009933041716),(1620,16980123837),(1621,1139541012483932224),(1622,1139548708125802560),(1623,8590975080),(1624,96718751479049958346686489),(1626,138554170360012),(1631,106115557138476),(1632,11437445230550361497641),(1634,2072789),(1635,140203504943319),(1644,12953559221),(1649,106115556081708),(1652,869295895300382880),(1655,972891877848703045),(1656,64878166073369),(1657,32644797613767974040477737),(1665,5071142201107727433211534411808914),(1668,959382182505422996),(1669,14295441557),(1673,7121289990348245016721),(1674,29319661241962540315353113),(1680,1112507869512106132),(1685,4605438757239141006403171110384577788753887270),(1686,76473302901284455144849452),(1689,7121289985950198505625),(1690,139104060399804),(1691,139105000054972),(1705,64877696311361),(1709,7933059333877612617876),(1714,1148557008569901229),(1716,16845996219),(1717,8560118005452542083217),(1725,968374536876777616),(1727,1148555360443310255),(1728,1139538264443068597),(1730,1031443076219551892),(1731,869295345544437908),(1733,1026920231715643492),(1737,1031425481550143621),(1740,9408668240540568248489),(1742,56631627546665),(1744,56825417187140972093513861),(1749,9076626847213796245663),(1751,7231862351355605778565),(1752,9076640358562769789097),(1753,819747499144962088),(1755,1139548160450666684),(1758,15906676954),(1759,941344691298836612),(1762,139652943757470),(1763,1139516820744904867),(1766,6510272577),(1770,1062975420436258964),(1771,454916894383153193),(1774,31133566412661804620914708),(1776,140203706245335),(1777,138552827191361),(1778,9371972910221762240575),(1779,16912924791),(1782,56826413392396192471875724),(1783,129208187396260),(1786,117112082473093),(1787,129757741858980),(1788,130857722839185),(1790,576525630268178473),(1791,8449455562006669320340),(1792,9334881263696175505462),(1794,576525630469578837),(1797,576525630402502744),(1798,130857454641328),(1804,139104999809212),(1811,11437512780695071825939),(1815,8590778469),(1820,139104194724045),(1826,576516284150521881),(1829,8590655541),(1833,1917141),(1835,6980042805),(1836,1053967671761666148),(1839,139103590695076),(1840,9335119983066211582004),(1853,1135012671696379957),(1857,1062977069368483985),(1868,9076816018191502762162),(1871,127558718431396),(1878,954846692409614360),(1883,13134568225872583958569),(1885,896315288739037236),(1895,1031443076219535558),(1897,572022030842208341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28aa035c61100d5 0x2a743b1808f014a 0x22ac49140af8c22 0x30629089e0817b) (w 0x292438f86f30b19 0x14bc03b40cb87e6 0xc6467180fe80ef 0x37e35d86d4819b)) (q (w 0x361a076c18f06b5 0x227c4308ce302a2 0x42e31b8d2c8203 0x12b41df87030aae) (w 0x45e0c6858e821b 0x2ab2091c569116d 0x1d2c45c41278d66 0x196408b89d6825f))) (q (q (w 0x15a4430411788c6 0x2be439b8a52826f 0xd9c0948ab3047e 0x210434b88ae827f) (w 0x158c43041458a22 0x5c6452872b02a3 0x76c58680810119 0x1444046c8af0096)) (q (w 0x9ec1b188a50a1e 0xd8c0464177860a 0x212a046c533060a 0x38c430417d9426) (w 0x5de28c817681c7 0x9ec1b180e30661 0x6062fe88b281c7 0x5f450980970d79)))) (q (q (q (w 0x61e1b183050e56 0x25c0c0c1810db1 0xd8c182817d1426 0x38c0c3808d0d6e) (w 0x2360bb827b114a 0x227c0468c8b116d 0xe40208ece811b 0x106a04bc4c50a5a)) (q (w 0x17a411840e38b66 0x16dc2d785ec82ef 0x5e4381417d8472 0x61e09b88b682f3) (w 0x2292046c08d115a 0x22dc1ce808d0c96 0x22946e6839c8377 0x22040dd88410096))) (q (q (w 0xa417889fa8377 0x6ec45b40298bee 0x7146e685328377 0x22cc02f81e70082) (w 0x2a1c0ad88b90d96 0x13c4452808d0632 0x22b4440827b0096 0xa436c41c58376)) (q (w 0x1444046812500be 0x22e40e2827b0096 0x2a1c0dd88ad02b6 0x2204452808d0632) (w 0x366403f80ae8053 0xc3404683191662 0x17c2de83690052 0x220402584f10082))))) (q (q (q (q (w 0x2bc13988b8815f 0x229404681250bee 0x17a44de8b5a815f 0xa405785b5046e) (w 0x1f02057c88106d2 0x1646b58a73041a 0x1661b4808b16b6 0x6ee44083691379)) (q (w 0x71651a82d506a5 0x23c3e081fb0459 0x6ec0e281070206 0xa402c869d0e9e) (w 0x2bc459888106d2 0x220405788b30c1a 0x2bc30688b280b3 0x179425f41bb9102))) (q (q (w 0x9d4456815b072e 0x22cc440808d114a 0x104c3e041c5815e 0x71445c84f31662) (w 0x22cc02c822f0376 0xc344408369015e 0x154c62740298052 0x250443040598aca)) (q (w 0x9ec09b88ac815f 0x23439f88b70052 0x1c0c2b483c88053 0xc6445b8b2f095a) (w 0x2bc45b41bb9166 0xa404684df0376 0x15ac2ab8c4e815f 0x1b2c27b865b10c2)))) (q (q (q (w 0x2cbc25686551172 0x2294046860b116e 0x2bc45680291166 0xa40b888b68053) (w 0x292432d80588053 0x22b445b80290dd2 0x2361d3873280b3 0x2be2688523022d)) (q (w 0xe7208bc3bf10c1 0x16445c88b70e96 0x45c07f4059915a 0x22dc01480591082) (w 0xa420a88b680b3 0x6ee725889e82e3 0x6ec39281b70859 0xa445b82bf1172))) (q (q (w 0x6ae0d58a528377 0x23a0ddc1bb10c1 0x28c215417f82fe 0x5c40dd40a386ae) (w 0xa41df88b682e3 0x5c60b881c590c2 0x1c943368a530865 0xa458b81708393)) (q (w 0x29fc0d988608397 0x7140b881cb0052 0x147428c814482e3 0x51602c80290a1e) (w 0x371431f41cb9cae 0x10b41f983f114fe 0x7660de85330d2e 0x6ae21681ab0855)))))) (q (q (q (q (q (w 0x72436b41db8052 0xfcc1f783f11172 0x1adc0a2802903b6 0xf520e4c1c5115e) (w 0xee444f81cb0bea 0x149c01481ab0052 0x5bc3e0802515b6 0x5c40e486d106fe)) (q (w 0x10ca0e4c8b7028a 0x19b41f88a53038a 0x72601481c907de 0x5140e5c72514a9) (w 0xa41f988b90392 0x8342eb88b283b7 0xdfc3e080591102 0x1b440b7814502e2))) (q (q (w 0x6ea0fbc6b503b6 0x16444f8b03072e 0x76c0a2817103c2 0x51464481f68377) (w 0x14ac5a541f78d6a 0xf459785ca845b 0x2b6c35583050432 0x210401481f71132)) (q (w 0x1f040178025045a 0x76c368816f06fe 0x532118c14502e2 0xee4648424b895a) (w 0x35ec2d780a484ab 0x8c41aa83570476 0x8b442081f708c6 0xdfc3e0802f004a)))) (q (q (q (w 0x5140b886d102de 0x2cc3e040a583b6 0x95445b416f805e 0xa41bf816f03ef) (w 0x5be0ed814502e2 0x5142da86cb0b99 0x1ddc2ba88b8845b 0x1de40c687bb116e)) (q (w 0x5bc24081bb022a 0x1640148881045a 0x22bc0e4814502e2 0x4560798119014a) (w 0x1d743888597023d 0x1adc3bc87810f76 0x228c3778220823f 0xc7c19082fb072e))) (q (q (w 0xa406388b7023e 0x7da02cc14500b2 0x16444f820f0166 0x3cc05c81150486) (w 0x5140b881e10052 0x46405288af0392 0x2e60a28e4a80b3 0x1c9445c8117057d)) (q (w 0x72401488b70172 0x1641a981cd0202 0x76c0a281710052 0x164066884080b3) (w 0x4fc1ac40b98052 0x32e01480cb0cc6 0x210405281c9020e 0x5c4365837f00b2))))) (q (q (q (q (w 0x32a066c1db028a 0x940668131034e 0x1b2c1bf8217005e 0x2e405281db0392) (w 0x2104094814502e2 0x299202cc02900b2 0x22bc02c88b90e4a 0x1660a281c9014a)) (q (w 0xd9444081450301 0x1641af889f024a 0x12b438140298052 0xa4052cb2f00b3) (w 0x1c2a014c1c5116e 0x294c21740b994a6 0x33650788808197 0x40635c85fb13b5))) (q (q (w 0x2b208aca5317b9 0x7412740ad8602 0x1b240604017802e 0x6e417980a8803b) (w 0x16cc18986ae8183 0x22e46898a36822f 0x4e429588af0b2a 0xa4450837100be)) (q (w 0x19a208fc3bf035e 0x2a64456413f8312 0x170c32f88ae828b 0x16f45e785190a22) (w 0x5be01488a1115a 0x5bc459810d116d 0x36444f80db1102 0x36e62988a281b3)))) (q (q (q (w 0x5120b8c01f0c2d 0x22840a8872b0d72 0x48e43081230052 0x516070836f0ba9) (w 0x30c2091c123116d 0x155c43041518a9e 0x153c08541819862 0x6ee31f8a708217)) (q (w 0x1fe20e2c5ef015d 0x6242c641c98bee 0x3a427741898a92 0x16c29b40e988a6) (w 0x7120edc36d01c2 0x6f409d41f78aa6 0x1ae42f8420f8a66 0x1660858058845b))) (q (q (w 0x42e01481671141 0x313c3758c310e05 0x22941dc85570ad6 0x22dc43081678246) (w 0x1b4c12f8a6a8463 0x43443042598b02 0x14645e788b304bb 0xa44508187115a)) (q (w 0x962130c123114a 0xa6442042598a4e 0x229405f80c710c2 0x227c0c388ad0246) (w 0x329427c40bf8462 0x35fc36c80630bee 0x9844408a0f0ff2 0x22b435c82590a32))))))) (q (q (q (q (q (q (w 0x1b2401488a1030e 0x25f409188a5116e 0x332031c8b9116e 0x229408688b3179e) (w 0xa445088b70246 0x22b403188af0a22 0xf3437340cd830e 0x27a442088c51a2a)) (q (w 0x22cc5e78881019a 0xa4450810d077e 0x144445b8231113e 0x61c4568063115e) (w 0x2292031c123114a 0x2182066c1230392 0x974452406380c6 0x1b920e4c8b30246))) (q (q (w 0x65c392815182a2 0x7245e78881141e 0xa445082310246 0x36c2c4419780c6) (w 0xa445083711062 0x147442081bd00c6 0x61c45681970a32 0x22ca031c123114a)) (q (w 0x1d6c30586530962 0x313c6188b590cfe 0x2204262855f0a9e 0x227c3bc89a500c6) (w 0x143c01488a10462 0x61c45681970a32 0x143c262843514a6 0x65c28c8511115e)))) (q (q (q (w 0x48c4528187115a 0x2fc0868bac80c7 0x18c4cb831b10c2 0x22940cb8511115e) (w 0xbe40c388ad0246 0xa44508231113e 0xf3406c4063916e 0x2efc2168a2d0276)) (q (w 0x6bc03183970866 0x22ca05fc123114a 0x48c452810d02de 0x2fc1b88881022a) (w 0x227c03183970212 0x22940d7818702ce 0x268c2b140bf8246 0x22cc44085fd0d72))) (q (q (w 0x229401488a1021a 0x47c2c440d98246 0x6bc05f80d906e2 0x61c4568123114a) (w 0x22e406683a8817f 0x43445986b90e96 0xa44508123114a 0x218405f88410ac6)) (q (w 0x33409740bf916e 0x229408688b30216 0x14ac42085270246 0x2fc29188ad116e) (w 0x6044f140bf90c2 0x33645c8063072e 0x14440148b371141 0x2fc4578137115a))))) (q (q (q (q (w 0x18c1cb805881b3 0x2204177815080b3 0x22cc09188a50bfa 0x2284066859500b2) (w 0xa605f88af0052 0x36202cc6b91321 0x1882014c8b70052 0x12b447d40638dc6)) (q (w 0x1bac6db40bf8dde 0x1b543928562819b 0x256424c88c7024a 0xefc3d540d98ff2) (w 0xbbc4f488510e96 0xefc2f280d9124e 0x3ea06cc7f912b2 0x1b64392819501fe))) (q (q (w 0x126446381250daa 0xefc2f289530bee 0x13b400688f481b7 0x1f6c392878312b2) (w 0x42e0fa8ac11c5e 0xbbc4f481951cad 0x231c08580db1122 0x17944a985f70932)) (q (w 0xa406c8563077e 0x367444140d9920e 0x42e0fd80e281b7 0x29d206cc56901b1) (w 0x294c27b410d824a 0x20142f983590cf6 0x217c2b48890822b 0x1ad45a3411f9136)))) (q (q (q (w 0x25bc2b488788247 0x23fa09bc953025f 0x21fa0a8c3a3077a 0x109c4a64167883e) (w 0x10cc1fb8a2c82df 0xef40144181885a 0xfd416d842a830f 0x6061b881811566)) (q (w 0x1c7203dc7a100f5 0xffc1c641978376 0x72616c888a8377 0xa2118c54f18bd) (w 0x18cc73042598746 0x986174802884bb 0x15ba131ccc11179 0x122c24a80cd077e))) (q (q (w 0x9b6542802884cf 0x9ce37a8a710e45 0x231c13ac39d11a1 0x5213dc51f0a3a) (w 0x1acc70542998352 0x32d42b18870855b 0xac62a8887c855f 0xabc159c55f1385)) (q (w 0x121c248856c855f 0xb0e5408240857f 0x34aa103c2070051 0x16dc21f42d58d86) (w 0x258c330897085b7 0x118c1ac849685f7 0x96e2fa825b12ba 0x452180c9bf0051)))))) (q (q (q (q (q (w 0x215a18fc3450d46 0x19844b04321803e 0x24008843a864f 0x129c56c43298026) (w 0x361435684d509a6 0x7fe0ff80288693 0x32a1a5c4c5010d 0x19f2065c1550282)) (q (w 0x17b44b0415585e6 0x8940ba82231b02 0x155c651434d8bea 0x25bc1dc87030a72) (w 0x118c35186ab092e 0xd344ae85ef0bda 0x88c11285fd0bea 0x154c5fa8926869b))) (q (q (w 0x5d4466896f0a72 0x90c24b83790d46 0x25721a7c5fd0bea 0xc9a1a9c5fd08c6) (w 0x149c00a432798f6 0x14e429e84c50cda 0x17b4351834f0e4a 0x1aac2fa84970c12)) (q (w 0x25744b783530bda 0x96c17d85f5064e 0xefc43c434f8bfa 0x21d21bcc5fd12de) (w 0x19844b0837f877e 0x894123834f06f2 0xc9a123c34d0446 0x17bc4ae89611952)))) (q (q (q (w 0x8942fe85f5048e 0x25d413442478446 0x19844848961003e 0x249c0fb807884d3) (w 0x24344ae896f003e 0x17f412d824304d2 0x7de1118225048e 0x42402a8a5d011d)) (q (w 0x71c2db86090fd2 0x17bc2f684970e42 0x215c4ae83530a56 0x24220e3c5fd0bea) (w 0x31ec1cb83cb06fe 0x19844b0824792ea 0x96c17d81f7038e 0x17f42fa82250446))) (q (q (w 0x96e1588cb483ef 0x9a626280871682 0xac60ba89770b2a 0x4c1748d81042d) (w 0xd2c2a78683033e 0x18f425c8595098a 0x59c40584550b76 0xd140fb82430562)) (q (w 0x8940ba82230bea 0xbee2a882ae8563 0xc5c0c98d530afd 0x108c486896f063e) (w 0x89411183450d46 0x7dc2fe86b90bea 0x153c72c431f8562 0x13144b7855f09ca))))) (q (q (q (q (w 0xac418f89710b2a 0x8942fa85fd03ee 0x2334183854683ef 0x264446342b192de) (w 0x974466839d08b6 0x15fc46486870492 0x103c18b83590b02 0x234c4688ba10dd2)) (q (w 0x92636d87270e56 0x317a13ac3eb04e9 0x148c2c386c71772 0x1adc34380371d76) (w 0x2bc446982750d6a 0x317a13ac2490bea 0x13142a7855f15ea 0xc5e46885f507d6))) (q (q (w 0x307218fcaf111a5 0x7c4218051000e 0x1a1c13a88bb118e 0xc7c18b86b50d72) (w 0x15ac62f40078492 0x131414c40518aae 0x9d635a87508493 0xa66287851904bd)) (q (w 0x234218bc2230d9d 0x23344fa86830c7a 0x29ac17984c90246 0xa4c441431f84f6) (w 0x1ae419d8b090446 0xc9e299825e8527 0x17d44688af500a1 0x331c44240518db2)))) (q (q (q (w 0xa6428a88c71192 0x1ae4193886300a2 0xfcc45d8a6b0992 0x16fc6778c6680a3) (w 0x1b642d488830a1e 0x18ac2fa89f50c22 0x14438b867f0d02 0x1e1c3c587d30e92)) (q (w 0xfd41e686890526 0x22ec17e86b907ee 0x13241f688bd07e6 0x210a028ca6b05e6) (w 0x392a028c051063e 0x276401442938e4a 0x1b0443280e28533 0x13a442d40e389aa))) (q (q (w 0x34dc427431f9d5a 0x85401e8b12864f 0x8461088028868b 0x211a1a5c5af1065) (w 0x16bc40a81150c86 0x216c1ac8de10dd2 0x1ad435b885d10a6 0x158c41e41158d66)) (q (w 0xd3e53f842a869b 0x20f437483c5064d 0x2142193c31f10ba 0x45427483799532) (w 0x20f21bfc34d0e56 0x2ad4381439181b2 0xdfc424863d095a 0x2124570883c8747)))))))) (q (q (q (q (q (q (q (w 0x45436c437f86fe 0x20fc2fe834d032a 0x13a41d1885706fe 0xdfe18f8848822b) (w 0x14021d1c42709fd 0xba632783bd05d2 0xefe41e856b188d 0xa3420784df0721)) (q (w 0xf1635f8a988723 0xd343928115108a 0xe441bc43c990a2 0x21141a687250d7e) (w 0x1c941e24379822a 0xa41d183c88723 0x1c0a1bcc3bf06f2 0xee41df8e190f6e))) (q (q (w 0xe8c2ab883c8747 0x37fa1e2c85b0747 0x2b400043c98612 0x2124193885a8003) (w 0x196c27f4327878a 0x25f442e86c90e36 0x1b64392897b032a 0xf341a685fb14da)) (q (w 0xf1635c82f91612 0x210a1d8c3b10051 0x652193c327078a 0x215c22f850f0142) (w 0x1d242ef85e30db2 0x1ae41a683270f16 0x216c11285fb0486 0xf340d5890c8143)))) (q (q (q (w 0x26943ee8b090bbe 0x145c0cc895c864f 0x16a44b8890d0db2 0x93a0ccc5fb0d72) (w 0xcfc0f2811d823a 0x11843d282ff0e62 0x11e0238e270076 0xea20dbc1b70e75)) (q (w 0xdd20f2c5fb0d72 0xe9c15883270632 0x24340cc829711f6 0xf3408082430666) (w 0x26943a6897f066a 0x177c4b782250bf6 0x66605081e50fba 0x7c6f2801d12a5))) (q (q (w 0x3e422f895d0332 0x1d342ef85e301e6 0xccc4d287dd12fe 0x79411285fb0d72) (w 0xe744a9401d8142 0x79430040f992de 0x46c6ee41998142 0x24644638047095e)) (q (w 0x1f943c781990932 0x10c28b80f90bbe 0x79400e876d1462 0x28411285fb0d72) (w 0x295c2ac8cb4803b 0xe7430584510a9a 0x55a023c51d02e6 0x153c34186710d3a))))) (q (q (q (q (w 0x182c26286790abe 0x10a07cc4ad0c7a 0xea4050801d008e 0x762fd86b90142) (w 0xa2023c53d1b79 0x2861cb83bd1392 0x2acc0d3835b0109 0x46e395848c810b)) (q (w 0x244a0abc72b14d9 0x3f20ccc90714de 0x1e3c17c8b57015a 0x2b943f288d30f06) (w 0x1d544b889770bbe 0x6643d486a10d92 0x89422f84610a12 0xca056c4d10232))) (q (q (w 0x37740f78017802e 0xee436f4033844a 0x25dc01988d306da 0x4644b889131072) (w 0xa41e1891081fb 0x27cc0f5862b06da 0x11042348a4b0b7e 0x16a42fd80e109de)) (q (w 0x205c01988be8333 0xbe44088032834f 0x15940da40338666 0x2344028897d0e36) (w 0x1ae40cc81a70066 0x1ca019c1190bf6 0x37d40dc89ab077a 0x14fc52985650e06)))) (q (q (q (w 0x25bc0c9897d0ad2 0x161c2848033121a 0x3f43648a1b0b16 0x1f7c3c787730fa6) (w 0x1ae405685e30fca 0x143c00e82250bf6 0x10c08d85150a32 0xce268848d0e4a)) (q (w 0x14648682b111f5 0x1ce47f8ae51179 0xb1446881db0a7d 0x1c6c0398d03011a) (w 0x16b4364871d0b0e 0x24441d6873280e7 0x1b242d68073117e 0x3f417b82fd079a))) (q (q (w 0x1dcc19f8339095e 0x8942f187e50f1e 0x93c00d8a4a80e7 0x1443b987d303e2) (w 0xbfc1e687e50fbe 0xce43a684af05fa 0x8942fd86b9067e 0x284522401b8236)) (q (w 0x161c27e88cd0326 0x26ac04c809b03b6 0x35fc52989d70372 0x25bc364897d0a7e) (w 0x177c34a890d12e2 0x1e2c4c387490202 0x11843d2801b0f0e 0x1cc01d843708be)))))) (q (q (q (q (q (w 0xcc0798109020a 0x143c00e85fb0d72 0x1c94021811b0a2a 0x246c3ef401b891a) (w 0x3c446385df01f6 0x1464199801b12a6 0x6e24687250086 0x255c019c0a10bc9)) (q (w 0x11c3a34051920e 0x2b7c4bb86071436 0x2a7c384404789a2 0x134456f80470066) (w 0x1e3c19f80f300a2 0xce17c85bd0f06 0x1b243a38bbd1b79 0xc8a023ccc512ee))) (q (q (w 0x35941338b41177a 0x25644ab8e5f0d92 0x169c22f8047120e 0xcc3f281010bc6) (w 0x17ec12186b90632 0x1464287801d044a 0x123439280430236 0x126446340338036)) (q (w 0x1460708d84808f 0x1444688ca70e11 0xcc02384d115be 0x143c00e801b0b7a) (w 0x2aa200dc0430a32 0xce1b683b9010a 0x5e431589ad12b9 0x8a028c7030bca)))) (q (q (q (w 0xe5c258895d0c7a 0x25f401988c900a2 0x24244a7896112c6 0x1234392801b0082) (w 0x143c28c85150236 0x6e00e82430086 0x1cea011c5fb00b1 0x14600d80338ac6)) (q (w 0x2e6c52585770051 0x161434240598bf6 0x3484239819700b6 0x16b447f80590882) (w 0x1e3c3e984c502d6 0x14bc2ef87e50fbe 0x16600e80e10036 0x25dc02c809712dd))) (q (q (w 0x10400d848d0e4e 0x8e011895680b3 0x126202cc96100b2 0x17ec35c8991012e) (w 0x1cba02dc01b12c2 0x126412780e1008a 0x10c3f285110ee6 0x16c4b785df03d6)) (q (w 0x6f41b68ce90052 0x8942fd80591222 0x1664b0801b003a 0x1e3c3b9801716ad) (w 0x177c0f787e50f06 0x3b3c0114017844a 0x14cc262801712de 0x20d44b0805911a2))))) (q (q (q (q (w 0x7408c85fb00a2 0x181a011c0410036 0x1a0a028c6a91bea 0x202cc4c50c16) (w 0xbe418d899703da 0x16e67480288003 0x1ce09c80b30275 0xbe400081e30635)) (q (w 0x1ce407c89768003 0x10bc1cb80010efe 0x17ec35c8b09079a 0x8c2788119044a) (w 0x7400d81bd05f2 0x1c0a000c92f1072 0x25dc6de897d0142 0x294c0008787130e))) (q (q (w 0x8c00d85830afa 0x14a44b881d105f2 0x7400d81bd0046 0x21603a83828003) (w 0x2ba42818bbd0d4a 0x1e2c3a485e308be 0x2362c086c90bf6 0x2c2407983cd152d)) (q (w 0x5424e808d067e 0x89435c86c90b02 0x6f417c80230a52 0x1ea046c01d0036) (w 0x178c126824f012a 0x1de43bf87dd0e72 0x54401481e91756 0x8942fd86b9072e)))) (q (q (q (w 0x92203dc02309e2 0x10bc52982df0b06 0x5ec1e683e300f6 0x204419f8b0918f2) (w 0x14a411286b90666 0x6c0de82f90046 0x1ec2174095803a 0x294c1e683e307ca)) (q (w 0x8c2b985830e26 0x1e24401801d037a 0x178c01d81010d1a 0x89404a878b0e92) (w 0x74400d86b90bf6 0x6c0de80230a52 0x6f40e8403b803a 0xf7c389857300f7))) (q (q (w 0x1e2440181010d1a 0x14a435c878b0e92 0xec011801d0036 0x60468001012a) (w 0xee488856310d1 0x5a046c01b0002 0x177c3f2878f1022 0x4642fd86b90666)) (q (w 0x1b4a00bc2f9003a 0x2c240b583cd0b5a 0x117c12282ae812b 0x2543c587490bc6) (w 0x1c9c13886c900ea 0x123400b8001011a 0x8942fd86b905f2 0x7400d80230a52))))))) (q (q (q (q (q (q (w 0x1d42af82308003 0x123439388d311a2 0x5e000801b0046 0x1b243698541059d) (w 0xf341f6826280eb 0x160400a849d00ea 0x329c256893c80eb 0x234c63c88d1117a)) (q (w 0x6f4011852900ea 0x5c45f801d0036 0x234200bc001119a 0x5c3c5873901f2) (w 0x6c11285fb119a 0x6f403a40178002 0x16b40cb40758a52 0x1d445f816b117a))) (q (q (w 0x8c29486c90b02 0x1e3c000801d0036 0x1d600b85df0fca 0x10bc1e686910e25) (w 0x5421a857314a6 0x22f40de83a7098a 0x1c9c63c88bf11a2 0x1e3c401807511a6)) (q (w 0x177c24687e50fc2 0x8c29486b9002e 0x6000801d0036 0x18ac61882cd19e5) (w 0x6f41dc87030866 0x330447f401786da 0x294c2c98449079a 0x74000836d002e)))) (q (q (q (w 0x6c011857d0b06 0x6f4011852903a2 0x311200bc01d0036 0x1bac3768c790abe) (w 0x1d600d897d0dde 0x15c452984490df5 0x131400a84350a7a 0x14a400b877b00ea)) (q (w 0xdb400d81bd0046 0x23ba03ac01d0002 0x11a4237869b0092 0x38409d84ef002e) (w 0x8c294807509a2 0x41b6801b037a 0x330447d4017803a 0x2d6422483cd0c16))) (q (q (w 0x10d42be8a530b26 0x6f429484c5002a 0x6c00e801706da 0x1cea00bc0010046) (w 0xb3412681e10966 0x1d666c84328093 0x5c3c587390092 0x8942fd81bd06da)) (q (w 0x5e000801d0036 0xa6a024c3cf1535 0x3e4488408d8036 0x16a40468727121a) (w 0x123400d82250bf6 0x124584878b0e72 0x1d2408082fd002e 0xbf40248b090f16))))) (q (q (q (q (w 0x34dc0cf4049802e 0x23b448883ad0dde 0x124046848d0e4e 0x6000801b002e) (w 0x140c079845f053d 0x21200bc6c91436 0x12d45c680f30d1e 0x12624e85810d92)) (q (w 0x117c5748bbd0109 0x2163c587490bc6 0x8942fd86b90092 0x6a400a849d079a) (w 0x1b4c36487190596 0x14a400085810b5a 0x12600d801d0046 0x8942fd86b90109))) (q (q (w 0xb2c0d48015093a 0x160436986c90e32 0x7401185290002 0x1a943698baf0036) (w 0x1ae402482fd002e 0x7429482250bf6 0x6c01180010b02 0x5e0b389768003)) (q (w 0x222200dc27b1085 0x291a00ec8d70096 0x17c2f4817713da 0x8e2f7803f08c6) (w 0x2ca2024c2a30051 0x9dc01440858a32 0x2562568a0c811b 0xa204bc6ef0719)))) (q (q (q (w 0xebc01440998782 0x2861dd80288137 0xa2056c2e70051 0x84c01440b385ca) (w 0x3e6102802881e3 0xa207ec6450051 0x18d401441018c8e 0x4e615580288237)) (q (w 0x87a0a8c2a50051 0xa3410c4167851a 0x5e6326802882d7 0xa2038c0710051) (w 0xaa4014417b854e 0x6661468288832f 0xa1a0cfc28d0509 0xa3417a41a7851a))) (q (q (w 0x7461468216836b 0xa20edc28d0435 0xf1c01441e185c2 0x79613c802883c7) (w 0x1942036c06d0051 0x9f401441e9851a 0x7be16b802883db 0xa20f8c29d0051)) (q (w 0x1a4014406780ce 0x816505802880d3 0xa2109ca8d0051 0xb64014421797fe) (w 0x86e1468b828433 0xa210fcb7f0051 0x302c01442319506 0x99e3af802884c7)))))) (q (q (q (q (q (w 0xa2138c28b0051 0x2dcc01442778dc2 0x9f660b802884f3 0xa2142c9390051) (w 0xa840144287967a 0xa2e14684be8513 0xa214bc54b0051 0xa3453b429b9786)) (q (w 0xa7e3208028853b 0x30a150ca630051 0x178401440c3851a 0xa962d280288547) (w 0xa2153ca250051 0x2b2401442a98eb2 0xac66f680288557 0x43a162c7c90051))) (q (q (w 0xa340ee410f851a 0xb3e45a802883bb 0xc8a16bc83b0051 0x7f401442d9851a) (w 0xb86171802883fb 0xa2171caeb0051 0xa3419242e5876a 0xbd625b802885cf)) (q (w 0xa217fc4010051 0xa340c2431b8e82 0xc8e2808028830b 0x3620b7c16f0051) (w 0x72401440d9851a 0xa3617480288393 0x2432014c0950051 0x288440640958642)))) (q (q (q (w 0xc86008800905d3 0x37ba04ac09512a5 0x4c19043258c1a 0xb0e161826e8643) (w 0x2b1a0eac1d510b5 0x11c46f82f901f6 0xc9e261856c81f7 0x3de1f481bf01ed)) (q (w 0x1f32049c0c70125 0x6fe17c84471766 0x9de640836b04ed 0x322c38186eb1299) (w 0xa3413b433581fa 0x674059832284ef 0x25f435382771112 0x70434586eb0dda))) (q (q (w 0x322c38180a5066a 0x266c43440b381fa 0x396435987c4833b 0x1bb44be819d051a) (w 0xcd40e0868b0dd6 0x3f46458703014a 0x1e7c02d40b38166 0xa341d1836d0ef6)) (q (w 0x322c38186eb0dda 0x674059833501fa 0x1bac19a81c10d16 0x3f46458703014a) (w 0x8c4186841880b7 0xfbc0f7842a814b 0xd9c0c3826d1566 0x61e1b187b28167))))) (q (q (q (q (w 0x324422280b702bd 0x2de0ba84ad082a 0x291a0a6c4d90299 0x17a402f8177007e) (w 0x70626884cc82ef 0x6aa0afc4d502bd 0x184456e40f781ee 0x16e1d8805a8463)) (q (w 0x9b603688eb053d 0x1cea050c0a10e75 0x2bdc07142778362 0x8dc0ba85b5121e) (w 0x149401140e38bd6 0xa3606c873a8047 0x14ac0bbc5ef02ed 0x33c26a8d088647))) (q (q (w 0x239a05ac451016a 0xe7c146433588aa 0x1cec1d2870c851b 0x5dc122855a867f) (w 0x184440a85ef08c6 0x1cea0bbc52b00be 0xd0c19642458aae 0xe0e490889a8687)) (q (w 0xe7626885231b09 0x3846c2815f06a1 0xd4632e80c882bf 0x24421d1c6ad1be9) (w 0xe8c319876f0c2e 0x18a424a81af0232 0xa0435386ab06a2 0x38bc4b742818192)))) (q (q (q (w 0x5c538866686a3 0x3240d686a10502 0x8d42f484648503 0x32ba11ac6a10d56) (w 0x37d430b43a78e4a 0x49464e43ad802e 0x1ca43428016875f 0xeb21d8c6a70d42)) (q (w 0x7221d6c6ad0232 0x36ba1dac09b011a 0xed4004816b0942 0x198c13981630a7a) (w 0x32406b83070d42 0xeb40d081ad0502 0x22441ec8a5e82c7 0x10844e4416b91be))) (q (q (w 0x9ce14e88d11136 0x9cc04d806d053d 0xc1c17b83b102c6 0x6b40d881a10322) (w 0x2eda0b1c1af1222 0x58e0b181918502 0x58a139c06f08b1 0x8d2140c6ab09c2)) (q (w 0xec42e042358c12 0x25bc18688e91222 0x6840d78281046a 0x58c0d680c90362) (w 0x3e402441638322 0x23ac024c1c905c2 0x5b42a18389060e 0x26c03680d702c6))))))))) (q (q (q (q (q (q (q (q (w 0x6461c38da081f3 0x1c0a0e4ca71070a 0x8d60e486a717de 0x187c38142818766) (w 0x4fc0c7838b053f 0x2435382810b1e 0x155c06b83b30ad6 0xa06488856302c6)) (q (w 0x5b44b0802d1ab5 0xb9c00b813f0b2a 0x1ab435088e912ae 0x35c0b183a501f2) (w 0x3e406c8281061a 0x1c941738016805b 0xb86006801681b3 0xcda173c3a50469))) (q (q (w 0x24173858f053e 0xe9435385570ad6 0xa7e06b81630502 0x5b429e806f0ad9) (w 0x1bc006813e80df 0xe9401684df053e 0x3606b81630502 0x63447580210265)) (q (w 0x32c0b6402d81ae 0x4cc4d9802107d2 0x861d2816301ae 0x4b41f480650181) (w 0xe9452980f7085e 0xe940c883e880cb 0xb4032802080df 0x341d285a10b3e)))) (q (q (q (w 0x22006c1630502 0xecc2ab856b1a6e 0x14f400440218d4e 0x8340298273064a) (w 0xe8c30b815b02d6 0xbdc08c80170e4e 0x3e4468828b01ae 0xc34183800d081e)) (q (w 0x17d4536402d8042 0x1dbc22a86ab0b96 0xc3401088e90a7a 0x29b42fb825080a7) (w 0x1a9c474805312de 0x35c0b1802d0392 0xaba029c30d0042 0x14c3958bfb0afe))) (q (q (w 0xb40e4800d0d42 0x1c72006c0d702c6 0x13840b5402d8392 0xa2c392861702b6) (w 0xb400b4053881e 0x23441d18053005b 0x1a8417b86ab0232 0x35c183830d0d4e)) (q (w 0x14e00680f902c6 0xecc2b582350011 0x58c029855701ae 0x5c066861680cb) (w 0x15ac004811900ca 0x15a402985570766 0x1962b1805380a6 0x1c9c0b5820d0649))))) (q (q (q (q (w 0xb4207828b02b6 0x35c35386a105ee 0x23442ae800d02c6 0xc3418380f900ca) (w 0x14c2a885610012 0x19430b802c80cb 0x1a8408c80530aba 0x340b180d70d4e)) (q (w 0xb7c0068248805b 0xe94037842f0a66 0x58c01680d71222 0x3624a848b0ada) (w 0x2e416f81a7066d 0x1bc217800d01f2 0xc4c0b183a501ae 0xe9406c8a98801b))) (q (q (w 0xc1c1d786a101f2 0xdcc4ab800d061a 0x10b41b88307061a 0x35c48883a500de) (w 0x841d1802d02c6 0x1fcc2ca82e0801b 0x202463184ef0a4a 0xc343fe84390d5a)) (q (w 0x70c189800d062a 0x3418a83070fea 0x1c9417040218626 0x70c3fa40218042) (w 0x318c684402d8e56 0x10e4356802d1012 0xc4c01087fb060e 0xaba010c315001a)))) (q (q (q (w 0x3401084930922 0x2582006c313062a 0x6c400a858104ae 0x5c39d84c50a66) (w 0x861cf84df02b6 0x241a016c0fb1121 0x78c39d4053834a 0x1be1d9873a80cb)) (q (w 0xc84640843b00d5 0x2e600980090022 0x306444801f1121 0x76c20a8e5704b9) (w 0x10fc07e863d140e 0x2400980110876 0x15ac39d40cb8c86 0x36617786e4819b))) (q (q (w 0x37da07bc1bd17a1 0x17ec44b40f983a2 0x5c44a940fb8bee 0x395c45f412d921a) (w 0xd5c11d817e8267 0x179c137413f86aa 0x1314035805f0d02 0x6c06d406b8bd2)) (q (w 0x147427a40db919a 0x5ae0ea891082c7 0x23843fe84d101d1 0x6461d2873a82ff) (w 0x1cea0d2c23b08c9 0x6bc39d41a781ca 0x135c3b789e4835f 0x5f401f886d087a)))))) (q (q (q (q (q (w 0x7c42d85b508c6 0x5f62fd840f0296 0x1344231886d1451 0x17ec2fa824302fa) (w 0x1d84057417d802e 0x2be096852300f2 0x16d42fe840f02fa 0x113a0bec0170bf6)) (q (w 0x134426680370222 0x532088c017025a 0x7340188adb0f3a 0x12b4330880b0972) (w 0x17f4207817d0222 0x91a088c5fb0b6a 0x17f4088895d0bea 0x4444b080170bf6))) (q (q (w 0x4b64ba89608223 0x52c4b08a990065 0x1c9c207895d025a 0x4b635985fd0bf6) (w 0xc7c3598a9901d5 0x103c121814b003e 0x1992075c5fb0e4e 0x90c07584630eca)) (q (w 0x44409685ef0bea 0x2bc00b85fb02ea 0x17ec207812d0bde 0x25ba057c0170bfa) (w 0x27fc0a540eb8066 0x4b66e685dc8223 0x4b20a5c30d1d31 0x17ec05785f50486)))) (q (q (q (w 0x1acc393840f0222 0x1cea088c017015e 0x1d0c39d412d85f6 0x134c3768444829b) (w 0x25bc53a803282fb 0x17f435980af0222 0x452057c0170e4e 0x1d2c4a9895d133a)) (q (w 0x1acc2fd8a9914ea 0x44600b87250bfa 0x1bb416d81d70fd1 0x13440e2803f13da) (w 0x1d2c4a98857038e 0x1c9435985f51532 0x25742f78353002e 0x23942ca85fb0bfa))) (q (q (w 0x25bc2fe80170222 0x1bf439d403f8bfa 0x17f401f80ea8223 0x5d42fa8268807f) (w 0x3ae01f844b0bf6 0xb0433e8467092d 0x13240aa41b185be 0x67c1d0814882ab)) (q (w 0x17fc0aa86290362 0x27ac233808682ab 0x10e400881550d36 0xd141808aaf104e) (w 0x5566de81751682 0x6c61af83b70e75 0x23a440d859512c1 0x5d41a284910362))))) (q (q (q (q (w 0x18240cc8c1e8363 0xd7c366823915fa 0xc24100839111d2 0xc0412189570362) (w 0x112c2fa85fb02ea 0x17d40758155092a 0x3ae2fd803f002e 0x23a20aac9930e75)) (q (w 0x70e4b081b18b2a 0x5c0e2c7251841 0x7343308c5a838f 0x12e4014845501f2) (w 0x71c4ab880b0c7a 0x5c35982430e4a 0x3ac2fd803f02ea 0x1314043812c8053))) (q (q (w 0xfc01485fb0bea 0x21e01988d08053 0xa4483849f0075 0xa600b86b3015e) (w 0x5d455b8b4d1b79 0x17d42fd803f0052 0xfe236867c8053 0x2be2d9820114a1)) (q (w 0x6aa075c4c91d05 0x3e61af8a8b08fe 0x71e293857d0029 0x72630482c7092d) (w 0x25720e6c2090f5d 0x254c36d85150382 0xcec54c80f303ee 0xf3c3cb89a5067a)))) (q (q (q (w 0x1ae417e848d120a 0x14f40c940f38e56 0x17cc1ac871907b6 0x2fc0ab80290bf6) (w 0x25bc168840f01e6 0x155c0c987028053 0xe5c1cd873b017e 0xa401940bf92de)) (q (w 0x5a014c96f017e 0xbbc69940bf8302 0x160400b40f38e76 0x60604681ba82af) (w 0x1cea0ddc359002d 0x26c39d41d78756 0x1cec4a0895683c7 0x7de207805380a6))) (q (q (w 0x8640a383270099 0x1b4475816d011e 0x1464003404d8192 0x260c0fb423583ee) (w 0x13440f4235846a 0x5c54982ff0302 0xa24547809b001a 0x60604d826c809b)) (q (w 0xfe41fd80c90535 0x6c404d81030b8e 0x60440f822b0732 0x134547817102b6) (w 0x216c39d840f0512 0x562026c1f7003e 0x594126409b8916 0xc1405182908193))))))) (q (q (q (q (q (q (w 0x34c40f40a386be 0xc6402440e581ca 0xaac40f806d0aaa 0x7b439d83970512) (w 0x39ec0ea84df1352 0x277a0acc39f081e 0x2aec1c5816d14e2 0x564044807f0282)) (q (w 0x1b42b389a903da 0x137c07282ab103e 0x39ec144839703aa 0x39639d839f081e) (w 0x50440f806d0091 0x12540f682a3052e 0xa241cb83190916 0x1cec072800d073e))) (q (q (w 0xbea006c40f1cf6 0x1cec1cf8e53009a 0x36006840f1cf6 0xca024c49d1969) (w 0xc642b4804d846a 0xd32006c00d0e76 0x3960fb801f046a 0x1cec00f855d03ed)) (q (w 0x5a0b2c64b02b3 0x34c39d41818afe 0x14602880b481a7 0x7da04cc0990e75) (w 0x5c40fb40b582b6 0x5c618289d082b7 0x94a090c20d0241 0xd9c39b41b18c66)))) (q (q (q (w 0x8ae3058e9e83db 0x18fa123c5e906f9 0x14cc34b424d8a66 0x94e18982e284a3) (w 0x57a118c2f10461 0x1be44d7415f8a62 0x9a63938a6884af 0xa3a136c361056d)) (q (w 0xd9c0ec426f8c1a 0x926299824883b3 0x43205bc3b9016d 0x16d409f410d8e56) (w 0x9ce03c865e827f 0x1a6200cc5130031 0x7c0494281807a 0xa2636580168127))) (q (q (w 0x5a145c6c9002d 0x1bcc00b428f8de2 0xa5e2f980168523 0x5a14dc3fd002d) (w 0x196c00b429f8e2e 0xabe33180168557 0x5a15bc3f3002d 0x181400b42c187da)) (q (w 0xb462c58016858f 0x5a170c587002d 0x100c00b42e3880a 0xbc61fa801685cf) (w 0x5a17bc3f7002d 0x180c00b42fb87fe 0xbfe2c2801685fb 0x5a180c71f002d))))) (q (q (q (q (w 0x1c7400b43258e36 0x5e38c8016864f 0x163a19bc7050b21 0x1c14206433b8e0a) (w 0x50e0a1873a867b 0x1cea0a9c1530e75 0x51c39d41418282 0x1c6038873a828f)) (q (w 0x1cea068c0d10e75 0x6cc39d41ad835a 0x5860b0873a8367 0x1cea0b4c1690e75) (w 0x1b439d40d781ae 0x1a6034873a80db 0x1cea0d1c1a30e75 0x5b439d41a18342))) (q (q (w 0xd16157832482db 0x2a2132ca9d04c9 0x35c09d40a980d2 0x2ec1c7413b80aa) (w 0x50c15140bb8d5e 0xcee0c6833a8547 0x79412981470725 0x1224019425383c6)) (q (w 0x7440e781b086a7 0xc4032824505b2 0x12e4405804f18f6 0x90c1a9890d007a) (w 0xae40da40318632 0x16bc625867b03e2 0x32ac0d885ff0e06 0x15942a98b75195a)))) (q (q (q (w 0x244401880530486 0x13e2d786268063 0x39620d8c5af15b9 0x8740a741b5819a) (w 0x10ca0e7c16d0272 0x34d20f8c371035e 0x97438142b99952 0x9762b285531942)) (q (w 0xde0e0833b006d 0x14d42388dbf08ed 0x165463780ff140e 0x33142d78033110e) (w 0x68c33a842e8383 0x29fc030808f08ea 0x32042fe80cb01d6 0x18242d780ff140e))) (q (q (w 0x63c0c1842e80c3 0xc8c047898d0a1a 0x18411e841105de 0x17bc1a585ed0c12) (w 0x1fa440485190382 0xb6c21d8439090e 0x16bc019843d0926 0x22030ccc50bca)) (q (w 0x26030866b019a 0x18633580cd0025 0x2433580cd0021 0x11e2004c24500c2) (w 0x23a013c471004e 0x32e0c180618366 0x22075c1a30859 0x6c404740099952)))))) (q (q (q (q (q (w 0xc9417b8a5305e2 0x6ec14b897d01ff 0x129c33c41838012 0xa441478329097a) (w 0xbdc2db832506ba 0x6ec14b8a531466 0xa3c194835c8383 0x8f614b86a30522)) (q (w 0x25bc42d87c51135 0x1f3465a86310d7e 0xb6e253803309f6 0xdb41b5835f19b2) (w 0x63c124433b8932 0xb7c52982db06a7 0x12640db843305de 0xb6e19d81ab01f2))) (q (q (w 0xcee26285af08f5 0xc9a1abccd901f1 0x294a1acc289056e 0x6ac21982df06a6) (w 0x31720d5c1bd19b2 0xabc18043218642 0x16840c786c486a7 0x17a414b8017064a)) (q (w 0x184426289ee86c3 0xbdc178808e86e7 0x1d60db807486fb 0xe1644d800111d1) (w 0x1864253803304b5 0xe2666c842e870f 0xe4e1b582ef00e9 0x129c019863104b5)))) (q (q (q (w 0xa5c0e0881284b7 0x7a466c80f905b6 0x16bc340826104b6 0x129c01984c506e6) (w 0x6aa07cc601070e 0x47419c41c186da 0x1f443ed89a50ee6 0x36740f58eb7044a)) (q (w 0x216c4b7828511d2 0xcc27d811d8c56 0x7a61b6835f01f2 0x7a46d98a31107d) (w 0xdcc07c835f06da 0x18041e68499070e 0x96e019889a83d3 0xcc0ee81ab0239))) (q (q (w 0x98403a411d81f2 0x7a412d83cd023a 0xd5c07d838706e6 0x1d61c3837301f2) (w 0xbcc21282db06f9 0xe1c03a860b0d02 0x19b203ac601098a 0x5a07cc5a306a6)) (q (w 0xc0207dc1570516 0x5433784c706fa 0xadc089411d837a 0x14a4180818b0642) (w 0x55c14585030a1a 0xc82089c0110652 0x14cc04f830106fa 0x10e423884750b3e))))) (q (q (q (q (w 0xca400980110d02 0x129c318860b0ede 0x129c65a4011898a 0x3e41c4418b8066) (w 0x1444428407580ea 0x58e72b860102c6 0x3e633682f101f1 0x3d206dc16301b5)) (q (w 0xbc44d589450c02 0x14cc07c84c506fa 0x2a24016895281eb 0x10bc1b383970c02) (w 0x47417f80f50862 0x1d407c80db0a66 0x184433b85f50022 0xc92016c5af0082))) (q (q (w 0x14a03ac28905ce 0x243206dc6011512 0x36a014c8e50052 0x252016c02d0bea) (w 0x54287852d168e 0x99417f83011476 0x1adc01984c51136 0x14cc300802681eb)) (q (w 0x1a04253804101ea 0xd8444d40f5898a 0x32207ac03301ea 0x18ac019896f03d6) (w 0xcec2208c990236 0x167c17f808f013e 0x119400b82230576 0x186c30e8033052e)))) (q (q (q (w 0x27e2628681059a 0x3d404f85fb01b5 0xbfc180409f8c3a 0x27c1798a5306fa) (w 0x13140c5802d0d02 0x13ec01989610022 0xa4414781128023 0x129c00880fb0d4a)) (q (w 0x4430c818a8023 0x7c0fb401189f6 0x222204fc31f005b 0x91c0d440318062) (w 0x32602f836f028a 0x226c2fe847d0021 0x129c65a861906e6 0x255c27d8dbd12de))) (q (q (w 0x1a4a06dc0330c02 0x1c1c2e140f58066 0x9cc47483851c5e 0x3d4288896104a2) (w 0x36c42d81c111a2 0xdcc44d860112ae 0x36f44b780110d66 0x129c27d8cb50c32)) (q (w 0x18040ad40db8066 0x13ec6de80db1222 0x13c06dc0330022 0x3d42ff812c81eb) (w 0x19fc15e830081eb 0x25840ab8249055e 0xcc28e851110b6 0x2ee401340f9898a)))))))) (q (q (q (q (q (q (q (w 0x2c3c19f88fe804f 0x56c488835711a2 0x188c31282ab070a 0xcc44d85bd0ca6) (w 0x56c07c86d88227 0x258207cc4df0b7a 0x294c21a86d90a22 0x17dc35a81130cfe)) (q (w 0x23a2089c03309be 0x93c4b0822504a2 0x28c4022851110b6 0x1ce43eb80830db2) (w 0x3e448881130efe 0x7ac26285f70d6a 0x11601986111136 0x1f7433f865304e9))) (q (q (w 0x44c21a877914a6 0x9dc0ab80148107 0x3e6488816b02b6 0x11422f80410106) (w 0x13142de80330c22 0xcc07c404589be 0x3e406c808281f3 0x114013845f0082)) (q (w 0x131407a85bd01b6 0x1ad44d884df025a 0x255a013c0f50bee 0xcc01380458c02) (w 0x3e60b481348107 0x19fc29e8337053d 0x2582089c0db002a 0x32403c885b0a2e)))) (q (q (q (w 0x2584011885a80f3 0x1b5c03c859503a6 0x2c404e40c98d66 0x1e4474831d0e96) (w 0x1acc39386d70192 0x56c2fb85fd1136 0x75c197407992de 0x1e603c857a813b)) (q (w 0x27647f83070139 0x1e4058ccc502b5 0xc240fc832e80f3 0x258408686008193) (w 0x103c0b2885b02ee 0x23442fe889b0bee 0x1e4058896f0daa 0x1e6393815b0d66))) (q (q (w 0x207c18a81430bb5 0x1a403683e904fa 0x2f46d8406d8142 0xc8a058c30d0466) (w 0x6ec19240bd866a 0xc441d1881e823b 0x1c945904135861e 0x21b402a8961041e)) (q (w 0x29fc2da8367023a 0x207c06b86ad0d4e 0x18b44ab830f0622 0xbd202ac62d026a) (w 0x4e206bc0f102f2 0x19c253849d1252 0x59413d800680cf 0x4e63008052826b))))) (q (q (q (q (w 0x143c0744163803e 0x2f7c291817e82d3 0x23fa0bcc6b70d72 0x5e436b417f8606) (w 0x103c00f80530e56 0x62e155862882f3 0xba40b4817902b1 0x4d41858309060a)) (q (w 0x464207801f00a6 0xc2c62b41358d5a 0x5a6028835082b3 0xcb426880e902b1) (w 0x146428a805312c2 0x6b451c40e98a1e 0x3a4600412b8256 0x142c04e40e9881e))) (q (q (w 0xd8c1b788e91136 0x56204ec72b01d2 0x472074c6ab18d2 0xa5c0dd837d047a) (w 0x5e60de801482b3 0x6a60f18141071d 0x2520d5c05b12dd 0x25ba0e0c19b01ce)) (q (w 0x1fa410483311242 0x215c1b783090616 0x74e20781c1026a 0xc140e98029112d) (w 0x4fa0e9c1ab081e 0x4fe0d6808f05ce 0x22c0c3823b0d11 0x2484242408b86c6)))) (q (q (q (w 0xb9c1aa41dd92de 0x225c0ee802883d3 0xa60d5840f0382 0x6ae4b789210655) (w 0x6aa095c12b030d 0x7040e9802906de 0x4bc04a4029881e 0xd6a014c40f0052)) (q (w 0x186400b832505ee 0x10b40f7866c812b 0x99c1a741878856 0x7060fe81a30366) (w 0x28e15b82890145 0x5062ed8141011d 0xc04192828b0311 0x40dd41899526))) (q (q (w 0xbdc52941d38ca6 0x7760d7842d0866 0x1b720f5c36d19b2 0xbdc1be836d14a6) (w 0x74c116830110ae 0x14f405188e50306 0x1c0c0c9855312a6 0xa4486897d0772)) (q (w 0x58454541ef92de 0xa448683b904aa 0x8b444b416192de 0x66c6c588571b8e) (w 0xa448681370306 0x7de0b088e512de 0x225c1b6822d10ad 0x60c1848dc70356)))))) (q (q (q (q (q (w 0x25bc014890d026e 0x5860fb816111ca 0x24340c185d903dd 0x1fa20d5c96f0052) (w 0xdac0e68a150616 0x7dc0b081ab112e 0x25bc1dc81370a32 0x25bc0198029121a)) (q (w 0x4de15c81b48053 0x4dc3758ca90e05 0x586155867a826f 0x6ae06380191791) (w 0x64a05fcca9017d 0x94a09bc137048a 0x4bc11a41938626 0x4dc48680290066))) (q (q (w 0x4be130842e8053 0xafa014c02912dd 0x15b4131806703ca 0x1a40b681470286) (w 0x4de68585d480cf 0x9220a3c1af06e2 0x38340ac41b585fe 0xd120e6c5af0362)) (q (w 0x23a0f7ca9305f6 0xc6c15786890152 0x5406d82ff0432 0x2a613b8533098a) (w 0x36c05c82ab0635 0x5417f81810566 0x4e200ac533098a 0x2e60548029004e)))) (q (q (q (w 0x279a09cc34d10b5 0x1adc484852702ae 0x36740dd85af1462 0x18042fe80530a3a) (w 0x60605c88490052 0x2e40c081630271 0x20fc30080c082c7 0x166a05cc0b902c6)) (q (w 0x2240da40c18a3a 0xa3c15580fa8113 0x58e171808e81f7 0x7635b86b90039) (w 0x606144823303d1 0x4e412182770029 0xec05c8053003e 0x14c0138028802b))) (q (q (w 0x39c1624015802a 0x180400a40278132 0x9c04c82a8802b 0x2e61b381c0804f) (w 0x49406380350125 0x24e65f80a2806b 0x9340ab8a8912c1 0xbf409640e786fa)) (q (w 0xbfc18086530002 0x255c073842f04ce 0x6f42fe86010142 0x6014889b002a) (w 0xa5c14782fd0649 0x6000813881cf 0x40dac0830051 0x6f615b87cc8003))))) (q (q (q (q (w 0x6f40c383670f99 0x10ba0c3c0150142 0x9840dec1b70142 0x540c38845056e) (w 0xc3c3a240018002 0x61e08381ed047e 0x2051ccd90145 0x97a000c0290106)) (q (w 0x99c0de41c18a1e 0x4720f4c2b705fe 0x33c44b0411d852e 0x55e47486b902ae) (w 0x17f41be81c10db1 0x74c18041c18d72 0x5447481570382 0x444d80290bfa))) (q (q (w 0x70600a81e902af 0x32d4518855912ad 0x7041ac8291051e 0x55c04988d1024a) (w 0x226c01485fd002a 0x601480830002 0x406cc0db01b1 0x2442000c033002a)) (q (w 0x375c0144015846a 0x226c48880530002 0x494395880082af 0x706000802911a2) (w 0xa42fe8a6d11d1 0x378a0f4c0010e56 0x7a41828363080e 0x442d81c101c2)))) (q (q (q (w 0x38644d891102ae 0x4014872b1c89 0x38644d80e11222 0x4ce2fe85190265) (w 0x4cc0abccc500a5 0x7062e287028267 0x4cc0f4cc9312fa 0x4ce07080010052)) (q (w 0xd2a032c065054d 0x16bc71c41ed8376 0x331411a41f78376 0x2e5c02941f98002) (w 0x43958cc50bfa 0x4ce07080290266 0x6ec08e80ed002d 0x7f6170832081db))) (q (q (w 0x3202107c1e9117d 0x1c0c70c8633048a 0x22244be82350706 0x86426f811e8433) (w 0x38609980e10002 0x8d2099c1771211 0x216c48880010542 0xc744b0421981c2)) (q (w 0x2e6442d872b0046 0x38400080290432 0x9c00340239222 0x59408c80e10a3e) (w 0x7c0298001026a 0x23a003c9110046 0x19200fc1ad0342 0xa8a003c00712fa))))))) (q (q (w 0x4344b04023862a 0x9e4688b9902ee 0x82415a812b1445 0x1844136809d0082) (w 0x12c18284f100be 0x14c25488e90512 0x2444013836f0336 0x3840148001000e)) (w 0x83 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15301853280),(1,869298094457823392),(3,125357211500588),(4,139101173964902),(5,32644797613770723289374765),(6,4362575925),(8,15905833056),(9,128657491853475),(10,1135023667216285793),(11,1126035162746568830),(12,12581071318170431037465),(13,98966247776308),(14,864775249081139240),(15,11678261401),(16,623968025049787077744512114733),(17,1058449279075639340),(19,623979814880762219741427015745),(20,1867876),(22,14227611673),(24,864783494277496885),(25,2072672),(26,26297272793359132100304921),(27,8043748807163761180769),(28,1031441424803741792),(29,12885688384),(30,15638241382),(31,8781713156154376716425),(32,9298185950425773187198),(33,56630754861097),(34,16912220244),(35,14227767348),(36,138554170360017),(38,139102449467457),(39,130857722232928),(40,125908376952985),(41,14228652116),(42,9298028308493279297638),(44,129757741449312),(45,16980025388),(48,106114550341790),(49,8377244302933504334685852137906231),(50,16980590636),(51,41874982203582802697944337751825195052),(52,9731940396),(53,6789194545578533240928),(54,9298285019171879231532),(55,16980091067),(56,13758472236),(57,7969822190145161552008),(58,1126030761008685182),(59,64382421166437909583265888),(60,15301861441),(61,999917877485314144),(62,1062975420101042345),(64,6752323574879898247233),(65,6778781741),(66,100062068416566),(67,12080382004),(68,87421443096672),(69,609121814363096482030036344934),(70,102816082649132),(71,11678236816),(73,869295345544183852),(74,619044377325411591655263289441),(75,9334908288592877338794),(76,12685058092),(77,1044961022799683789),(79,116558434132033),(80,12953559084),(81,106115154485374),(82,7121285486197787639852),(83,1139539913912131797),(84,84121096028204),(86,106114751537196),(87,1044961021927006371),(88,470474041341877438548746248344),(89,1139516820878991404),(90,116556755902524),(91,9335083931726855446630),(92,869298094457692204),(93,5071211535724450982639746474795186),(94,1031442523510480998),(95,1139516819939467390),(96,454910295165706265),(97,131403116503085),(98,12544182333624115470341),(100,846776247090700436),(101,122608499933345),(102,2072781),(104,12147925139),(105,14295408787),(106,1031423831812808851),(107,69218567207305833075482668),(108,12953395296),(109,1941600),(110,8449455562006669238405),(111,70377267855463),(112,125357211844734),(113,9224403478279714316390),(114,1139527266038120513),(115,129205367980134),(116,1135034664815599795),(117,869299194305118367),(118,9224480040019309674593),(120,125905155432492),(121,106115489931417),(122,835680),(123,7121289985950198472800),(124,7969844721337907749014),(125,129207045701728),(126,16980484140),(127,9224480053217945698406),(128,15906480172),(133,125908376952995),(135,1135012671696379949),(136,117110941868213),(137,534854782177339480377031639136),(138,139100503080984),(139,9224480048271284723875),(141,15906725932),(142,137451705188454),(143,11274977320),(144,129757741392005),(145,6913040472),(146,974901),(147,8523620439),(148,106115154387097),(150,1917024),(151,869299194304921644),(153,58034675030105938066931765),(154,12013019161),(155,959367887042379929),(156,10201333784),(157,972878685320454277),(158,15973785805),(159,455617249381033367099914829926),(160,75564985015906321535713424),(161,12550627475),(162,959366237774938265),(163,117110941753497),(164,75564985015906321267056784),(165,9076816018191502762167),(166,103366375415961),(168,8707709976289287110700),(169,10805797005),(170,120409476784311),(171,16980115540),(172,8560208090637752320102),(173,125358553686081),(174,93091014735465544235196441),(175,1044961021927006361),(176,1062978720246399102),(177,860288145819828350),(178,4362510361),(179,8412526036265064235053),(180,9298118372789245182055),(181,138552693751960),(182,846764701211852940),(183,1139548158973976620),(184,855784546662424678),(185,14227865684),(186,15369789542),(187,7932964735742563369013),(188,8191327260608715497568),(189,8707709976289286914092),(190,76472897005352040682397798),(191,1135009372893093951),(192,6789226075725204103294),(193,16980123750),(194,1135006066237988909),(195,4989950664784203804821703183507559),(196,8781505965829687066721),(197,9224435015574619504766),(200,12953559227),(201,137451504164908),(202,116558433886297),(203,8707709972990349377580),(204,1053944579064422445),(205,12147957909),(206,139103925960768),(207,837765199679471661),(209,12953329823),(210,74357719601438150637248614),(211,14295408773),(212,9224227823600260079660),(213,391859900516835353),(215,12953329817),(216,130853696053350),(217,12953329809),(218,15301607469),(219,12953329760),(221,16040050790),(222,869299193499090988),(223,106115086327859),(224,1139548157564649536),(225,1135024766056390753),(226,8523620437),(227,986406529854079072),(228,1044943978020331622),(229,8523620440),(230,1071962825998450790),(231,21559691732340915120475669909812479067969406730284),(232,6641584561993418833965),(233,131400095686697),(234,138552693424193),(235,12685107381),(236,869298094457692256),(237,8412471993069535789101),(238,869298094524801150),(240,106114751733804),(241,12685107244),(242,102815814148140),(243,8449433037409784758374),(244,1139516270988738624),(245,106115020038270),(246,124259243376742),(247,135252481007742),(248,869298093988061337),(249,9334917291942633218112),(251,139101979263078),(252,1139536062130929729),(254,70730388663698764137169022),(255,125905155678252),(257,53330676473881),(258,8449401512213265580076),(259,125905424130092),(263,1139516267297243188),(264,125906229436460),(265,9224218816401341014060),(267,8670825501939333521452),(269,131403116462125),(270,1026919682362613907),(271,56826413396897592673140780),(272,9224241334949502181530),(275,6287906010875685696251216376569860),(277,15369609380),(278,463917494554664985),(280,15973294225),(282,116560312934465),(283,100616656707686),(284,100616522457190),(286,9261337509270549151846),(288,819750800901554279),(290,2072795),(291,828758550046113894),(293,9335160512713541959782),(299,1108009767845453971),(300,106115557187628),(302,1139527816331034676),(304,12953460780),(307,106114751643692),(308,4685765761137155350569),(310,9076622342514053021798),(311,8449424030210529992807),(312,465521676315952694070445441068),(316,9334921800491069677612),(320,8671001141774575272038),(321,125909316288644),(322,15906586668),(323,8449455562006669197356),(324,16577388670),(325,16577650814),(326,1139456889307177005),(328,16846119038),(329,69825498644533),(331,16576921702),(332,8560320677880999845932),(333,105015911309438),(334,1135006066506440749),(338,125907236102188),(341,16040943742),(342,576530578204827736),(344,56826413392393993112879148),(345,1679456),(347,106115691372670),(348,139104060399809),(352,106115691405438),(353,574459795531526292528778248295),(355,131403384602726),(359,125908376404012),(360,122609976205438),(361,7822104091027837820969),(362,562187348295793579882683085095202246246438),(363,125906228920364),(364,70730204146705235390537773),(368,122610245099646),(370,869295345544364076),(373,1031443075212386440),(379,106115691176062),(381,105015911243902),(382,131407411134566),(384,130856783429758),(395,8560081976655388745767),(397,1071986467646193708),(400,1053962173263904920),(403,1126035161672564862),(404,128657491853511),(414,7047494005754975993983),(416,109413689352324),(417,69217792390006044389163048),(419,15772442726),(420,619044377325407096303517343892),(430,9076870068534930620518),(443,139104999669869),(444,1139516818798403608),(445,1031424932129742981),(446,106115691053182),(447,105563317854232),(450,1135007172930682983),(453,855787295844155546),(456,69825498619959),(457,106115020169312),(458,16846201019),(462,125908511531156),(467,8523677793),(468,64878166155289),(479,139105066483736),(484,1031427680908894356),(488,1139539363216654420),(491,56631627546677),(494,11437512782895235981337),(500,106115691405456),(517,57181114638361),(523,8449568161893159420006),(540,108312768168068),(541,109412279795844),(542,116009349562500),(547,102266795630643),(561,14430036070),(562,9076870068534930358374),(577,427414925790639929054189556803552567246871),(578,846777347407552660),(579,112710814679172),(580,454916894383054889),(582,70375656841257),(583,824258248618221716),(584,120407396073604),(585,129203489095812),(594,1062975417483559014),(596,53332018733111),(598,16980599013),(605,70124449807171929561407590),(610,1712224),(611,14026940512),(613,70375657218136),(615,1531273906991308820),(622,28682973269609710580377168462815193327465792667654),(624,125909249368197),(625,129757741752422),(627,4787223139859364134121441946148884),(630,1387164214527172653),(637,1794144),(639,1139539362880618520),(659,14564384864),(663,119311307055200),(665,14563876960),(700,100067035111527),(713,7121298997547969486944),(714,69825498636343),(716,57180309331993),(717,55531243216937),(718,93393873420218248523849798),(720,14966988896),(725,954846692477157473),(727,1908838),(730,16577388646),(732,824251651548455014),(733,139103590522982),(744,117108861190276),(748,69825901297705),(756,15637749862),(757,128108473950310),(759,16577650790),(760,531481386583138329),(768,1744992),(777,138548666687585),(778,8560320698775345209508),(812,972895731106103398),(816,125908511146086),(818,125908376911974),(836,95668116070537),(870,1071984266945257574),(871,8560081976655523119249),(918,15237582615918338859061),(933,8523620377),(939,129757741351014),(946,609136625364764877852272533606),(968,3383611),(984,74355690229874573739974759),(987,9335119974269178806296),(993,9224389968582357172326),(998,12617957430),(1004,1053962173800874068),(1021,864780198695960640),(1024,70376663851049),(1034,15772344422),(1037,8449577159745693040742),(1039,138549337931908),(1049,1071984269831364710),(1074,74357387276285060783947878),(1075,531480287876816921),(1127,56630754844713),(1134,7084396500551558438976),(1152,1396149973036736550),(1162,1396149973036736534),(1163,1130522268021588116),(1168,16980091061),(1169,1112493574183149722),(1185,531481387388444697),(1194,6789226070776260657254),(1210,139103590588518),(1214,16980598910),(1220,70376663867493),(1221,828762947690086502),(1223,1139548160517480629),(1228,70377267830825),(1230,968391030155190374),(1234,3383607),(1237,792721505616273548),(1243,138550613131413),(1244,3514709),(1245,11363649245956488470569),(1250,11363649245956354228269),(1254,1031433178601300070),(1277,6752301057431114416230),(1280,9334921795542730481824),(1287,97318120980524),(1288,869298094323474579),(1289,846777897163366547),(1292,65289853400915678338359429),(1299,1031427681110368419),(1302,106114751733918),(1303,1062978720045375657),(1304,64878166056985),(1315,8560262116790984835204),(1321,12953460894),(1323,129208187396292),(1327,38688024583650033143226409),(1341,12953501750),(1343,106115691372688),(1344,8560118009301034098824),(1353,16845856894),(1354,846779546632364180),(1356,70376663818325),(1358,11879653534),(1360,7121298999747529744544),(1367,1062977070777671843),(1371,1062977070778040533),(1372,70124745022643749386526856),(1374,828755251108757640),(1379,32644797613770723155132457),(1381,1135008823070081064),(1387,972894631594500229),(1395,1130522268021661844),(1410,89464311135655545251635236),(1418,119859250946199),(1421,9076653869361651851427),(1422,869298094525046944),(1424,8590647381),(1425,1531332181107580948),(1431,15906676780),(1439,8449478083853298319529),(1446,1794261),(1452,1044954974814601392),(1456,7932901677101242024083),(1463,11400524734550818103316),(1491,1135009372758876221),(1583,1053962173263806516),(1593,107598382910851810972770345),(1597,139103792046268),(1600,1053962173263708200),(1604,64878098972713),(1608,869298094457921684),(1615,11363577188362718978073),(1620,16980123837),(1624,96718751479049958346686489),(1626,138554170360012),(1631,106115557138476),(1634,2072789),(1644,12953559221),(1669,14295441557),(1680,1112507869512106132),(1716,16845996219),(1737,1031425481550143621),(1749,9076626847213796245663),(1758,15906676954),(1770,1062975420436258964),(1779,16912924791),(1787,129757741858980),(1788,130857722839185),(1790,576525630268178473),(1792,9334881263696175505462),(1794,576525630469578837),(1804,139104999809212),(1815,8590778469),(1833,1917141),(1839,139103590695076),(1897,572022030842208341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5a40a28247003d 0x9c020836f00be 0x244439580e10052 0x1740b1401f8002) (w 0x38bc144826d02e2 0x80c4748acb0302 0x216c0b2813511a2 0xa4488872b003e)) (q (w 0x7e07082430002 0x2a643ec402783f2 0x121c24986b90ba2 0x284c70082090922) (w 0xdbc24280c90662 0x1cac01389210336 0x10600f80e10002 0x23b422f859d09d9))) (q (q (w 0x63c04782fb0392 0x8c400b89090ae6 0xa5c0dd811d02ee 0x744be86110246) (w 0x2af200ec5190486 0x12e117830f1b56 0x7c070801d0001 0xa40038041117e)) (q (w 0x7cc00f8cc500a6 0x7600f80e10082 0x1c0c12286330641 0x106490897d1c32) (w 0x9e00e801f004e 0x242400b881503f9 0x2dbc14b81bb03ee 0x147c4be815d0246)))) (q (q (q (w 0x58a00bc849018e 0x6ec08e823100ea 0x25f400b88d70246 0xa40ab88490a3e) (w 0x9c00f800701c2 0x9c1078001003a 0x2ae41614007803e 0x761848438802f)) (q (w 0xbbc30880170861 0xdc4094801f835e 0x61a013c00700be 0x1762188a5305be) (w 0xa3408f8377158d 0xa40df81230a32 0x1c654897d0002 0x27628c812280eb))) (q (q (w 0x32a403a825d008e 0x11e00380290002 0x2c144dd829518e5 0xb543b687790fa2) (w 0x2584112828b09a2 0x1454042889b12ae 0x6fc091850f0a32 0x23442fb85a903ea)) (q (w 0x1c0008029008e 0xadc1b3805c808f 0x9c0d780470512 0x32a42164027800e) (w 0xdf45298df8808f 0x7ac003405d85ee 0x32c1934027804e 0xb040c881ef085e))))) (q (q (q (q (w 0xddc00540759526 0x21404e828c810b 0x32a44be81150f9a 0x21635a85f70752) (w 0x4042801b0245 0x6e0038029004e 0x6240a0827f0435 0x1a8449181b3071a)) (q (w 0x2a4c0c88075085e 0xea442d40758582 0x1d2042c6b50bee 0x6c042407585de) (w 0x6e01380010052 0x10ac042c1b306f9 0x32041b582ef1402 0x18cc1dc8e19048a))) (q (q (w 0xb4a04ec97d131e 0x18cc04e886709fe 0xa435a897d131e 0x6c01380070002) (w 0x10ac0428432813b 0x3aa064ccd9010b 0x3241768a2d06fa 0x1c44d8cd906d6)) (q (w 0x6e04e801b0193 0x1ad4065c86710b5 0xa4013809d0036 0x68c023401b8002) (w 0x60c003402786fa 0xa5c07f40478036 0x2b9c08e409d8376 0xe5c079889a81c3)))) (q (q (q (w 0x734177889a81d7 0x1c00d80ff8376 0x102c42d410d808e 0xbdc07081588233) (w 0x7342988a5305e6 0x255c68581bb0b5e 0x408680cb0912 0x494014801b000e)) (q (w 0x68c03040cb808e 0x32c02388d080c3 0x219a023c00703d6 0xb444b040cb9bce) (w 0xbdc43383010d6e 0x6ec0c181cd14a6 0x4086804710b6 0x6c00381830052))) (q (q (w 0x5b42a18b148037 0x76c012802b0262 0xcac54a83310612 0xdb466c81af0336) (w 0x3204155805c804b 0x98406682b9085e 0x6bc00d80a101fa 0xa2015c007017e)) (q (w 0xac023c1950246 0xae00381830002 0x1f3421781d300b9 0x6bc05080fd04c2) (w 0x176003801b0166 0xdf41338069039d 0x1c05082c105ee 0x17401540b38036)))))) (q (q (q (q (q (w 0x11e000804700bb 0x214056802704cd 0x33462f40278142 0x2b406083d0815b) (w 0xadc0738245022a 0x174023802706ea 0x1c014802b0486 0x7840f840278036)) (q (w 0x28405c402b8142 0xac2cd889a808f 0x89c1be405d8a32 0xf5c46840ad879a) (w 0x3044ab851901fe 0x255c468805d10b6 0x1c0008029004e 0x25f40b740278036))) (q (q (w 0x2ca02ec01b000e 0x9842178b4d050a 0x342c01581af0142 0xae003801b004e) (w 0xa5c1a382fd08c9 0x23442fb81188167 0xac000802901fe 0x219c003802700ba)) (q (w 0x494000802b10b6 0xa4013805d11a2 0xae00d805a804f 0x32202dc2b71635) (w 0x77202ec0270056 0xac42d836d197e 0x2fe003801b004e 0x23a2060c3330195)))) (q (q (q (w 0x17405f80c10126 0x401480270056 0x212000c01b000e 0xe2a003c0a104c2) (w 0xb84193401b82a6 0x132a013c28b0522 0xcc39280290a32 0x1e448881570002)) (q (w 0x17dc769402b8002 0x32a458e405d8d66 0x6bc09483671136 0x17dc1d38000810b) (w 0x14ec24140938052 0x26943c889150702 0x18bc1e686e30e5a 0x2c2c988ff0ef2))) (q (q (w 0xbbc1b88191138a 0x24ac44d80f301d6 0x6fc53d80930066 0xa42d4802b010a) (w 0x1654099400b8002 0x41c25d402b8002 0x17c025816712aa 0xda42da85e90b72)) (q (w 0x1e4444802b11ae 0xe44000402b8002 0x12c09b89568097 0x2453d889b06e2) (w 0x401581af010a 0xdc4035402b8016 0xcc488889b05de 0x403c800b0056))))) (q (q (q (q (w 0x2c40308aa08017 0x11651880448057 0x24c09c80330bee 0x2c00086b30052) (w 0x2163a5837e80d7 0x2430940938002 0x1ac00580010126 0x2662005c06b01ea)) (q (w 0xa4035c0010e4a 0xde5a680368163 0x2e00580b10369 0x231a058ca310271) (w 0x1c9412e85f71c0a 0x22fc65480330306 0x1acc014807911a2 0xaa005c00b0002))) (q (q (w 0x2004444402b86ca 0x24441bf892111ba 0x1c9435980290016 0x9205fc00100f2) (w 0x2c05f8cd901e6 0x263c12287b6804b 0x9442d83bf1c32 0x1d2c00580bf19b2)) (q (w 0x2e01480830002 0x96000837910b5 0x235c02f82ad13f5 0x20e00087250052) (w 0x9e402f8611002d 0xdc409488e90012 0x5e00580010106 0x5c049874b0049)))) (q (q (q (w 0x40ad8a0f0a32 0x2200bc04b0016 0xa4000888900ba 0x40ad80171136) (w 0x14c4c48008802f 0x1acc014801712ae 0xc6a004c0010e4a 0x63c2d0833d0596)) (q (w 0x207a00bc00b0002 0x1b2012c0d3034e 0x40c03b404b9ad2 0xfa4097405d819e) (w 0x1e401d406d8142 0x226a041c00100ef 0x403b80330726 0x18440e38b5880ef))) (q (q (w 0x6ac4b08527098a 0xc09c87cd0066 0xcc130889b01ee 0x2c0508077010e) (w 0x18040ad803b036e 0x1c402540038002 0x435980b08097 0xe01480030bfa)) (q (w 0x36c00b853300f5 0x2c13081bd008e 0x26ac03640178006 0xcc00b82610096) (w 0x20c0db800b0006 0x22001c60102e6 0x146439284df1bfa 0x435980290006))))))) (q (q (q (q (q (q (w 0xa40358002802f 0x260048002808f 0x1ae00180370001 0x2403581471125) (w 0x1f3400080030b2a 0x216c00580470142 0x2e442840098306 0x2400580a1002e)) (q (w 0x262c10e8270808f 0x5b45a68b15029e 0xfbc53f83f100d2 0x29417282610852) (w 0x6bc1b381291a16 0x11c42d800b0142 0x37a004c1830012 0xa42fb80030e4a))) (q (q (w 0x5ea004c0090002 0xfa4047808d0036 0x2840d181b304ce 0x243a580028017) (w 0x1e448840038002 0x14c66280030002 0x6c2000c0170006 0x26c0dd815905e6)) (q (w 0xe0008175007a 0x206a004c2d70001 0xe200bc03d015e 0x258200dc0010e96) (w 0x23a43008595006e 0x201bc0030053 0x23a42ca8961002e 0x32c40318796802f)))) (q (q (q (w 0x1f0c6b4810f11fe 0x4d42ca89610bde 0x115c48883d90e4e 0x82c0ba85eb0b9e) (w 0x129447480db0002 0xe2023c0010416 0x40048047002e 0x1abc26a84168013)) (q (w 0x6ec04d823d06ba 0x414b8175007a 0x244409a8009002f 0x2004c8d1006e) (w 0x1440004037859e 0x401e815e8073 0x24468885b008f 0x146269814a8013))) (q (q (w 0x138c2988a570691 0xf6000803d08a2 0x2031c60f0001 0x1134000406988a2) (w 0x1b6105800080d7 0x203bc63d0001 0x2cbc00040798532 0x20e2d8800080f7)) (q (w 0x2043c5d30001 0x1154000408d8c92 0x29630580008127 0x2057c2010001) (w 0x83400040b1842a 0x2fe0fd80008173 0x2060c5cf0001 0x81400040c98c6e))))) (q (q (q (q (w 0x33659f80008197 0x2067cc7b0001 0x364c00040d3956e 0x386432800081bf) (w 0x2073ca270001 0x28bc00040eb9b7a 0x3de6fb800081e7 0x207ec9750001)) (q (w 0x397c00040ff9baa 0x41e55780008207 0x2086c3950001 0x4f40004119854a) (w 0x47e0908000823b 0x2090c2eb0001 0x198400041238eae 0x4ae3328000824b))) (q (q (w 0x2097c1750001 0x16ec0004131939a 0x4de1bd80008267 0x206ec0dd0001) (w 0x1384000413994ae 0x29e0538000827b 0x20a2c1e70001 0x139c00041478502)) (q (w 0x35606a80008297 0x20a7c6150001 0x12b4000415384de 0x56e271800082af) (w 0x20aec24b0001 0x45c000410b8216 0x57e1a48000822f 0x20b1c1ff0001)))) (q (q (q (w 0x844000405980b2 0x5a6143800082cf 0x20b6c2070001 0xe7400040f181e2) (w 0x2de05b800082df 0x2071c0e30001 0xf2400041718686 0x1f603e800082e7)) (q (w 0x204dc09b0001 0x2f400041758456 0x35e06b8000817b 0x2074c0e90001) (w 0x44446840018506 0x6c1bf41118012 0x4441828017008e 0x45a004c00911a2))) (q (q (w 0x184c30040178df2 0x4460b289108037 0xa43a5818306fd 0x27208bc0290066) (w 0x59448880eb0522 0x45c04ec15b10b6 0x53a07ec0fd0012 0x22fa08bc14705b2)) (q (w 0x134c0be815d026a 0x331400d41358642 0x276004809d0037 0x56c04680c90269) (w 0x4542da812f0306 0xc2046c0fd013a 0x5940c1815701c6 0x3f404e8115011a)))))) (q (q (q (q (q (w 0x2582023c047011b 0x276046899d024e 0xd5426382f30225 0x286440f830f0472) (w 0x6e404e852f00ba 0xd9c2da805500fe 0x1560468029133a 0x45a02ec0390119)) (q (w 0x1fe09785af0136 0x226c13488ff00a2 0x2418c805d0062 0xa42da8055006e) (w 0x2b5c2484029825e 0x5e2698257002e 0x146080811b1969 0x5a001c0290005))) (q (q (w 0x4bc02e807f0a62 0x5e18c8297011a 0x5fc52f80391135 0x244417c872b002e) (w 0x234001800911d2 0x742001c0370052 0xc3004017805e 0x4ac00b803c8007)) (q (w 0x16bc04d86cd047a 0xa5c046812f0376 0xdc004831900ba 0xb62001c0290006) (w 0x4ac09980a70aa6 0x17401b80030b5e 0x1d940914003808e 0x17bc09785af08c6)))) (q (q (q (w 0x1c9435985aa8013 0x48404740178006 0x196416481090d12 0x16bc4198463024a) (w 0x70c26b812f0a56 0x2f40044029802e 0x70c01480eb002e 0xa654c80528013)) (q (w 0x33a004c1830011 0x24014402f8b5e 0x2639286b30006 0x562014cb2111c1) (w 0x6ec0e6811d05e6 0x1ac04340378b5e 0xf600480368073 0x39c19880b1103d))) (q (q (w 0x52023ca110336 0x3b202ac03d0006 0x55c14b812f03da 0x5aa02ac00900aa) (w 0x12a4029405d8006 0x1ae01e89110006 0x1ac09781ed0051 0x14c00489110e56)) (q (w 0xba004c003007a 0x2600480551242 0x2d2006c00d0169 0xacc62f4029974e) (w 0x2600480f4805f 0xc2017c4fb005d 0x44027403d801a 0x336402340118376))))) (q (q (q (q (w 0x3440b4404786da 0x3c4043404f8616 0x5c07a40558126 0x692035c037002f) (w 0x1fe2da812f058e 0x52046c13d0681 0x5c008800300d6 0xc0e28956802f)) (q (w 0xde01b806b81ea 0x2342047c05f0289 0x23c01b8003007a 0x4200bc009002e) (w 0x5c0018037002a 0x1ac051805c8023 0x10ea00bc0090022 0x6ec2d7835d0116))) (q (q (w 0x4bc4888081027e 0xd8c03583050b6a 0x123c057808f026e 0x5c0cd848519b2) (w 0x60c008c0110012 0xde0ab8064802f 0xc029851d0525 0x30c092403d8076)) (q (w 0x1bc05d80971066 0xc097830d0536 0x1762d781570b6a 0x136c21e80e103bd) (w 0x234194819902ba 0x8dc098813d0166 0xf403f805d0062 0x4bc2d78133006e)))) (q (q (q (w 0x45400880090b6a 0x5c45f80090022 0xf6001801101ca 0xc2026c04d117d) (w 0x134004808f046a 0xc008803d002e 0x70200bc0110066 0xb4018c92102ae)) (q (w 0x2dc490814d022a 0x2400880170006 0x19c06b80ee8007 0x6a40a0814304ce) (w 0xf9c18682130442 0x187404a400984b2 0x5bc0e58e5301e6 0x42c42d80250a3e))) (q (q (w 0x34c5a680ea8023 0x4603180110d3a 0x216c44d86b51285 0xe2008c0030022) (w 0x5e0b680630202 0x207a008c01112ad 0x9ac36780570292 0x87c1588d690482)) (q (w 0x18c0f0816d002e 0xe4400340258006 0x23a4025802506ea 0x22012c0110322) (w 0x14465a800b021a 0x941f38155042e 0x260c8801109be 0x2e42d874b00e9)))))))) (q (q (q (q (q (q (w 0x216c474822d1135 0x44001800b004b 0x64401540098012 0x17c444d400b87ce) (w 0x1ad4004800b10b6 0x462004c0030022 0x2e06385191646 0x1d2c03c837d004d)) (q (w 0x284005801912c2 0x2e474816d00c6 0x18942bc803f0195 0x14465a8151010e) (w 0x5c42d88d10016 0x28403181e102da 0x1764003400b8006 0x146400583751136))) (q (q (w 0x2402003c0030022 0x18c1e6837d062e 0x8a406284dc8017 0xdf405689010122) (w 0x1e444d28027079a 0x327c3c089b90ef2 0x32d200bc0030156 0x2c01380eb02c2)) (q (w 0x2e177806302ea 0x19ec03e82ab0091 0x2e440f801701d6 0xf74267800b017e) (w 0x25844d289b905de 0xd414987790f02 0x31c2238185193e 0x216c46888e911fe)))) (q (q (q (w 0x1ad403188351256 0xc01280030a32 0x1e0048011000e 0x207c03083110301) (w 0xbbc02d843101be 0x28c42fd889b06ca 0x23441498289056e 0x4435a851910b6)) (q (w 0x10e2003c003000e 0x294083808700aa 0x332004c16700f6 0x26da005c06301d2) (w 0x23a41af8c9101ce 0x216c005889b045a 0x44003800319b2 0x245c690815e800f))) (q (q (w 0x14c468580ff0272 0x2e4ab80a500d2 0xc02f8371003d 0x10c44d4011800e) (w 0x2c28c88e90022 0x226a008c003000e 0x23440088129119e 0xc003800b0a32)) (q (w 0x112003c007008e 0x226c2fd885b0d6a 0x2e003800301b2 0x1cc52382ef1501) (w 0x18c1b8805f0276 0x1c0058533036e 0xd9c07c81d88023 0x194c5298385031a))))) (q (q (q (q (w 0x5e406d867900b2 0x14cc0db84c5014a 0x4400180070016 0x29465480ce800f) (w 0xcc4b04007800e 0x4624680028017 0x5e003811111a1 0x27c01d80070109)) (q (w 0x244200cc0070036 0x52a00dc007198a 0x1c0c0ce83970106 0x5c063815700ee) (w 0x7e003851d117e 0x18c00f81e91221 0x166445f401f800e 0x222448885fb0062))) (q (q (w 0x640018007003e 0x1c00d80531092 0x331400b885a8037 0x5c07281d4802f) (w 0x4e472940178036 0x5a00dc069014a 0x6c00c816b0082 0x740604017800e)) (q (w 0x18c1b7800102e2 0x5c06a815300da 0x1c02940198006 0x6c00a401d8036) (w 0x29402a4015800e 0xea00fc81f00f6 0x4a012c007002a 0x1be437b819700e2)))) (q (q (q (w 0x2d40f28193072e 0x4e00d81630052 0x4c013c0a9002d 0x1ec00a8025003e) (w 0x1c4884013806e 0x7e07d812c802b 0x22454e80db00b1 0x6c0068025802e)) (q (w 0x226c2fd80208057 0x5411a802b0043 0x5c00e801311a2 0x92009c01b0006) (w 0x6c11a829d016a 0x9401088d0804b 0xcc35a8a988043 0x40a012c003003a))) (q (q (w 0x47c00087fb017e 0x2222000c00700ee 0x146445f8001119e 0x1c0098033046a) (w 0x600d801d0006 0xa40f18023005d 0x4013801b001a 0x8400d8015046a)) (q (w 0x7400b8015046a 0xdc006c01b0006 0x19ec16e819e8027 0x67404182ab0316) (w 0x55c03b870300de 0x3c0128725000e 0x3401982350002 0x8600d80630026)))))) (q (q (q (q (w 0x74407b80830339 0x1dc11a80130042 0x14007800d0066 0x600d80070002) (w 0xa002c5fb0005 0x41400b400d8d6a 0x4e288801c801f 0x2d200ec5190039)) (q (w 0x1c087401b8036 0x866448002800f 0xe00b87b10005 0x5a011c137002d) (w 0x123c00b402581ba 0xa60cd8016804f 0x2200bc14d002d 0x260008099009e))) (q (q (w 0x412180290031 0x2c0078b608033 0x840a18013003a 0x940b9889b103e) (w 0x64006830703ae 0x2a007c0010052 0x1cac00f86d90026 0x226c47480050022)) (q (w 0x3400780070036 0x1600a80190012 0x6c1448003103d 0x9c00b80af072e) (w 0xa400a80050046 0x1c0a001c0190002 0x1dc0ab80011242 0x6)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h100 h110 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1595,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,(R u37 Z1880 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z520,Z4066,Z520,Z520⟩,(R u57 Z1251 57),Z2214,(R u110 Z3204 110)⟩,⟨(R u71 Z739 71),Z1470,Z2414,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3921,(R u65 Z62 65),(R u65 Z62 65)⟩,Z916,(R Z1632 u28 28),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z367 71),Z4000,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,(R u110 (R u101 Z1936 101) 110),(R u121 Z2938 121)⟩,⟨⟨(R Z570 u28 28),Z4089,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1314 u28 28) u58 58),Z2250,(R Z3262 u128 128)⟩,⟨Z785,Z1527,(R u110 Z2463 110),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z969,Z1712,(R u120 Z2792 120)⟩,⟨⟨Z444,Z4021,Z444,Z444⟩,(R u71 Z1167 71),(R u120 Z2051 120),(R u57 Z3013 57)⟩,⟨⟨Z628,Z4121,Z628,Z628⟩,(R Z1366 u28 28),(R u110 (R u101 Z2310 101) 110),Z3352⟩,⟨Z806,Z1543,(R Z2563 u58 58),Z3722⟩⟩,⟨⟨⟨Z188,(R Z3961 u14 14),Z188,Z188⟩,Z1007,(R Z1787 u36 36),(R u120 Z2839 120)⟩,⟨⟨Z482,Z4042,Z482,Z482⟩,Z1219,Z2132,(R u57 Z3117 57)⟩,⟨⟨(R u110 Z691 110),(R Z4145 u62 62),(R u110 Z691 110),(R u110 Z691 110)⟩,Z1422,(R u110 Z2370 110),Z3443⟩,⟨Z864,Z1569,Z2618,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3898 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,Z1603,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z330 71),Z3984,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1073 u69 69),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨⟨Z526,Z4071,Z526,Z526⟩,(R u121 Z1270 121),Z2220,Z3221⟩,⟨(R u71 Z746 71),Z1490,Z2424,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3925,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,Z1653,Z2748⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,Z1127,(R u110 (R u101 Z1940 101) 110),(R u121 Z2942 121)⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,(R Z1336 u122 122),Z2256,Z3274⟩,⟨Z791,Z1531,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3945,(R Z163 u36 36),(R Z163 u36 36)⟩,Z986,(R Z1736 u36 36),Z2796⟩,⟨⟨(R Z462 u14 14),Z4026,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u71 Z1174 71),(R u120 (R u100 Z2056 100) 120),(R u121 Z3037 121)⟩,⟨⟨Z637,(R Z4129 u62 62),Z637,Z637⟩,Z1378,(R u101 Z2317 101),Z3385⟩,⟨(R u1 Z823 1),Z1547,Z2586,Z3757⟩⟩,⟨⟨⟨Z287,(R Z3965 u14 14),Z287,Z287⟩,Z1018,(R u100 Z1848 100),Z2850⟩,⟨⟨Z486,(R Z4048 u62 62),Z486,Z486⟩,(R u120 Z1223 120),(R u110 Z2144 110),(R u121 Z3132 121)⟩,⟨⟨(R u110 Z697 110),(R Z4151 u62 62),(R u110 Z697 110),(R u110 Z697 110)⟩,Z1428,(R u110 Z2374 110),Z3501⟩,⟨Z875,Z1581,Z2641,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,Z1610,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,Z1088,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z538,(R Z4077 u62 62),Z538,Z538⟩,(R u121 Z1277 121),(R u60 Z2226 60),Z3236⟩,⟨Z758,Z1497,Z2434,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3929,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R Z1657 u128 128),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z398 1),Z4010,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1974 7) 37),Z2999⟩,⟨⟨Z593,Z4102,Z593,Z593⟩,(R Z1340 u122 122),(R u100 Z2264 100),Z3319⟩,⟨Z797,Z1535,(R u121 Z2519 121),Z3675⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3951,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z995 u28 28),(R u100 Z1752 100),Z2804⟩,⟨⟨Z472,(R Z4032 u62 62),Z472,Z472⟩,Z1193,(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨Z679,Z4133,Z679,Z679⟩,Z1387,(R u110 Z2359 110),Z3424⟩,⟨(R u65 Z845 65),Z1556,(R Z2592 u122 122),Z3775⟩⟩,⟨⟨⟨Z293,(R Z3970 u14 14),Z293,Z293⟩,Z1022,(R u100 Z1865 100),(R u120 Z2889 120)⟩,⟨⟨Z491,Z4054,Z491,Z491⟩,(R u120 Z1227 120),Z2170,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z707 7),Z4157,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1437,(R u110 Z2380 110),Z3512⟩,⟨Z880,Z1585,Z2645,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z912,(R Z1627 u28 28),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z361 71),Z3994,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1101,(R Z1931 u46 46),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,Z1288,(R u60 Z2235 60),(R Z3258 u128 128)⟩,⟨Z777,Z1501,Z2453,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R u101 (R u65 Z1692 65) 101),Z2786⟩,⟨⟨(R u65 Z424 65),Z4016,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z597,Z4117,Z597,Z597⟩,(R Z1362 u28 28),(R u37 Z2291 37),Z3335⟩,⟨Z801,Z1539,(R u121 Z2532 121),Z3715⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1000,Z1757,(R u120 Z2833 120)⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,(R u120 Z1212 120),(R u121 Z2106 121),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u110 Z685 110),Z4139,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1391,(R u110 Z2366 110),Z3433⟩,⟨(R u65 Z853 65),Z1560,Z2601,Z3782⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3974 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u100 Z1869 100),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R u57 Z1239 57),Z2194,(R u121 Z3150 121)⟩,⟨(R u7 Z716 7),(R Z1446 u124 124),Z2404,Z3563⟩,⟨Z892,Z1590,Z2651,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1597,Z2677⟩,⟨⟨(R u71 Z322 71),Z3981,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,(R u57 Z1253 57),Z2217,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u71 Z740 71),Z1472,Z2415,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,Z1633,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z368 71),Z4001,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1123,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R Z571 u28 28),Z4090,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1325,(R u100 Z2251 100),Z3263⟩,⟨Z787,Z1528,(R u110 Z2465 110),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3942,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,Z1730,(R u120 Z2793 120)⟩,⟨⟨Z454,Z4023,Z454,Z454⟩,(R u71 Z1169 71),(R u120 Z2053 120),(R u57 Z3014 57)⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,Z1372,(R u110 (R u101 Z2311 101) 110),Z3353⟩,⟨Z807,Z1544,(R Z2565 u58 58),Z3724⟩⟩,⟨⟨⟨Z247,(R Z3962 u14 14),Z247,Z247⟩,Z1008,(R u100 Z1799 100),(R u120 Z2841 120)⟩,⟨⟨Z483,Z4043,Z483,Z483⟩,Z1220,(R (R Z2140 u46 46) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u110 Z693 110),Z4146,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1423,(R u110 Z2371 110),Z3446⟩,⟨Z866,Z1571,Z2619,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z905,Z1604,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u71 Z331 71),Z3986,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,(R u121 Z1271 121),Z2221,Z3233⟩,⟨(R u71 Z748 71),Z1494,Z2427,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3926,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,(R Z1654 u128 128),Z2753⟩,⟨⟨Z387,Z4007,Z387,Z387⟩,Z1128,(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121)⟩,⟨⟨Z579,(R Z4099 u62 62),Z579,Z579⟩,(R Z1337 u122 122),(R u100 Z2258 100),(R u60 Z3283 60)⟩,⟨Z794,Z1532,(R u57 Z2493 57),Z3661⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3947,(R Z164 u36 36),(R Z164 u36 36)⟩,Z989,(R u100 Z1749 100),Z2797⟩,⟨⟨Z467,Z4027,Z467,Z467⟩,(R u71 Z1175 71),(R u120 Z2057 120),(R u121 Z3038 121)⟩,⟨⟨Z644,Z4130,Z644,Z644⟩,Z1381,(R u101 Z2320 101),Z3386⟩,⟨(R u1 Z830 1),Z1551,(R Z2588 u122 122),Z3758⟩⟩,⟨⟨⟨Z288,(R Z3966 u14 14),Z288,Z288⟩,Z1019,(R u100 Z1855 100),Z2858⟩,⟨⟨Z487,Z4049,Z487,Z487⟩,(R u120 Z1224 120),(R u110 Z2148 110),(R u121 Z3136 121)⟩,⟨⟨(R u110 Z698 110),Z4152,(R u110 Z698 110),(R u110 Z698 110)⟩,Z1431,(R u110 Z2375 110),Z3506⟩,⟨Z877,Z1582,Z2642,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,Z909,Z1615,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z3991,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1089,(R u101 Z1899 101),(R u57 Z2926 57)⟩,⟨⟨Z540,Z4078,Z540,Z540⟩,(R u121 Z1279 121),Z2227,Z3237⟩,⟨Z764,Z1498,Z2435,Z3591⟩⟩,⟨⟨⟨Z87,Z3930,Z87,Z87⟩,Z948,(R Z1658 u128 128),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z415 65),Z4011,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z594,Z4114,Z594,Z594⟩,Z1341,(R u100 Z2267 100),Z3323⟩,⟨Z798,Z1536,(R u121 Z2523 121),Z3707⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,(R Z996 u28 28),(R u100 Z1753 100),Z2806⟩,⟨⟨Z473,Z4033,Z473,Z473⟩,Z1196,(R u121 Z2096 121),(R (R u60 (R Z3073 u58 58) 60) u188 188)⟩,⟨⟨Z680,Z4134,Z680,Z680⟩,Z1388,(R u110 Z2361 110),Z3427⟩,⟨(R u65 Z847 65),Z1557,(R Z2593 u122 122),Z3776⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3971 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,(R u100 Z1866 100),(R u120 Z2892 120)⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,(R u120 Z1228 120),Z2179,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z710 7),(R Z4160 u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1442 u124 124),Z2382,Z3515⟩,⟨Z881,Z1586,Z2646,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z913,(R Z1628 u28 28),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z364 71),(R Z3997 u62 62),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1103,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨Z550,Z4086,Z550,Z550⟩,(R (R Z1310 u28 28) u58 58),Z2236,(R Z3259 u128 128)⟩,⟨Z778,Z1502,(R Z2456 u46 46),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z961,(R u101 (R u65 Z1698 65) 101),Z2788⟩,⟨⟨(R u65 Z431 65),Z4017,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1161 71),(R u100 Z2048 100),(R u57 Z3010 57)⟩,⟨⟨Z598,Z4118,Z598,Z598⟩,(R Z1363 u28 28),(R u37 Z2294 37),Z3337⟩,⟨Z802,Z1540,Z2537,Z3716⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3958 u62 62),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1001,Z1758,(R u120 Z2834 120)⟩,⟨⟨Z479,Z4039,Z479,Z479⟩,Z1213,(R u121 Z2109 121),(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,Z1392,(R u110 Z2367 110),Z3434⟩,⟨(R u65 Z854 65),Z1564,Z2604,Z3783⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3975 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,(R u100 Z1870 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R u57 Z1242 57),Z2195,Z3155⟩,⟨(R u7 Z722 7),Z1447,Z2406,Z3564⟩,⟨Z894,Z1591,(R u60 Z2656 60),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,Z1598,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z327 71),Z3982,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1070 u69 69),(R u101 Z1889 101),(R u57 Z2919 57)⟩,⟨⟨Z523,Z4069,Z523,Z523⟩,(R u121 Z1265 121),Z2218,Z3211⟩,⟨(R u71 Z742 71),Z1474,Z2418,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1634,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z4002,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1124,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R Z572 u28 28),Z4091,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1326,Z2253,(R u60 Z3270 60)⟩,⟨Z788,Z1529,(R Z2486 u128 128),Z3644⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z973,Z1732,(R u120 Z2794 120)⟩,⟨⟨Z455,Z4024,Z455,Z455⟩,(R u71 Z1171 71),(R u120 (R u100 Z2054 100) 120),(R u57 Z3015 57)⟩,⟨⟨Z632,Z4123,Z632,Z632⟩,Z1373,(R u101 Z2313 101),Z3382⟩,⟨Z808,Z1545,(R Z2567 u58 58),Z3752⟩⟩,⟨⟨⟨Z284,(R Z3963 u14 14),Z284,Z284⟩,Z1011,Z1817,Z2843⟩,⟨⟨Z484,Z4044,Z484,Z484⟩,(R u120 Z1221 120),(R Z2141 u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u110 Z694 110),Z4147,(R u110 Z694 110),(R u110 Z694 110)⟩,Z1425,(R u110 Z2372 110),Z3449⟩,⟨Z868,Z1572,Z2620,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,Z1605,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z332 71),Z3988,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,(R u121 Z1274 121),Z2222,Z3234⟩,⟨(R u71 Z749 71),Z1495,Z2430,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3927,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R Z1655 u128 128),Z2760⟩,⟨⟨(R u1 Z389 1),Z4008,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z580,(R Z4100 u62 62),Z580,Z580⟩,(R Z1338 u122 122),(R u100 Z2260 100),Z3317⟩,⟨Z795,Z1533,(R u57 Z2503 57),Z3663⟩⟩,⟨⟨⟨Z178,Z3949,Z178,Z178⟩,(R Z992 u28 28),(R u100 Z1750 100),Z2798⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,Z1182,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨(R Z647 u69 69),Z4131,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,(R u110 Z2356 110),Z3390⟩,⟨(R u65 Z840 65),Z1553,(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨Z290,(R Z3967 u14 14),Z290,Z290⟩,Z1020,(R u100 Z1857 100),(R u120 Z2886 120)⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,Z1225,(R u110 Z2154 110),(R u121 Z3137 121)⟩,⟨⟨Z699,Z4153,Z699,Z699⟩,Z1432,(R u110 Z2376 110),Z3508⟩,⟨Z878,Z1583,Z2643,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z910,Z1616,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1091,(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,(R u121 Z1280 121),(R u60 Z2229 60),Z3253⟩,⟨Z768,Z1499,Z2442,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3935 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z950,(R u37 (R u1 Z1666 1) 37),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z418 65),Z4012,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z595,Z4115,Z595,Z595⟩,Z1353,(R Z2272 u124 124),Z3328⟩,⟨Z799,Z1537,(R u121 Z2525 121),Z3708⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3953,(R u100 Z182 100),(R u100 Z182 100)⟩,Z997,(R u100 Z1754 100),(R Z2829 u56 56)⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,Z1209,(R u121 Z2100 121),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u110 Z682 110),Z4135,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1389,(R u110 Z2362 110),Z3430⟩,⟨(R u65 Z849 65),Z1558,Z2594,Z3778⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3972 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1025,(R u100 Z1867 100),(R u120 Z2895 120)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,Z1229,Z2191,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1444 u124 124),Z2388,Z3530⟩,⟨Z882,Z1588,Z2647,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,Z914,(R Z1629 u28 28),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z365 71),Z3998,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1104,(R u110 (R u101 Z1933 101) 110),(R u121 Z2936 121)⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2239 60),(R Z3260 u128 128)⟩,⟨(R Z780 u14 14),Z1505,Z2460,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3939 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120)⟩,⟨⟨Z436,Z4018,Z436,Z436⟩,(R u71 Z1163 71),(R u120 (R u100 Z2049 100) 120),(R u57 Z3011 57)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4119,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1364 u28 28),(R u110 (R u101 Z2304 101) 110),Z3339⟩,⟨Z803,Z1541,Z2541,Z3718⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3959,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1002,Z1763,(R u120 Z2836 120)⟩,⟨⟨Z480,Z4040,Z480,Z480⟩,(R u120 Z1215 120),Z2112,Z3105⟩,⟨⟨(R u110 Z687 110),Z4141,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1393,(R u110 Z2368 110),Z3437⟩,⟨(R u65 Z856 65),Z1565,Z2615,Z3784⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z3978 u14 14) u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R u37 Z1873 37),(R u120 Z2908 120)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,(R u57 Z1248 57),Z2203,(R u110 Z3192 110)⟩,⟨(R u71 Z733 71),Z1468,Z2409,Z3566⟩,⟨Z895,Z1592,(R u60 Z2662 60),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3897 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,Z1600,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z328 71),Z3983,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R u101 Z1890 101),(R u57 Z2920 57)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,(R u121 Z1268 121),Z2219,Z3220⟩,⟨(R u71 Z745 71),Z1485,Z2420,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3924,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,Z1638,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z370 71),Z4004,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1126,(R u110 (R u101 Z1939 101) 110),(R u121 Z2941 121)⟩,⟨⟨Z573,Z4092,Z573,Z573⟩,Z1331,(R u100 Z2254 100),(R u60 Z3271 60)⟩,⟨Z790,Z1530,Z2488,Z3645⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,Z974,(R Z1734 u36 36),(R u120 Z2795 120)⟩,⟨⟨Z456,Z4025,Z456,Z456⟩,(R u71 Z1172 71),(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨⟨Z635,(R Z4128 u62 62),Z635,Z635⟩,Z1375,(R u101 Z2316 101),Z3384⟩,⟨Z810,Z1546,Z2577,Z3754⟩⟩,⟨⟨⟨Z285,(R Z3964 u14 14),Z285,Z285⟩,Z1017,(R u100 Z1845 100),Z2847⟩,⟨⟨Z485,Z4045,Z485,Z485⟩,Z1222,(R (R Z2143 u46 46) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u110 Z696 110),Z4148,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1426,(R u110 Z2373 110),Z3469⟩,⟨Z869,Z1580,Z2639,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,Z1606,(R u100 Z2689 100)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3989,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1077,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,(R u121 Z1276 121),Z2223,Z3235⟩,⟨(R u71 Z751 71),Z1496,Z2432,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3928,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R Z1656 u128 128),Z2772⟩,⟨⟨(R u1 Z392 1),Z4009,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1973 7) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z583,Z4101,Z583,Z583⟩,(R Z1339 u122 122),Z2262,Z3318⟩,⟨Z796,Z1534,(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,(R Z994 u28 28),(R u100 Z1751 100),Z2799⟩,⟨⟨Z470,Z4029,Z470,Z470⟩,Z1184,(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨(R Z651 u69 69),Z4132,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1385,(R u110 Z2358 110),Z3412⟩,⟨(R u65 Z843 65),Z1554,(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨Z291,(R Z3969 u14 14),Z291,Z291⟩,Z1021,(R u100 Z1860 100),(R u120 Z2888 120)⟩,⟨⟨Z490,Z4052,Z490,Z490⟩,(R u120 Z1226 120),(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z705,(R Z4156 u62 62),Z705,Z705⟩,Z1434,(R u110 Z2377 110),Z3509⟩,⟨Z879,Z1584,Z2644,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,Z911,Z1622,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z3993,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1098,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57)⟩,⟨⟨Z544,Z4084,Z544,Z544⟩,Z1282,(R u60 Z2233 60),Z3257⟩,⟨Z775,Z1500,Z2445,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3936 u62 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,(R u37 (R u1 Z1672 1) 37),Z2784⟩,⟨⟨(R u65 Z422 65),(R Z4015 u62 62),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,Z1358,Z2276,Z3333⟩,⟨Z800,Z1538,(R u121 Z2529 121),Z3713⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3954,(R u100 Z183 100),(R u100 Z183 100)⟩,Z999,Z1755,(R Z2830 u56 56)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1210,(R u121 Z2102 121),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z683,(R Z4138 u62 62),Z683,Z683⟩,Z1390,(R u110 Z2365 110),Z3432⟩,⟨(R u65 Z851 65),Z1559,Z2597,Z3780⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3973 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,(R u100 Z1868 100),(R u120 Z2898 120)⟩,⟨⟨Z499,Z4057,Z499,Z499⟩,Z1235,Z2193,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z714 7),(R Z4167 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1445 u124 124),Z2392,Z3531⟩,⟨Z891,Z1589,(R u60 Z2649 60),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,Z915,(R Z1631 u28 28),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3999,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1107,(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨(R Z569 u28 28),Z4088,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2242 60),(R Z3261 u128 128)⟩,⟨(R Z782 u14 14),Z1511,(R u110 Z2462 110),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120)⟩,⟨⟨Z440,Z4019,Z440,Z440⟩,(R u71 Z1165 71),(R u100 Z2050 100),(R u57 Z3012 57)⟩,⟨⟨Z626,Z4120,Z626,Z626⟩,(R Z1365 u28 28),(R u110 (R u101 Z2307 101) 110),Z3351⟩,⟨Z804,Z1542,(R Z2562 u58 58),Z3721⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3960 u14 14),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1005,Z1765,(R u120 Z2837 120)⟩,⟨⟨Z481,Z4041,Z481,Z481⟩,(R u120 Z1217 120),Z2117,(R u57 Z3116 57)⟩,⟨⟨(R u110 Z688 110),Z4142,(R u110 Z688 110),(R u110 Z688 110)⟩,Z1421,(R u110 Z2369 110),Z3439⟩,⟨Z859,Z1566,Z2616,Z3786⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3979 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R u37 Z1879 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z519,(R Z4063 u62 62),Z519,Z519⟩,(R u57 Z1250 57),Z2211,Z3193⟩,⟨(R u71 Z736 71),Z1469,Z2411,Z3568⟩,⟨Z897,Z1594,(R u120 Z2674 120),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
