import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2112112 : Store4 := (node (node (node (node (node (lf 1106053) (lf 119311441764505) (lf 1106053) (lf 1106053)) (node (lf 120407194837147) (lf 16040943787) (lf 120407194837147) (lf 120407194837147)) (node (lf 169328817643556) (lf 3408201) (lf 169328817643556) (lf 169328817643556)) (node (lf 125908377247941) (lf 14362771508) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1630343) (lf 123709890863261) (lf 1630343) (lf 1630343)) (node (lf 8338730055520019054755) (lf 15973843176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101717107974297) (lf 3473789) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925327) (lf 15033909306) (lf 1925327) (lf 1925327))) (node (node (lf 14026940553) (lf 15772459235) (lf 14026940553) (lf 14026940553)) (node (lf 127005875298467) (lf 17114816747) (lf 127005875298467) (lf 127005875298467)) (node (lf 4094074909) (lf 92369177608216) (lf 4094074909) (lf 4094074909)) (node (lf 123709085556937) (lf 2080975) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1237015) (lf 1044962122311188646) (lf 1237015) (lf 1237015)) (node (lf 1062952877763674252) (lf 3547567) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 17114325167) (lf 12215189544) (lf 17114325167) (lf 17114325167)) (lf 121510330785989))) (node (node (node (lf 1597587) (lf 123709622395033) (lf 1597587) (lf 1597587)) (node (lf 121508719730837) (lf 15906726061) (lf 121508719730837) (lf 121508719730837)) (node (lf 134702591025301) (lf 3490133) (lf 134702591025301) (lf 134702591025301)) (node (lf 1630279) (lf 12483739706) (lf 1630279) (lf 1630279))) (node (node (lf 110511187435657) (lf 140202833862875) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894308389) (lf 2056437) (lf 55528894308389) (lf 55528894308389)) (node (lf 12416622761) (lf 1491079) (lf 12416622761) (lf 12416622761)) (node (lf 14027432133) (lf 1695939) (lf 14027432133) (lf 14027432133))) (node (node (lf 29139004497941) (lf 195720318328900) (lf 29139004497941) (lf 29139004497941)) (node (lf 1384489) (lf 16846119099) (lf 1384489) (lf 1384489)) (node (lf 12685107357) (lf 14362542104) (lf 12685107357) (lf 12685107357)) (node (lf 15101206729) (lf 17047388244) (lf 15101206729) (lf 15101206729))) (node (node (lf 118209782145171) (lf 128108608659657) (lf 118209782145171) (lf 118209782145171)) (node (lf 1071961176664260774) (lf 3490073) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1556668) (lf 15033761832) (lf 1556668) (lf 1556668)) (lf 9003002018649834406036))) (node (node (node (lf 11074084997) (lf 14967070875) (lf 11074084997) (lf 11074084997)) (node (lf 990895282651824268) (lf 16040943847) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105015777091751) (lf 3457381) (lf 105015777091751) (lf 105015777091751)) (node (lf 1477220814650114056) (lf 14228570196) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 95118293082253) (lf 140202699612375) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517145063557) (lf 2056419) (lf 99517145063557) (lf 99517145063557)) (node (lf 1414164371881811994) (lf 1695879) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15906480325) (lf 2080963) (lf 15906480325) (lf 15906480325))) (node (node (lf 99516071190675) (lf 9003074085041039229092) (lf 99516071190675) (lf 99516071190675)) (node (lf 1044936279962468488) (lf 140203773386943) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12684992669) (lf 17046896664) (lf 12684992669) (lf 12684992669)) (node (lf 14295916691) (lf 2080982) (lf 14295916691) (lf 14295916691))) (node (node (lf 1253401) (lf 128108608430249) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 3375413) (lf 12282405043) (lf 12282405043)) (node (lf 1630403) (lf 98967589650476) (lf 1630403) (lf 1630403)) (lf 122610110881991))) (node (node (node (lf 13221798021) (lf 123709890978005) (lf 13221798021) (lf 13221798021)) (node (lf 1297054836638056464) (lf 140203773452463) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 855785096552431766) (lf 3187075) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8560262142083443769540) (lf 1884342) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1433745) (lf 123709958095056) (lf 1433745) (lf 1433745)) (node (lf 1368103) (lf 1728691) (lf 1368103) (lf 1368103)) (node (lf 33539064504349) (lf 15301927012) (lf 33539064504349) (lf 33539064504349)) (node (lf 1695943) (lf 17047289928) (lf 1695943) (lf 1695943))) (node (node (lf 99516339626117) (lf 131407277777063) (lf 99516339626117) (lf 99516339626117)) (node (lf 1053944578930204834) (lf 140203706269886) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 17114325179) (lf 14362574876) (lf 17114325179) (lf 17114325179)) (node (lf 186923151433796) (lf 15436906596) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 972878684850667668) (lf 16040960235) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12282388643) (lf 3506485) (lf 12282388643) (lf 12282388643)) (node (lf 55531042054213) (lf 14362705964) (lf 55531042054213) (lf 55531042054213)) (lf 999917878962077846)))) (node (node (node (node (lf 1597573) (lf 123709622509769) (lf 1597573) (lf 1597573)) (node (lf 120409073885339) (lf 1941613) (lf 120409073885339) (lf 120409073885339)) (node (lf 169328817643540) (lf 3490121) (lf 169328817643540) (lf 169328817643540)) (node (lf 125908377182341) (lf 15033860148) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1122313) (lf 1008927827197264028) (lf 1122313) (lf 1122313)) (node (lf 1351717) (lf 15973843152) (lf 1351717) (lf 1351717)) (node (lf 12416639145) (lf 3539325) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 15436562490) (lf 1925315) (lf 1925315))) (node (node (lf 114358941221000) (lf 15772475619) (lf 114358941221000) (lf 114358941221000)) (node (lf 127005875364007) (lf 17114816731) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094009373) (lf 12215058456) (lf 4094009373) (lf 4094009373)) (node (lf 15101206733) (lf 14363033684) (lf 15101206733) (lf 15101206733))) (node (node (lf 118207768879251) (lf 1071984270166769830) (lf 118207768879251) (lf 118207768879251)) (node (lf 1062952877763625100) (lf 3162383) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 17114325151) (lf 13087604776) (lf 17114325151) (lf 17114325151)) (lf 121510330785941))) (node (node (node (lf 1597603) (lf 977398781112287384) (lf 1597603) (lf 1597603)) (node (lf 121508719730829) (lf 15906676941) (lf 121508719730829) (lf 121508719730829)) (node (lf 9002839869819446395028) (lf 3318163) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 127008023060679) (lf 1597622) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 110512261177481) (lf 140202833862871) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528894341157) (lf 2007267) (lf 55528894341157) (lf 55528894341157)) (node (lf 101716973658265) (lf 12483354682) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832771277) (lf 14228676692) (lf 14832771277) (lf 14832771277))) (node (node (lf 46731190542357) (lf 195720318328868) (lf 46731190542357) (lf 46731190542357)) (node (lf 1333088032240467976) (lf 208914457788476) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 103916399599773) (lf 15033630744) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709085524113) (lf 1835222) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 118209782210711) (lf 128108608659625) (lf 118209782210711) (lf 118209782210711)) (node (lf 26941189365801) (lf 3178785) (lf 26941189365801) (lf 26941189365801)) (node (lf 1556664) (lf 125355600674856) (lf 1556664) (lf 1556664)) (lf 9002984002601856041108))) (node (node (node (lf 13221568645) (lf 9224371956933029675162) (lf 13221568645) (lf 13221568645)) (node (lf 2214846487) (lf 17114718443) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552530086) (lf 3539301) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1477224663142154248) (lf 1753270) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 112710479126669) (lf 123710025212113) (lf 112710479126669) (lf 112710479126669)) (node (lf 125906229469349) (lf 2056403) (lf 125906229469349) (lf 125906229469349)) (node (lf 9224227824150620029098) (lf 14228185172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906611405) (lf 14362935368) (lf 15906611405) (lf 15906611405))) (node (node (lf 117108257235091) (lf 8707908163813707907236) (lf 117108257235091) (lf 117108257235091)) (node (lf 1044936279962452104) (lf 140204511707358) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 851282596235411612) (lf 94568469331996) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14698602707) (lf 15302656100) (lf 14698602707) (lf 14698602707))) (node (node (lf 1261021641035644936) (lf 15638241481) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148170915) (lf 3391797) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 12215222316) (lf 1728707) (lf 1728707)) (lf 999917878962176198))) (node (node (node (lf 1122439) (lf 123709890977949) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 16040960209) (lf 11208532131) (lf 11208532131)) (node (lf 855784546461073558) (lf 3375485) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8560262142083443769480) (lf 2080950) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 927837191354318982) (lf 123709958062288) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 100616656707747) (lf 1126034062429536434) (lf 100616656707747) (lf 100616656707747)) (node (lf 4094124085) (lf 2080775) (lf 4094124085) (lf 4094124085)) (node (lf 1827023) (lf 14228774996) (lf 1827023) (lf 1827023))) (node (node (lf 117110136348821) (lf 128108608413863) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12819292335) (lf 15033663516) (lf 12819292335) (lf 12819292335)) (node (lf 186923151433748) (lf 17047519332) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 972878684850667656) (lf 15906726115) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12282388627) (lf 3522869) (lf 12282388627) (lf 12282388627)) (node (lf 117111747322053) (lf 15033794604) (lf 117111747322053) (lf 117111747322053)) (lf 999917328870719638)))) (node (node (node (node (lf 1204359) (lf 123709622509721) (lf 1204359) (lf 1204359)) (node (lf 981886983952621714) (lf 7315693613) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 169328347742228) (lf 3424597) (lf 169328347742228) (lf 169328347742228)) (node (lf 8412634141899923931268) (lf 15436513332) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 40134926082057) (lf 995415378645057692) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 15973810384) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416639129) (lf 3383707) (lf 12416639129) (lf 12416639129)) (node (lf 1925339) (lf 17047175226) (lf 1925339) (lf 1925339))) (node (node (lf 12013723795) (lf 15504007331) (lf 12013723795) (lf 12013723795)) (node (lf 6715398561535624495238) (lf 17114816699) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685107381) (lf 13087473688) (lf 12685107381) (lf 12685107381)) (node (lf 123709085556881) (lf 15034122324) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 118208171548823) (lf 1071983720075411622) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 3293455) (lf 3288719399) (lf 3288719399)) (node (lf 12819341497) (lf 13892911144) (lf 12819341497) (lf 12819341497)) (lf 9003002018649834406084))) (node (node (node (lf 873787397950718084) (lf 14967087323) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 990895282651873428) (lf 15906676909) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9002857884217955877012) (lf 3514795) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7896134315035445444742) (lf 13423263816) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 7379382255801213173892) (lf 123710025162911) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517145063587) (lf 2007251) (lf 99517145063587) (lf 99517145063587)) (node (lf 12416524441) (lf 1597575) (lf 12416524441) (lf 12416524441)) (node (lf 15906513101) (lf 1753283) (lf 15906513101) (lf 15906513101))) (node (node (lf 46732801155093) (lf 195719848296484) (lf 46732801155093) (lf 46732801155093)) (node (lf 1333091880732491784) (lf 140204578824415) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12685058221) (lf 125354526933016) (lf 12685058221) (lf 12685058221)) (node (lf 15101206673) (lf 15302574180) (lf 15101206673) (lf 15101206673))) (node (node (lf 6715326495144419672198) (lf 15638257865) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 26941055115281) (lf 3457321) (lf 26941055115281) (lf 26941055115281)) (node (lf 1540280) (lf 15436415016) (lf 1540280) (lf 1540280)) (lf 9003002017000365523092))) (node (node (node (lf 11074117765) (lf 1810525) (lf 11074117765) (lf 11074117765)) (node (lf 12819095707) (lf 17114718439) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552530070) (lf 3482023) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1477224663142137864) (lf 1835190) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 9961593105864873607174) (lf 1013431976714764496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 125905424130181) (lf 2056371) (lf 125905424130181) (lf 125905424130181)) (node (lf 9224227824150620029082) (lf 1753223) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8707854109071898083468) (lf 15034024008) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 99516339626131) (lf 9003056068993060733092) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400875) (lf 140204511707326) (lf 1400875) (lf 1400875)) (node (lf 1564735) (lf 12215091228) (lf 1564735) (lf 1564735)) (node (lf 14430134419) (lf 1884384) (lf 14430134419) (lf 14430134419))) (node (node (lf 1261025489527668744) (lf 15638241449) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12148170899) (lf 3424565) (lf 12148170899) (lf 12148170899)) (node (lf 1859779) (lf 13087637548) (lf 1859779) (lf 1859779)) (lf 999917878962176150))) (node (node (node (lf 1237127) (lf 123709890928845) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 15906709713) (lf 11476967587) (lf 11476967587)) (node (lf 12416639157) (lf 3416479) (lf 12416639157) (lf 12416639157)) (node (lf 8560262142083443753096) (lf 13087752250) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 3288604689) (lf 123709823844560) (lf 3288604689) (lf 3288604689)) (node (lf 100617059377319) (lf 16443547861) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094124061) (lf 2080903) (lf 4094124061) (lf 4094124061)) (node (lf 1958095) (lf 1835087) (lf 1958095) (lf 1958095))) (node (node (lf 117110136283269) (lf 1071984270166999238) (lf 117110136283269) (lf 117110136283269)) (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (node (lf 12819292319) (lf 15436316700) (lf 12819292319) (lf 12819292319)) (node (lf 186922681532436) (lf 2080998) (lf 186922681532436) (lf 186922681532436))) (node (node (lf 972878684850651272) (lf 16846266603) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 6863008549520194945170) (lf 3359035) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 125907840344261) (lf 17047060524) (lf 125907840344261) (lf 125907840344261)) (lf 123709622509781)))) (node (node (node (node (lf 1335431) (lf 123709622493385) (lf 1335431) (lf 1335431)) (node (lf 1286173) (lf 15906726117) (lf 1286173) (lf 1286173)) (node (lf 1387141674136010772) (lf 3473749) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 8412670172895966150788) (lf 17047126068) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 92919001391241) (lf 123710025195735) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357437477) (lf 15839592656) (lf 55528357437477) (lf 55528357437477)) (node (lf 101717107875993) (lf 10201653272) (lf 101717107875993) (lf 101717107875993)) (node (lf 1053962173398220994) (lf 13423370312) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1220629) (lf 15772442787) (lf 1220629) (lf 1220629)) (node (lf 8486322024707295297670) (lf 16846250171) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685107373) (lf 13892780056) (lf 12685107373) (lf 12685107373)) (node (lf 14027432081) (lf 15436775508) (lf 14027432081) (lf 14027432081))) (node (node (lf 118209782161559) (lf 15638257893) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 3408153) (lf 16040452263) (lf 16040452263)) (node (lf 12752224440) (lf 14362673192) (lf 12752224440) (lf 12752224440)) (lf 8117540287063797563540))) (node (node (node (lf 10000343173) (lf 16846135515) (lf 10000343173) (lf 10000343173)) (node (lf 990895282651873420) (lf 1067481769849749676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717107957927) (lf 3424613) (lf 101717107957927) (lf 101717107957927)) (node (lf 8486430125394151096454) (lf 1695926) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 7379454313395251101828) (lf 140202833862815) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905424130211) (lf 2007219) (lf 125905424130211) (lf 125905424130211)) (node (lf 1414164371881812010) (lf 13422878792) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14832738501) (lf 15302418532) (lf 14832738501) (lf 14832738501))) (node (node (lf 46732801187861) (lf 9003074085041039229124) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044936279962468516) (lf 140204578693311) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12685058205) (lf 15436283928) (lf 12685058205) (lf 12685058205)) (node (lf 14430150867) (lf 1884374) (lf 14430150867) (lf 14430150867))) (node (node (lf 7895918115861830975622) (lf 15638257833) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1369121227842879504) (lf 3309873) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1614019) (lf 17047027752) (lf 1614019) (lf 1614019)) (lf 9003002018649834291348))) (node (node (node (lf 11074183301) (lf 6241820701) (lf 11074183301) (lf 11074183301)) (node (lf 12819095703) (lf 140203773485287) (lf 12819095703) (lf 12819095703)) (node (lf 828762948696850582) (lf 3449251) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311039013063) (lf 15302312036) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 1302673) (lf 123709958095064) (lf 1302673) (lf 1302673)) (node (lf 6641602578041397330052) (lf 1859763) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 1835015) (lf 1548349) (lf 1548349)) (node (lf 1712335) (lf 15436677192) (lf 1712335) (lf 1712335))) (node (node (lf 117110136283283) (lf 9003074085041038983332) (lf 117110136283283) (lf 117110136283283)) (node (lf 129205167038635) (lf 140204511576254) (lf 129205167038635) (lf 129205167038635)) (node (lf 12819325111) (lf 102265050841116) (lf 12819325111) (lf 12819325111)) (node (lf 8043744303020015894674) (lf 2080992) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 828746454143238280) (lf 15638012073) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550856883) (lf 3473717) (lf 12550856883) (lf 12550856883)) (node (lf 1613893) (lf 13892943916) (lf 1613893) (lf 1613893)) (lf 972895731106496662))) (node (node (node (lf 1368199) (lf 123709890928797) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 130857723298000) (lf 12013854883) (lf 12013854883)) (node (lf 101717107974313) (lf 3441021) (lf 101717107974313) (lf 101717107974313)) (node (lf 1695949) (lf 13893058618) (lf 1695949) (lf 1695949))) (node (node (lf 14026940557) (lf 15504023779) (lf 14026940557) (lf 14026940557)) (node (lf 127005875314855) (lf 16443416757) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074925) (lf 85772107743256) (lf 4094074925) (lf 4094074925)) (node (lf 1712209) (lf 2080847) (lf 1712209) (lf 1712209))) (node (node (lf 6641530511650192507012) (lf 1071984270166999206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1062952877763674276) (lf 3514795) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 17114325175) (lf 17046929436) (lf 17114325175) (lf 17114325175)) (lf 121510599237843)) (node (node (lf 1269787) (lf 15906726059) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)) (node (lf 125908377215173) (lf 12215287860) (lf 125908377215173) (lf 125908377215173)) (lf 119311441764553)))))
set_option maxRecDepth 65536 in
private def p2112112 : Prog := (q (q (q (q (q (q (q (q (w 0x321efc17f03c9 0x2fc06841a38346 0x5440b443e184de 0xb0416181a687c7) (w 0xf9e18e82f287cb 0xbd21f4c1630075 0x26c06343eb85b6 0xc42063c0d101a6)) (q (w 0xfbe17b83ed862a 0x36a1f8c1cd0471 0x27607180e1013a 0x31a06dc2df0611) (w 0x4b40b1803b004e 0x38e09b8168818f 0x4020a3c14702d1 0x36c17c42df814a))) (q (q (w 0xbcc18e82e68613 0xbce0e781f285cf 0x69a170c2e105f5 0x7da18ec2210436) (w 0xc5c18741f7839e 0xeae1d5800c861f 0xbda1f9c18b04c1 0x2f406843f585ba)) (q (w 0xfe60ad811887ef 0xc1e1888315060d 0xc821fdc15f05a9 0x8fc1274315862a) (w 0x34404d80d28643 0xfa60b083e887fb 0xb5a0e0c1c10479 0xc5c18243ff8456)))) (q (q (q (w 0xfbc0804305863e 0x13408143ef849a 0x100e0e4823a8803 0xa54202c15f05b1) (w 0xd641ae835f0456 0xb521acc35b06aa 0x8cc0cc435d8562 0xbcc15e817f03ca)) (q (w 0x90c12e417f839e 0xa5415244078522 0x8b403281f48813 0x102e11582d280cb) (w 0x974169822b0319 0x5aa206c29507ca 0x9a4130440f824a 0x45a208c23f0316))) (q (q (w 0x8141eb441380ce 0xb6c18f82ca882b 0xc3417442db85ea 0x105e02681dc85d3) (w 0x772034c069022d 0x44a0eec24d060e 0xb741764419817e 0x8f40d481e485bb)) (q (w 0xc0220dc2b30552 0xc54188430187ce 0xb2c18281da8623 0xbb61fa82ec860b) (w 0x7ba18ac13b0205 0x40a0f3c1e7055a 0x76a0f7c07505ce 0xb9e08181db8612))))) (q (q (q (q (w 0x9721f3c283054d 0x4ec08343f5852a 0x107601580d0820f 0x40a20fc12302d5) (w 0x8fc1fa4421827e 0x8540ed84208847 0x57c0b541db809a 0x10960af83948843)) (q (w 0x5aa213c273049d 0x5240b44425884a 0x109409283948853 0x32212c1db0696) (w 0x34c1fe8063016a 0x94a031c02700ee 0x4d2129c2570556 0xa9209ac0f70292))) (q (q (w 0x6320a4c1bd036e 0xfd403e8043032e 0x31c0318027047e 0x58c0af81610076) (w 0x9d40a4812d02d6 0x7400d807680c7 0x224045806300ef 0x1da031c12d02da)) (q (w 0x58c0a9803b0112 0x5ac0b6815902c2 0xfa416b4077825a 0x1dc1a2832707ca) (w 0x6dc0e681c30466 0x8840a9407d81fe 0x69a044c2c507ca 0x10a063c1b30526)))) (q (q (q (w 0x18c1474149804e 0x6f40d083a90546 0x884045814900ee 0x5ac0b6815902a6) (w 0x3fc03e8343025a 0x18e21281db01ba 0x18c03bc15f083d 0x1f6115834880c7)) (q (w 0x1f416b808902d1 0x3fc1a2834702be 0x1f621281db01ba 0x1f4045c15f081d) (w 0x4b61f482d880fb 0x72415382830595 0x8cc0964149842a 0x564214412d839a))) (q (q (w 0x10240e1840c82a7 0xfd400f81710372 0xa54133823f04be 0xa540968408832f) (w 0x7c0108262825b 0x684147829e84af 0x95c096819f036e 0x2941b5419f852a)) (q (w 0xa1416d41a18156 0x9d616d8100836f 0x65c0d08397050a 0xaae09f82150732) (w 0x4b411f81b907e9 0xa541368257033e 0x9cc0db83d8825b 0xbd418b831f0292)))))) (q (q (q (q (q (w 0x4b409f82150202 0x1094031807d0556 0x834063412d81ba 0x82411d82a5054e) (w 0xd941a0836304e6 0x4b40e480a50342 0x1f403181db0556 0x56c01d4063884a)) (q (w 0x6ac0cc407d82ba 0x2f408940c7835e 0x5260338078825b 0xe6c0238415024a) (w 0xd4409f82e707a2 0x18e0ed8063042a 0xa240adc2930545 0x6860438224833f))) (q (q (w 0x6de1ce831d06ad 0x61a0edc15902d1 0xc64175418782de 0xa82104c03505c6) (w 0x5440ed4225852a 0x95e14182a283b7 0xfa40b080310139 0x2760a8831d0762)) (q (w 0x67c1f181cd07d1 0xe2c194839b063a 0x4ec1ab419f871e 0x85417342ab8282) (w 0x27e04f82ba85c7 0xb8e0a0804f05c5 0xdcc1ca819f06aa 0x6cc151419f80c6)))) (q (q (q (w 0x57c1eb41ab8356 0xbae0cf815102d2 0xbd61a080a90699 0x4ca18bc29305a9) (w 0x3dc0a582c701ae 0x3de091816c81af 0x734151828101c1 0x1f414480e18062)) (q (w 0x21c1cf832b036e 0x37a043c15702a2 0x13405182f5051a 0x4bc18a810101aa) (w 0xc9417f82fd05f6 0x35609d831b0646 0x54404e80e100f9 0xf040af833d02ae))) (q (q (w 0x49406a82cb0506 0x57c0aa821502da 0x21c09d815101ee 0x21e0cf82eb07c6) (w 0xb9a04ec2830449 0xaac1af804f809e 0x5ac10a815f02ae 0x13417340d5824a)) (q (w 0xaac0af835101bf 0x44a070c21502ae 0x7c08d412f856a 0x13c19f4133803a) (w 0x85415580df0556 0x13e06a80e1028e 0x13a06ac06b0229 0xdf2027c19f010e))))) (q (q (q (q (w 0xc5c18e408782be 0x3fc1be837b0112 0x21c0b4837706ea 0x22417183528113) (w 0x13e031819f009e 0x8ac0e482030469 0x22619282fc80c7 0x8da06fc18b04b9)) (q (w 0x5c40c740e18456 0x51e0b8818c822b 0x75a0a5c16f0309 0x7c062415182e6) (w 0x1b600e806c818b 0xb200ec01d00dd 0x6c017402d8036 0x1be09183f6805f))) (q (q (w 0x4d20c2c2770839 0x87420d413582ae 0x5fe101817e831b 0xc0a01ac2e50069) (w 0xc2c01a418f861a 0x5d60ba800c806b 0x320b7c16f0019 0x5c4006417382e6)) (q (w 0x67e1d3800c82e3 0x320dbc3b10019 0xeb400641d7875e 0x361c5800c844b) (w 0x69a004c009034d 0x2c0d340038006 0x69e19681a68017 0x51a08ac1b90229)))) (q (q (q (w 0x840b841478372 0x69e19881a682e3 0x6da0cfc32f033d 0xce40eb41b7867a) (w 0x75e19a82248373 0x32112c3330755 0x24112400d8652 0xaa415981ea844b)) (q (w 0xf7406081b6846b 0x6cc0d881ec8503 0x20c164813483db 0x4d615e83de8107) (w 0x90615e82410575 0x212112c00b0449 0x216048808f00aa 0xde2146c1790499))) (q (q (w 0x32163c3cd014e 0xe3c00580030012 0xb8e03080728593 0x412172c0a70495) (w 0x936126831305c2 0x109a112c0030449 0x82404c417d82fa 0x5cc0ba82ba8133)) (q (w 0x8961dd82248413 0x32170c11d02d9 0xbbc077400d81ea 0x30412f4035806a) (w 0xbae13680ef848a 0xbbe14982c105a5 0xb6217ac14d02d9 0xa1417241f183e2))))))) (q (q (q (q (q (q (w 0x108c14a81f085cb 0x12409c810283e3 0x86411482368273 0xbf60e1823c85f7) (w 0xae403242ff843a 0x936054824c80cb 0x93200bc01704a9 0xc1c0ec424d809a)) (q (w 0x73c0f241d98492 0xa541ae82648573 0x3e4060811a8607 0x9360bc824c860f) (w 0x754036809705ad 0x8ac0f981f90566 0x734117803a83ab 0x108a185c2a305b2))) (q (q (w 0x90c12f430d84ce 0x90c06f43138522 0x58416a43178522 0x8040fb43198532) (w 0x3f4104420180ce 0x3f60048003034e 0x17e004800300bd 0xd7a07ec00b01f9)) (q (w 0x98209ec3a5027a 0x8fc05a80af02e2 0x1a607d8068815f 0x61a05ac0f902e1) (w 0x3c03d41878026 0xa44132400f80f2 0xb0c16b431b8486 0x55c0b3431d8452)))) (q (q (q (w 0x6c00f80d082af 0x2b405881b68037 0x59e0d882a6815b 0x44c068802b00f9) (w 0x44068401b8036 0x6bc0a5402b819e 0x922068c1eb03d2 0x52e165831f061e)) (q (w 0xea00ec0fb0039 0x1ba0d7c07d01aa 0x51a01cc039005a 0x4406741478042) (w 0xe603780bd0072 0xadc05f82710035 0x6e05f827107e6 0xf040058009036d))) (q (q (w 0x86410e800a80df 0x6c618882ca817b 0x1ba0f4c2ed0201 0x452037c3c10006) (w 0x81403241158042 0x926136831680cb 0x5f2138c2810735 0x48c01c417d8516)) (q (w 0x2be13580ae8073 0x6a0f8c26703e1 0xc64062401b8246 0x974158824507f6) (w 0xb6c083426384c6 0x86c11082c8820f 0xa140bc814a8437 0x36079800c8297))))) (q (q (q (q (w 0xb04149840b0725 0x86e1cd83950436 0xe6a110c2390729 0xbb60b4828187d2) (w 0x92a187c38f0652 0xe52188c373050a 0x56a18bc2210452 0xc5c164415b850e)) (q (w 0x2ac188415b82b6 0xcc01f815b072e 0xfb4098807f011e 0xc5417882f70112) (w 0x54c0b4838902aa 0x4fc023830f0436 0x2ae1bf839b06e6 0xaec019827b0591))) (q (q (w 0xb440a880850546 0x73411582cf0452 0x54c0b4839507e2 0x15400681090736) (w 0x86c055805900b6 0x360b6830f006e 0xfc04682110441 0xc3c10d800d0122)) (q (w 0xe541158392806f 0xb24160829305a6 0x244019839b006e 0x3610d830f001a) (w 0x21410883f10729 0xe3c04a82ed0062 0xce006821b0652 0xcc04780310501)))) (q (q (q (w 0x86c194838f02d2 0x5541f14033801a 0xc601882ec806f 0xdc098403f8122) (w 0xbc4044808f00fe 0xe3c02383150062 0xcc1bf813b0652 0xfc1c4821b001a)) (q (w 0x86c0068329071e 0x340a9839a801b 0x6f420283c0801b 0xa3a018c38f0376) (w 0x5e420b403381ba 0xfe0f480cc806f 0x15613681c90331 0x99c14382910541))) (q (q (w 0x16e12683b480b3 0x28c0ca83010201 0x1fe127825102ee 0x7da042c1ff0269) (w 0x1cc0c880610312 0x24c01e80348113 0x33a01ac07300ea 0xc2401b403d815e)) (q (w 0xf6135803c80eb 0xdf203ac0750801 0xc401d408d827e 0x23e01883e88077) (w 0x2a03ec03100f9 0xc4004400b8062 0xe01880028013 0x6ba048c0310615)))))) (q (q (q (q (q (w 0xc407e40958062 0x17e018805e8157 0x6a057c0310179 0x26c062401b8062) (w 0xf6c12683c88063 0x1ba04dc3b906de 0x62c124805502f6 0x2c0cf40bd8406)) (q (w 0x6240df819281fb 0xa54133830d053e 0x51c18683ce8213 0xa5413682628263) (w 0xa5c1fd41358316 0x54e14a83fa82a3 0x69c004800b02dd 0xe520aac1830302))) (q (q (w 0x56e1eb83d502a6 0x2da0b7c1530725 0x854083417b8006 0xae40518283008e) (w 0x7c412a824f046a 0xe840af813b04ce 0xaa415883cb072a 0xb041618155058a)) (q (w 0x41e1ea83d702b6 0xfb417283e306f5 0x2a409d810105ee 0xe541e983a102be) (w 0x41c1eb815b058a 0x62c06382228203 0x216134808503fe 0x2e412a80a30195)))) (q (q (q (w 0x1cc030811b04ce 0xb7404283b5004a 0x4e417c82f705d2 0xd6c1d0815f0092) (w 0xad415883cb072a 0x40416282b30552 0x56c16082c302aa 0x39401a408587ae)) (q (w 0x28e01f80358196 0xb741f6802505ca 0xbe417b83b505d2 0xe8418a80a9026a) (w 0xef419b83cb07a6 0x21415583590092 0x56c162810107aa 0xf2a042c3c507ae))) (q (q (w 0x31e1eb83d5026a 0x3bc145817b04a9 0x99c1f1810902ee 0x63c06d8417052a) (w 0x57c012831505f2 0xf541ca83b50742 0xaa416282c10586 0x3fc063815b0562)) (q (w 0x39604283d7009a 0x394063805b07a5 0x504173405b810a 0x16c1ad80c7842e) (w 0x75a02dc085009a 0x21600180090016 0x57c1fd831d052e 0x46a072c393079e))))) (q (q (q (q (w 0xec190806b04b2 0x1ae0e281ad0352 0x632077c18b03a9 0x5c0f5410183fa) (w 0x3e413381b70306 0x73c0fe82bb01f6 0xf7411f839b057a 0x30c01d401787a2)) (q (w 0x42620881cb020f 0x4ec04680d70749 0x99c143807e81af 0x4241dc802501ae) (w 0x6fc116822700de 0xe6c19e823d046e 0x4261e883dd047e 0x3a209ac05907b9))) (q (q (w 0x1fc01d810f0536 0xf8c1f880d902d6 0x6fc09d80f904ce 0x8e41d282bb0102) (w 0x89c04181d30426 0xee4012813500de 0xe6c19e81090406 0x13c1e883dd047e)) (q (w 0x1fe02d80170792 0x20e1e4804f05f9 0xa2c20b81770641 0x100417c80db04ce) (w 0xf241ee807f01c6 0x1ba03fc05b002e 0xa9c11382910516 0x99c0e683f1054a)))) (q (q (q (w 0x1ba06cc33d00fa 0xf4411b8227026a 0xfc4040810681d3 0x18411382130236) (w 0x9409a807300de 0xcf407482030772 0xd7c1e883dd0736 0x5c1e4804d018e)) (q (w 0x94c00a80b68103 0xa2c0e18307036a 0x1cc030826707c6 0x20c10183b9004a) (w 0x36c20b81770102 0xabc15682f905d2 0x364071807f0802 0x13402780c706be))) (q (q (w 0x16c07f80170792 0x5e1e883dd0736 0xaa410f81010211 0x5fa030c3d103fa) (w 0x1ba03fc2690316 0xbfc15c80590432 0xba40c7808902ee 0x1240a0810305f2)) (q (w 0x1fc1dc802503fa 0x1f202cc3dd07a2 0x18403fc23d039a 0x7f402c835f043e) (w 0xaa41e8839b067a 0x80c0e080e880b3 0x24c04c406187a2 0xba407580ed00e6)))))))) (q (q (q (q (q (q (q (w 0x7bc05282f9007e 0xf8c046837d0802 0x36403083b9004a 0x13402780c706be) (w 0xf4400b80590792 0xcec1df839b07ba 0x81c0e0401780b6 0x874055403f843a)) (q (w 0x11407082fb0482 0x57c0b1815900da 0x8ac0fa82bd07fe 0x41c132404583fa) (w 0x8bc16681c5028e 0xac411b823d0382 0x9417181fa80b3 0xffc0b783ce80c3))) (q (q (w 0xe440e7804480e7 0x16c0398016808b 0x8ac1f8803a80e7 0x58c0b083930652) (w 0x5c039808182be 0x8741e1407380b6 0x112044c0e50107 0x13c04483ff02be)) (q (w 0x5c03880ff00e6 0x81c098404580b6 0x82a039c15503ca 0x1c4039805902fa) (w 0xacc15482b100b6 0xb0404283cf0726 0x16600b80450586 0x4cc02c804f0105)))) (q (q (q (w 0xad402d8393010a 0x5c02282c30582 0x7f40aa82b880b3 0x4cc035823880e7) (w 0xf1c1c882250532 0x1ae039822b05b2 0x4541db82e900c1 0xe8c18a806305f2)) (q (w 0x13414a80618456 0xacc15482b500d6 0x11416182c1058a 0x5c02c822b05b2) (w 0x17c0f5406380b6 0x87410f81fd02aa 0x8ac14a82d880bf 0x13c02f83c700d7))) (q (q (w 0x1c407f805900c6 0xb0415982a900b6 0x16600b80450586 0x7141c8804f0471) (w 0xca4164803b0202 0x57c0b181610726 0xb041618059059e 0x5e02d8017008a)) (q (w 0xd7c0bb80d707dd 0xe6c023804903ce 0x9401a80cc808b 0xb741f683b905ca) (w 0xbe417b824905d2 0xefc19d8045020a 0xd61e880a907ba 0x1bc1e881fd05fd))))) (q (q (q (q (w 0x1141138236808b 0xd61e881fd006a 0x62c0ee817700a9 0xf2404d804d0406) (w 0xf6c05483dd00b6 0xd2022c3d1002e 0x7f41cd833d00fe 0x94051403587a2)) (q (w 0xba416e82850772 0xbe417b82db017a 0xd7c0248141020a 0xd410f8219042a) (w 0xf6c05483d1008a 0x16c19d83bf07ba 0xb040a84025802e 0xfb412b824a806b))) (q (q (w 0x41417b82950386 0xe4c01a80850152 0x242022c31d079e 0xc0c09981ed0186) (w 0xad415482b3052a 0x11c01f814702de 0xf3401a8085008a 0xd618e8393079e)) (q (w 0xfe01a81fd01c1 0xf341e1804d0089 0x5c01f806b008b 0x18402ac05b004a) (w 0x1141ff82c50566 0x16c00b8025007e 0x13402a83c6808b 0x9400b803f008a)))) (q (q (q (w 0x16c012808100b6 0xd601a83c2807f 0xc004817105e5 0x11610e81fd015e) (w 0xb040228295078d 0xd411583ff05b2 0xb4a01ac04f063a 0x11602282c1052e)) (q (w 0xe641c8822b0432 0x13c01a815f0726 0x16c00b8025007e 0x57c0358369002f) (w 0xdbc1b6836706c2 0x3ec05a4017802e 0x2fc130802b004b 0xad40a94035856e))) (q (q (w 0x2fc0af81230226 0xf541eb8017072a 0x48c09782d6807f 0x382026c0bf02be) (w 0xfac18f82cb042a 0x87c070405583fa 0x8bc00e405983fa 0x48c02681190226)) (q (w 0x3ba00ec0bf02be 0x1a401e405b8406 0x3da01ec123017e 0x1d41dc405f826e) (w 0x6c02f803d07b6 0x5c1cd83dd07a2 0xb4020823a807b 0x48c05f83e10056)))))) (q (q (q (q (q (w 0x1ba00dc01b04de 0xc4c00d82ff044e 0xf41e481fd04de 0xe6c1ee83d1017e) (w 0x6e01f801700e2 0xd5200ec01d0725 0x5041c4837303b6 0x8ac026813b027e)) (q (w 0x154137809c8057 0x1641aa80490206 0x74115804d0056 0x5c00d803f00e2) (w 0xdc0cb8396805b 0xe4420082f901b6 0x16c1c6802b005a 0x1c400e822b009a))) (q (q (w 0x7601f801b002e 0x6c00e80770731 0xa401d4017802e 0x7e420181148037) (w 0x7603382050456 0xc004800b0371 0xb0c11882d28057 0x7ac00980d0805b)) (q (w 0xa4073803a8027 0x8fc134841101be 0x49c05f81188053 0x941388116806f) (w 0xe6c033820100a6 0x19406a402587a2 0x8f201ec12502ba 0xa40178041009e)))) (q (q (q (w 0x941e4807b067a 0x1e41eb803d0192 0xf440338125001e 0xa61cd801706a2) (w 0x2e41dc83f90035 0xb741f680cb051a 0xf6c054810505ee 0xcf41eb803d0052)) (q (w 0xf24023807b0046 0x19c0078079004a 0xd441cd812507a2 0x9c03e401b802e) (w 0x1ec00d836f006e 0x4941e88067067a 0x10541cd801706a2 0x6e00b835107a2))) (q (q (w 0x6a006c00d06a9 0xe5400b834b0116 0xe4417d80448047 0x8ac10280e1009e) (w 0x8c00b83930686 0x1ac1a440258036 0x8c012815f081e 0xe6200dc01b002e)) (q (w 0x5c1a783cf003a 0x5e00d83d507ba 0xafc08580b101a1 0x34400c81ea8037) (w 0x42c059801a8033 0x2400180fc8037 0x6e15f801a803b 0x8e078811d0225))))) (q (q (q (q (w 0x96123827f0141 0x6a013c0170701 0x6c2014c0f500ae 0x1062017c2e5050a) (w 0xa01ac26f006a 0xb8201bc2870516 0x10841ee403d829e 0xb7a01fc399023a)) (q (w 0x5c1c2404185b6 0xa14020403f807e 0x57c181803e8083 0x1c0008005036e) (w 0x61948021003e 0xfa002c267007d 0x90c01f4007847e 0x8614a803e803f))) (q (q (w 0xfa022c25d007d 0x99401f404784be 0x136136803e8093 0xfa027c26b007d) (w 0x2fc01f405384de 0x15e122803e80ab 0xfa02cc291007d 0x30401f405b8316)) (q (w 0x18612d803e80bf 0xfa031c0c3007d 0xc6c01f406585d6 0x1ae203803e80d3) (w 0xea01ac035007d 0x4047403b8002 0x1c6000807c807f 0x68a039c00102e5)))) (q (q (q (w 0x40ba40758002 0x1e6000820880ef 0xaea000c0010129 0x84169407b839e) (w 0x1fe10b814a80fb 0x48c0c280710069 0x474210403580aa 0xf5c1ca80170706)) (q (w 0x42c0b2810c8103 0x22610f80808107 0x202045c21d0101 0x8a4040408d8456) (w 0x2461198080811f 0x202049c1c90101 0x80c0404095839a 0x26e10280808133))) (q (q (w 0x20204ec1fd0101 0x89c04040a18432 0x29611e80808147 0x202054c2390101) (w 0x15406740818476 0x662027c04f0166 0x61a055c05b0132 0xaea057c19b02ce)) (q (w 0x1415040b181e2 0xbc02c83db050e 0x12c1f38304805f 0x4dc0a7835f042e) (w 0x18c01140b385c2 0x25403880010047 0xf44078811d0166 0xf2400b839b070e))))))) (q (q (q (q (q (q (w 0x2bc0554063800a 0x24c026809900b6 0x29c17a837c80b7 0xf41af804b03ba) (w 0x47402d83b902f2 0x5c1cd838707a2 0xf61e4806307b6 0x8e1cd80710045)) (q (w 0x854045802f00dd 0x27404080a50146 0xdf4170813707a2 0xe1c1cd811d05ea) (w 0x2017c03d002e 0x47401780950046 0xe6c1c383d101e2 0x1441384023802e))) (q (q (w 0x104c0338149001e 0x26c1cd80f10242 0xd4400b838707a2 0xfc1e4400f8046) (w 0xbe0a682e08047 0x8c0e381ab0151 0xb417782d9044a 0xf2401083c3011a)) (q (w 0xb6047807c8047 0x104a01ec14502ad 0xe6c02a83d101e2 0x24c152403f8256) (w 0xd601a839a8097 0x2940458025051d 0x2b402e81b70176 0x73c04e80290036)))) (q (q (q (w 0x47c1ed807f0792 0xe6c1dc837d01e2 0xd41cd811f009e 0xa7401c80008037) (w 0x47c01f801b012a 0x6e01a839b01e2 0x6038812d0001 0x404a8053054d)) (q (w 0x47c01783d10036 0xd7c09e839b01e2 0xe6c08f803c8003 0x53c07b40018002) (w 0x122000c39b0002 0x4740b5401b828e 0xdcc00b8371010e 0x17c032801a804b))) (q (q (w 0x274179401b80ae 0xc00481708053 0xafc03d402f8016 0xe60a68024806b) (w 0xb1a012c2890049 0x10c038403d81ba 0x5e00b8386807f 0x5c000800f06dd)) (q (w 0x3e04483588003 0xd6200bc02d0001 0x234000402d829e 0x10609f80408087) (w 0x2027c2c10001 0x8400040518586 0x1560af80008043 0x202dc1610001))))) (q (q (q (q (w 0xb64000405f82c6 0x19616a800080c7 0x51a000c2d30001 0x16400080490086) (w 0x134025401f803e 0x15e02b809e80b3 0xafc02b81e30105 0xb4006406781e6)) (q (w 0xc406280670342 0x194000805b041a 0xcc01c400d8042 0x18c04882a302d2) (w 0x13c00580c500b6 0x14010800d00a2 0x112006c0210356 0x1440278031805e))) (q (q (w 0x24400040678562 0x340d582a500ce 0x1340ce400d8042 0xb40b6406f8126) (w 0xee02d803a805b 0xae028804f0055 0xc603380170061 0x14c00080910549)) (q (w 0x12e13b804a80b7 0xb8201dc05f0075 0x14c006405f8072 0x84018804900cf) (w 0xc0048077005e 0x1c60d980a10016 0x17c01980050089 0x2c004807700e2)))) (q (q (q (w 0x840d98003005e 0xfc0b540458142 0x1bc0a3806b053a 0x42c03c8011002a) (w 0x7840e881df0036 0x3c4058803503c6 0x9f415f8021023a 0x1a2008c04504f6)) (q (w 0x44022806b00ce 0x134030801e802b 0x6e00a804504fa 0x64006812901a5) (w 0x15c03a805d0026 0xafc0a3809d039e 0x4c025800c8027 0x8400a801b008e))) (q (q (w 0x11413d827d050e 0x74415d40118022 0x4407a827b057e 0xc2008c04504fa) (w 0x2003c007050e 0x2440d9803304fa 0x5a2009c021054a 0x25400980390076)) (q (w 0x6cc0038021054a 0x8402c40078042 0x34088802c8027 0x9f400f81a100ca) (w 0x4401081b3034a 0x46009800700a6 0x2c00480770091 0x5a009c003005e)))))) (q (q (q (q (w 0x340098015841e 0x6cc008803300be 0x1c02980050042 0x1e13982a4800b) (w 0xd9c006c0430001 0x10c014401180b6 0x9e413e80108027 0x75a008c1b30066)) (q (w 0xc00580090026 0x44001c025005e 0xa008c0a10366 0xe02001c0a10366) (w 0xf413a8005800a 0xa0c10a80010086 0x6cc019827904fa 0x4400780030286))) (q (q (w 0x8c0bc81d88003 0x60008283042a 0xe028804f0039 0xc010800d0765) (w 0xf32000c0010366 0x6cc000802b001a 0x15403640018042 0x7ec04d8063012e)) (q (w 0x24017804303e6 0x2403980850007 0x8400a80370016 0x60d98001050e) (w 0x1e0008093000d 0x12c1b380410009 0x1c1e68001042a 0x540d98085004a)))) (q (q (w 0x14402780028003 0x6cc000800d0566 0x10c01340018042 0x4151400380c6) (w 0x18a000c0210152 0x10c1c940058042 0x2004c055000f 0x601d8009012a)) (w 0x1600080070009 0x840b5811d0005 0x50002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2112112 : (runProg 5 (evenMask 217) (s2112112,get4 s2112112 0) p2112112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h28 h56 h58 h59 h60 h62 h64 h80 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u59 Z3057 59) 60) 64)
  have u44 := (R u64 (R u60 (R u59 Z3058 59) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2112112 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2253,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z629,(R u101 Z2742 101),Z629,Z629⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3653,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1755,(R Z4026 u43 43),Z1755,Z1755⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2370,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,(R (R u120 (R Z2907 u88 88) 120) u128 128),Z859,Z859⟩,⟨Z1423,Z3877,Z1423,Z1423⟩,⟨(R u101 Z1896 101),(R Z4058 u48 48),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z2519 121),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z958,(R u121 Z3142 121),Z958,Z958⟩,⟨(R u62 Z1519 62),Z3940,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2048,(R Z4131 u63 63),Z2048,Z2048⟩⟩,⟨⟨Z493,(R Z2644 u123 123),Z493,Z493⟩,⟨(R Z1126 u88 88),Z3339,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u96 Z1588 96),(R Z3982 u27 27),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2148⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2267,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z697,(R u120 Z2783 120),Z697,Z697⟩,⟨Z1330,Z3713,Z1330,Z1330⟩,⟨Z1765,(R Z4034 u27 27),Z1765,Z1765⟩⟩,⟨⟨Z185,Z2411,Z185,Z185⟩,⟨Z879,(R u121 Z2931 121),Z879,Z879⟩,⟨(R u96 Z1431 96),(R Z3906 u27 27),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u101 Z1932 101),Z4084,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z452,(R (R (R Z2562 u49 49) u52 52) u58 58),Z452,Z452⟩,⟨Z970,(R u121 Z3150 121),Z970,Z970⟩,⟨(R u96 Z1529 96),(R Z3952 u43 43),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u120 Z2054 120),(R Z4139 u63 63),(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z535,Z2676,Z535,Z535⟩,⟨(R Z1177 u88 88),Z3437,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R Z3992 u48 48),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,Z2166⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z2317 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z704 u80 80),(R u120 Z2833 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1372,Z3780,Z1372,Z1372⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z4041 u27 27),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨Z287,Z2420,Z287,Z287⟩,⟨Z904,(R u121 Z2939 121),Z904,Z904⟩,⟨(R (R Z1470 u25 25) u61 61),Z3920,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u101 Z1937 101),(R Z4102 u63 63),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z469,Z2589,Z469,Z469⟩,⟨(R Z1021 u88 88),Z3257,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u96 Z1540 96),(R Z3959 u63 63),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u121 Z2100 121),(R (R Z4146 u43 43) u63 63),(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z546,Z2683,Z546,Z546⟩,⟨(R u121 Z1265 121),Z3563,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3999,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2201⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2356,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z782 u32 32) u48 48),Z2850,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1392 u123 123),Z3866,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1865,(R (R Z4045 u27 27) u51 51),Z1865,Z1865⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2485 u80 80) u128 128),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z917,(R u121 Z2944 121),Z917,Z917⟩,⟨Z1506,Z3928,Z1506,Z1506⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4113 u63 63),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z483,Z2627,Z483,Z483⟩,⟨(R Z1074 u69 69),(R (R Z3262 u123 123) u128 128),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u96 Z1583 96),(R Z3972 u43 43),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z4153 u51 51),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R Z595 u80 80),(R u101 Z2729 101),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u121 Z1276 121),Z3569,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1726,(R Z4009 u43 43),Z1726,Z1726⟩,(R Z2221 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2254,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z635,Z2753,Z635,Z635⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3658,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1758,(R Z4027 u48 48),Z1758,Z1758⟩⟩,⟨⟨Z141,(R Z2379 u126 126),Z141,Z141⟩,⟨Z864,(R (R u120 (R Z2909 u88 88) 120) u128 128),Z864,Z864⟩,⟨(R u96 Z1425 96),Z3879,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u101 Z1899 101),(R Z4060 u51 51),(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R u121 Z2525 121),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z961,(R u121 Z3143 121),Z961,Z961⟩,⟨(R u62 Z1520 62),(R Z3943 u27 27),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u120 Z2051 120),(R Z4132 u43 43),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z523,(R Z2645 u123 123),Z523,Z523⟩,⟨(R Z1128 u88 88),Z3382,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u96 Z1589 96),Z3986,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2150⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2273 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z698,(R u120 Z2791 120),Z698,Z698⟩,⟨Z1338,Z3756,Z1338,Z1338⟩,⟨Z1799,(R Z4037 u27 27),Z1799,Z1799⟩⟩,⟨⟨Z186,Z2414,Z186,Z186⟩,⟨Z882,(R u121 Z2932 121),Z882,Z882⟩,⟨Z1434,Z3908,Z1434,Z1434⟩,⟨(R u101 Z1933 101),Z4086,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z453,(R (R (R Z2563 u49 49) u52 52) u58 58),Z453,Z453⟩,⟨(R (R Z994 u28 28) u52 52),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1534,(R Z3953 u48 48),Z1534,Z1534⟩,⟨Z2055,(R (R Z4140 u43 43) u48 48),Z2055,Z2055⟩⟩,⟨⟨Z538,Z2677,Z538,Z538⟩,⟨Z1183,Z3469,Z1183,Z1183⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z3993,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,Z2167⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2325,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z710 7),(R u120 Z2834 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1389 u123 123),Z3783,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z4042 u27 27) u43 43),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨Z288,Z2463,Z288,Z288⟩,⟨Z905,(R u121 Z2940 121),Z905,Z905⟩,⟨Z1495,Z3922,Z1495,Z1495⟩,⟨(R u101 Z1939 101),(R Z4106 u43 43),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z470,Z2590,Z470,Z470⟩,⟨(R Z1022 u88 88),(R (R Z3258 u123 123) u128 128),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z1551 u126 126),Z3961,(R Z1551 u126 126),(R Z1551 u126 126)⟩,⟨(R u121 Z2102 121),(R Z4147 u48 48),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R u120 Z2685 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),Z3564,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4000 u27 27),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2217 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R u120 Z2888 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1393 u123 123),Z3873,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1869,(R (R Z4049 u27 27) u63 63),Z1869,Z1869⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2486 u80 80) u128 128),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z945,(R (R u121 Z2945 121) u123 123),Z945,Z945⟩,⟨(R u62 Z1507 62),(R Z3937 u63 63),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4115,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z485,Z2630,Z485,Z485⟩,⟨(R Z1075 u69 69),Z3333,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u96 Z1584 96),(R Z3973 u48 48),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z4157 u63 63),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R Z597 u80 80),(R u101 Z2732 101),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u121 Z1277 121),Z3570,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1749,(R Z4010 u48 48),Z1749,Z1749⟩,(R Z2222 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z651 u69 69),(R u62 Z2771 62),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3710,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1761,(R Z4029 u51 51),Z1761,Z1761⟩⟩,⟨⟨Z161,(R Z2380 u126 126),Z161,Z161⟩,⟨Z875,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z875,Z875⟩,⟨(R u96 Z1426 96),Z3881,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u101 Z1901 101),(R Z4064 u63 63),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z2529 121),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z964,(R u121 Z3144 121),Z964,Z964⟩,⟨(R u96 Z1527 96),Z3947,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2052,(R Z4133 u48 48),Z2052,Z2052⟩⟩,⟨⟨Z526,(R Z2646 u123 123),Z526,Z526⟩,⟨(R u7 Z1135 7),Z3388,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u96 Z1633 96),Z3989,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2164⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z2304 101),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z701 u80 80),(R u120 Z2792 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1339,Z3763,Z1339,Z1339⟩,⟨Z1813,(R Z4038 u27 27),Z1813,Z1813⟩⟩,⟨⟨Z189,Z2415,Z189,Z189⟩,⟨Z892,(R u121 Z2933 121),Z892,Z892⟩,⟨(R u96 Z1437 96),Z3914,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u101 Z1934 101),(R Z4088 u43 43),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z456,(R (R (R Z2565 u49 49) u52 52) u58 58),Z456,Z456⟩,⟨(R (R Z996 u28 28) u52 52),Z3251,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u96 Z1537 96),Z3954,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u120 Z2057 120),(R Z4141 u43 43),(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z540,(R u120 Z2679 120),Z540,Z540⟩,⟨Z1194,Z3512,Z1194,Z1194⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R Z3994 u51 51),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,Z2168⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2329,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z745 71),(R u120 Z2837 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1390 u123 123),Z3830,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z4043 u27 27) u48 48),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z2482 u128 128),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z906,(R u121 Z2941 121),Z906,Z906⟩,⟨Z1496,(R Z3924 u43 43),Z1496,Z1496⟩,⟨Z1957,(R Z4107 u48 48),Z1957,Z1957⟩⟩,⟨⟨Z472,Z2591,Z472,Z472⟩,⟨Z1023,(R (R Z3259 u123 123) u128 128),Z1023,Z1023⟩,⟨Z1553,(R Z3963 u27 27),Z1553,Z1553⟩,⟨(R u121 Z2106 121),(R (R Z4148 u48 48) u51 51),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u120 Z2686 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1271 121),Z3566,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4004,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2219 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2366,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),(R u120 Z2897 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1421 96),Z3875,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z1870,Z4052,Z1870,Z1870⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2487 u80 80) u128 128),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z948,(R u121 Z2980 121),Z948,Z948⟩,⟨(R u62 Z1510 62),(R Z3938 u63 63),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4118 u48 48),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z486,(R Z2641 u123 123),Z486,Z486⟩,⟨Z1076,Z3335,Z1076,Z1076⟩,⟨(R u96 Z1585 96),(R Z3975 u51 51),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z4161 u51 51) u63 63),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R Z598 u80 80),(R u101 Z2734 101),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1282,Z3589,Z1282,Z1282⟩,⟨Z1750,(R Z4016 u63 63),Z1750,Z1750⟩,Z2250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2260,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z652,(R u120 Z2780 120),Z652,Z652⟩,⟨(R (R Z1313 u25 25) u58 58),Z3712,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨Z1763,(R Z4033 u63 63),Z1763,Z1763⟩⟩,⟨⟨Z184,Z2409,Z184,Z184⟩,⟨Z877,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z877,Z877⟩,⟨Z1428,Z3896,Z1428,Z1428⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4080,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z440,(R u121 Z2532 121),Z440,Z440⟩,⟨Z969,(R u121 Z3149 121),Z969,Z969⟩,⟨(R u96 Z1528 96),Z3950,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u120 Z2053 120),(R Z4135 u51 51),(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩,⟨⟨Z529,(R u120 Z2674 120),Z529,Z529⟩,⟨(R u71 Z1174 71),Z3433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z3991 u43 43),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,Z2165⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z2310 101),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z702 u80 80),(R Z2804 u126 126),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1369,Z3778,Z1369,Z1369⟩,⟨Z1814,(R Z4040 u27 27),Z1814,Z1814⟩⟩,⟨⟨Z190,Z2418,Z190,Z190⟩,⟨Z894,(R u121 Z2934 121),Z894,Z894⟩,⟨(R (R Z1469 u25 25) u61 61),Z3916,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u101 Z1936 101),Z4092,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z459,Z2588,Z459,Z459⟩,⟨(R Z1018 u88 88),Z3253,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u96 Z1538 96),(R Z3955 u51 51),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u121 Z2093 121),(R (R Z4142 u43 43) u51 51),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z541,(R u120 Z2680 120),Z541,Z541⟩,⟨(R (R Z1206 u32 32) u56 56),Z3550,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3998 u63 63),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2169⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u62 Z2348 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z748 71),Z2843,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1391 u123 123),Z3861,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z1849,(R Z4044 u27 27),Z1849,Z1849⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2484 u80 80) u128 128),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z911,(R u121 Z2943 121),Z911,Z911⟩,⟨Z1500,(R Z3925 u48 48),Z1500,Z1500⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4109 u51 51),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z476,Z2593,Z476,Z476⟩,⟨Z1058,(R (R Z3260 u123 123) u128 128),Z1058,Z1058⟩,⟨(R u96 Z1580 96),Z3964,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2112,(R (R Z4152 u48 48) u63 63),Z2112,Z2112⟩⟩,⟨⟨(R Z593 u80 80),(R u120 Z2692 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u121 Z1274 121),Z3568,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1712,Z4007,Z1712,Z1712⟩,(R Z2220 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2368,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R (R u120 Z2906 120) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1422,Z3876,Z1422,Z1422⟩,⟨(R u101 Z1889 101),Z4055,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z2516 121),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z952,(R u121 Z2982 121),Z952,Z952⟩,⟨(R u62 Z1518 62),Z3939,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2011,(R Z4130 u63 63),Z2011,Z2011⟩⟩,⟨⟨Z487,(R Z2642 u123 123),Z487,Z487⟩,⟨(R Z1124 u88 88),Z3337,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u96 Z1586 96),(R Z3979 u63 63),(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2144⟩,⟨⟨Z599,(R u101 Z2736 101),Z599,Z599⟩,⟨Z1288,Z3620,Z1288,Z1288⟩,⟨Z1752,(R Z4017 u27 27),Z1752,Z1752⟩,Z2251⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2112112 ok2112112)
