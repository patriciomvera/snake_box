import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2482749 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 12080242740) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 59927477755949) (lf 14430150867) (lf 139104127639781)) (node (node (lf 1269911) (lf 14362001487) (lf 1269911) (lf 1269911)) (lf 12148162724) (lf 123709622493385) (lf 16577650871)) (node (lf 120409073885339) (lf 140200686117039) (lf 53332690034719) (lf 3252619)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 130307497435301) (lf 10469212167))) (node (node (node (lf 10268844169) (lf 117659958689846) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 121510599237843) (lf 110621361574202983892762670)) (node (node (lf 12147957909) (lf 138552693194836) (lf 12147957909) (lf 12147957909)) (lf 1107989974220161174) (lf 14832853147) (lf 17114816747)) (node (lf 8117288054694580748428) (lf 140750441922720) (lf 140202699579551) (lf 3244315)) (node (lf 15369347237) (lf 1925327) (lf 8781695141208057757862) (lf 102264782405656))) (node (node (node (lf 647185) (lf 138550948364346) (lf 647185) (lf 647185)) (lf 16040583343) (lf 4353854988144777674774) (lf 1007667)) (node (node (lf 14429659287) (lf 139654889193596) (lf 14429659287) (lf 14429659287)) (lf 855786745484361882) (lf 53332555702301) (lf 139105000063196)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 141302345474257) (lf 3277119)) (node (lf 11879637129) (lf 15906480325) (lf 15638257893) (lf 102265050841116))) (node (node (node (lf 5436088337) (lf 14362001475) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 5973401625) (lf 2023543)) (node (lf 720660063086346376) (lf 11658900734477227884572) (lf 123709890928797) (lf 9445881521099733975230)) (node (lf 123705863954589) (lf 117661570236615) (lf 15772459235) (lf 3293521)) (node (lf 58827831877675) (lf 5436448841) (lf 9224444023324234498218) (lf 12886310956)))) (node (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 3984766962290204639244) (lf 1761491) (lf 139104127590573)) (node (node (lf 945853788618670228) (lf 15301640271) (lf 945853788618670228) (lf 945853788618670228)) (lf 12148048020) (lf 1008925627905638600) (lf 8389615723)) (node (lf 981886983952629915) (lf 140200551866551) (lf 69825364451415) (lf 3350935)) (node (lf 6644129827) (lf 8560262142083443753096) (lf 1044961022799544484) (lf 12482723847))) (node (node (node (lf 109961364504713) (lf 138550679928886) (lf 109961364504713) (lf 109961364504713)) (lf 7449468971) (lf 121510599237781) (lf 1144045712696787118)) (node (node (lf 14295670933) (lf 126458199326806) (lf 14295670933) (lf 14295670933)) (lf 450585) (lf 9224371956933029675162) (lf 16846119099)) (node (lf 990879889489035404) (lf 565315) (lf 1843297) (lf 3309861)) (node (lf 56628003266595) (lf 5436448837) (lf 1908841) (lf 10201194520))) (node (node (node (lf 1302673) (lf 1572943) (lf 1302673) (lf 1302673)) (lf 1369121227842879504) (lf 9076770979996205891734) (lf 549504032302579762)) (node (lf 12282224791) (lf 1126002723126591642) (lf 68725718556701) (lf 69827243663423)) (node (lf 14966579351) (lf 125907840344261) (lf 8302034753247350751392) (lf 3227973)) (node (lf 15637815461) (lf 15906480269) (lf 1925227) (lf 10469629980))) (node (node (node (lf 14026940557) (lf 16912449603) (lf 14026940557) (lf 14026940557)) (lf 12550840499) (lf 5973385289) (lf 974903)) (node (lf 972865490711117960) (lf 69823216705583) (lf 139103053717709) (lf 141304359002337)) (node (lf 88521223381137) (lf 44535120453701) (lf 55531981545509) (lf 3211615)) (node (lf 102816082665643) (lf 5436416017) (lf 7315742765) (lf 116559775957036)))) (node (node (node (node (lf 73735) (lf 139650057355316) (lf 73735) (lf 73735)) (lf 130304007577765) (lf 51132995624981) (lf 1135037413930401964)) (node (node (lf 46731190542357) (lf 16912449615) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680279) (lf 1794139) (lf 8523833435)) (node (lf 18143888187405) (lf 140200551833759) (lf 123710025195735) (lf 3162383)) (node (lf 55528894275619) (lf 745551) (lf 4353927054535982596166) (lf 14362001415))) (node (node (node (lf 42334217805837) (lf 109963645616186) (lf 42334217805837) (lf 42334217805837)) (lf 11879702699) (lf 972894631594852500) (lf 60480388137008)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 34638710399019) (lf 53332555816989) (lf 68727664771132)) (node (lf 6375612447) (lf 1613893) (lf 53332555735073) (lf 3195179)) (node (lf 12282355879) (lf 7315497029) (lf 860263) (lf 123155503644696))) (node (node (node (lf 1695903) (lf 15033958496) (lf 1695903) (lf 1695903)) (lf 12953460909) (lf 53332287348821) (lf 2023603)) (node (lf 2214797335) (lf 33539064438813) (lf 123709890978005) (lf 572024230804963390)) (node (lf 53328528793629) (lf 125358017413317) (lf 9445746396616225063072) (lf 3342663)) (node (lf 127554490237064) (lf 778319) (lf 7449960491) (lf 123155772080156))) (node (node (node (lf 11879587985) (lf 117661166649416) (lf 11879587985) (lf 11879587985)) (lf 1532083) (lf 6510288921) (lf 7986798679)) (node (lf 1270046982769180699) (lf 11732412989545260630046) (lf 9298167940976811344076) (lf 141304291885280)) (node (lf 123705863938193) (lf 3837319128084159971336) (lf 468429893160960036) (lf 3178861)) (node (lf 102266259734699) (lf 123709085524113) (lf 7315693613) (lf 126455380754476)))) (node (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 414379549934632980) (lf 8523735143)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 4501428942933745877018) (lf 17114833147)) (node (lf 3394471143134332092428) (lf 141300197744801) (lf 140202833862815) (lf 3293455)) (node (lf 55528894275589) (lf 1695949) (lf 131407277777123) (lf 85772107743256))) (node (node (node (lf 112160656195725) (lf 117660227125306) (lf 112160656195725) (lf 112160656195725)) (lf 12819226795) (lf 52232641372183) (lf 974931)) (node (node (lf 47832447000599) (lf 138553766936676) (lf 47832447000599) (lf 47832447000599)) (lf 4501284810151336165402) (lf 53332555767885) (lf 141304224768221)) (node (lf 10805829787) (lf 46734143692805) (lf 436899747296051232) (lf 3211569)) (node (lf 126456052433063) (lf 14832771277) (lf 7047258185) (lf 139648178307096))) (node (node (node (lf 2214731785) (lf 17047224446) (lf 2214731785) (lf 2214731785)) (lf 864788446912544912) (lf 53332287348809) (lf 1859795)) (node (lf 119307280507029) (lf 68723570810925) (lf 121510733455517) (lf 141304358887615)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 6778806307) (lf 3260747)) (node (lf 32438747504683) (lf 1827023) (lf 16846266603) (lf 139648446742556))) (node (node (node (lf 1237141) (lf 138551887888456) (lf 1237141) (lf 1237141)) (lf 4094074901) (lf 119311441764505) (lf 17114783959)) (node (lf 102815008792731) (lf 140200686117051) (lf 9298167940976408625308) (lf 3162371)) (node (lf 123708011454617) (lf 128107668906183) (lf 130307497681093) (lf 3252619)) (node (lf 26941055131685) (lf 1728595) (lf 68726792429645) (lf 102266661453876))))) (node (node (node (node (node (lf 1409359877) (lf 13893009460) (lf 1409359877) (lf 1409359877)) (lf 33538124849165) (lf 14698586323) (lf 130307900350637)) (node (node (lf 1466519) (lf 14362992726) (lf 1466519) (lf 1466519)) (lf 12148162708) (lf 123709622493337) (lf 1144050110474928310)) (node (lf 12550660251) (lf 140200686117023) (lf 69825498701911) (lf 3285391)) (node (lf 2885984291) (lf 8560226109437932765320) (lf 1062977070778040516) (lf 11543085063))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 121510330785989) (lf 140203773485287)) (node (node (lf 14295441557) (lf 139652204838996) (lf 14295441557) (lf 14295441557)) (lf 1107986125593821334) (lf 14967070931) (lf 17114816731)) (node (lf 990879889489084564) (lf 1153027620231053472) (lf 8265145767599913156766) (lf 3178785)) (node (lf 15369412773) (lf 1925339) (lf 9076843046387410583718) (lf 12886147096))) (node (node (node (lf 647199) (lf 139650460008506) (lf 647199) (lf 647199)) (lf 1450033) (lf 9076798002144061571270) (lf 811091)) (node (lf 100615985504407) (lf 1126004372998078634) (lf 68725987057693) (lf 140754468831452)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 141302345474209) (lf 3350935)) (node (lf 15637815463) (lf 13758931085) (lf 15638257865) (lf 12886179868))) (node (node (node (lf 5436219409) (lf 15033172035) (lf 5436219409) (lf 5436219409)) (lf 3959873587) (lf 53332287332425) (lf 1040503)) (node (lf 972865490711134356) (lf 1564735) (lf 139103322218701) (lf 9445881521099197104318)) (node (lf 106113677910169) (lf 126457663258823) (lf 15772475619) (lf 3342673)) (node (lf 32438747488291) (lf 6510223437) (lf 1941613) (lf 109962706092076)))) (node (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 97318390292645) (lf 1794259) (lf 130307497500845)) (node (node (lf 1220629) (lf 15302516836) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 977398781112287384) (lf 8389615707)) (node (lf 1286173) (lf 140200551866543) (lf 69825364418591) (lf 3178761)) (node (lf 1351717) (lf 647245) (lf 1062975421309026468) (lf 1572871))) (node (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 121510330671253) (lf 1144045712428351662)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 434201) (lf 1810525) (lf 2072701)) (node (lf 1302559) (lf 581699) (lf 53332690051153) (lf 3211559)) (node (lf 56628540137507) (lf 6241787981) (lf 7047274597) (lf 13892780056))) (node (node (node (lf 1433745) (lf 1695936) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 9076798002144061472918) (lf 2056439)) (node (lf 14429905047) (lf 33539064504365) (lf 68725718491165) (lf 69826438225983)) (node (lf 14966841503) (lf 125908377215173) (lf 9445746397716005191840) (lf 3211591)) (node (lf 96768164659336) (lf 1695823) (lf 7315742819) (lf 13892812828))) (node (node (node (lf 10805715081) (lf 13422420040) (lf 10805715081) (lf 10805715081)) (lf 1482931) (lf 5973385241) (lf 8523800679)) (node (lf 1269787) (lf 69823216705567) (lf 121510330736797) (lf 141304359002305)) (node (lf 106113677893785) (lf 40136939708425) (lf 59930162274341) (lf 3277151)) (node (lf 129204361732267) (lf 6510223377) (lf 68726792478821) (lf 117659287601196)))) (node (node (node (node (lf 188423) (lf 102266795671606) (lf 188423) (lf 188423)) (lf 792728653582860428) (lf 46734814781461) (lf 1957999)) (node (node (lf 46732801155093) (lf 16913129596) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 6376104027) (lf 8523833403)) (node (lf 51131384602653) (lf 9371810785588751483038) (lf 140202833862875) (lf 3211535)) (node (lf 29140078338053) (lf 876623) (lf 4353927054535982596134) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 12482895930) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 990909030104334484) (lf 60480119504944)) (node (node (lf 954862087519273109) (lf 138553498501216) (lf 954862087519273109) (lf 954862087519273109)) (lf 2287666513556575436826) (lf 68725718605909) (lf 563017030879117372)) (node (lf 4228112407) (lf 46734412161093) (lf 436900847076180048) (lf 3309867)) (node (lf 15503581351) (lf 7315628109) (lf 7047274569) (lf 125354526933016))) (node (node (node (lf 1695919) (lf 15302393956) (lf 1695919) (lf 1695919)) (lf 11879686289) (lf 48934106603593) (lf 2056419)) (node (lf 18143619751945) (lf 68723570860077) (lf 139103322218715) (lf 572024230268092478)) (node (lf 53328528793625) (lf 125358554316997) (lf 1859683) (lf 3162443)) (node (lf 127555161342088) (lf 909391) (lf 4501501009324950700074) (lf 125354795368476))) (node (node (node (lf 14027071633) (lf 123158724870216) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 5973286937) (lf 7986798647)) (node (lf 1270064574955225115) (lf 106115691405495) (lf 8265136760400524181660) (lf 141304291885248)) (node (lf 123708011454621) (lf 3837319128084159954952) (lf 486445941139210276) (lf 3211631)) (node (lf 128654538801323) (lf 1008921229322191048) (lf 8389501005) (lf 138550008840236)))) (node (node (node (node (lf 40133852209157) (lf 12214460470) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693858444) (lf 396363501956268052) (lf 7449927727)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 135802505322663) (lf 14967087323) (lf 16980599019)) (node (lf 88521223397525) (lf 141300197630113) (lf 140202699612375) (lf 3326223)) (node (lf 10773132750418740527108) (lf 1794253) (lf 131407143526599) (lf 94568200896536))) (node (node (node (lf 112161729937549) (lf 123157785346106) (lf 112161729937549) (lf 112161729937549)) (lf 16040452267) (lf 4353854988144777773126) (lf 974899)) (node (node (lf 47832447049751) (lf 139653278580836) (lf 47832447049751) (lf 47832447049751)) (lf 4501275802401721630746) (lf 68725987057749) (lf 1153060609606910172)) (node (lf 10805829783) (lf 55530236715013) (lf 123710025212113) (lf 3326257)) (node (lf 11879637157) (lf 15906513101) (lf 7047258185) (lf 94568469331996))) (node (node (node (lf 3288473609) (lf 13422362691) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 6510288983) (lf 1859763)) (node (lf 88520954929289) (lf 68723570810909) (lf 139103053766813) (lf 140204578693311)) (node (lf 10625473221738958618640) (lf 98531217785703672605851654) (lf 7181492323) (lf 3293515)) (node (lf 58827026571307) (lf 1958095) (lf 15906726059) (lf 98967589650476))) (node (node (node (lf 1269909) (lf 139651399532616) (lf 1269909) (lf 1269909)) (lf 3557072917) (lf 123709622509769) (lf 17114783927)) (node (lf 120407194837147) (lf 106115691372719) (lf 1826911) (lf 3187075)) (node (lf 123708011454609) (lf 128106595147913) (lf 125909316706469) (lf 3187075)) (node (lf 33538393350187) (lf 5839167571) (lf 68726792429613) (lf 12886376500))))) (node (node (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (lf 59927477723173) (lf 1745107) (lf 139104127639725)) (node (node (lf 1728663) (lf 15033172047) (lf 1728663) (lf 1728663)) (lf 99517749035156) (lf 119311307448473) (lf 2056315)) (node (lf 120409073901723) (lf 105015911309487) (lf 53332690001951) (lf 3293443)) (node (lf 6644080675) (lf 8560262138234951729288) (lf 1062977070778040484) (lf 12080021511))) (node (node (node (lf 13490069641) (lf 125356540198966) (lf 13490069641) (lf 13490069641)) (lf 7449485359) (lf 121510330785941) (lf 140203773452463)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 1107989974220062870) (lf 16846151899) (lf 17114816699)) (node (lf 990879889489084556) (lf 1153027620231053472) (lf 9371954918371161129118) (lf 3277089)) (node (lf 125906229502117) (lf 128657491869900) (lf 9076870068535266164902) (lf 10201096216))) (node (node (node (lf 647215) (lf 1572931) (lf 647215) (lf 647215)) (lf 3288719405) (lf 8191327264458147414166) (lf 811059)) (node (lf 118208171548823) (lf 1126004372998078618) (lf 68725718556749) (lf 2089087)) (node (lf 14966579355) (lf 97926681115943859833552900) (lf 141302345441441) (lf 3178821)) (node (lf 15637733513) (lf 15906611405) (lf 15638241481) (lf 10469531676))) (node (node (node (lf 9731940489) (lf 15301640259) (lf 9731940489) (lf 9731940489)) (lf 3959840803) (lf 6510288981) (lf 974951)) (node (lf 972861642219094152) (lf 34638576148511) (lf 123709890863261) (lf 9445881518900173848766)) (node (lf 123705863954585) (lf 126458200178887) (lf 128658297356515) (lf 3178845)) (node (lf 10994520702001000833058) (lf 6510223433) (lf 7315742821) (lf 11543371820)))) (node (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 1744981) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 15435874383) (lf 15944596496389) (lf 15944596496389)) (lf 4228309043) (lf 1008925627905540248) (lf 8389615675)) (node (lf 18143888236565) (lf 140200551866527) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 29140078338083) (lf 745549) (lf 1892455) (lf 13422362631))) (node (node (node (lf 24740957921293) (lf 12886425658) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 990910679573217476) (lf 7449976913)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 53332555817045) (lf 68727664902236)) (node (lf 2214846487) (lf 680003) (lf 53332690051105) (lf 3227943)) (node (lf 56628540203047) (lf 7315529805) (lf 7047274597) (lf 116558433779736))) (node (node (node (lf 1695889) (lf 14228652116) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 9076798001593970114710) (lf 2023651)) (node (lf 118209782210711) (lf 33539064504349) (lf 105181121531399715726917660) (lf 572024230805094494)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 9445746397716005126304) (lf 3227975)) (node (lf 127555161342116) (lf 663631) (lf 7315742763) (lf 116558702215196))) (node (node (node (lf 11879456905) (lf 13893173320) (lf 11879456905) (lf 11879456905)) (lf 12550856883) (lf 6510288969) (lf 8523800663)) (node (lf 32437673631771) (lf 69823216672815) (lf 139103053717661) (lf 141304358772929)) (node (lf 123705863938201) (lf 3837319128084159971396) (lf 486445941139456068) (lf 3318163)) (node (lf 129205167038635) (lf 101553310987325458780586000) (lf 8389501029) (lf 123156845821996)))) (node (node (node (node (lf 319495) (lf 12886392886) (lf 319495) (lf 319495)) (lf 1062946280693907620) (lf 51132995510293) (lf 7449960551)) (node (node (lf 29139004465157) (lf 17046683727) (lf 29139004465157) (lf 29139004465157)) (lf 4353710854812276670486) (lf 6241869851) (lf 8255266875)) (node (lf 3394471143134332141588) (lf 9371806279240076607646) (lf 140202833862871) (lf 3244303)) (node (lf 55528894341157) (lf 876635) (lf 4353900032388126785574) (lf 15435874311))) (node (node (node (lf 112711552868493) (lf 13893058618) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 990910679573102740) (lf 59380607877168)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 4501284810151336230954) (lf 51133398294557) (lf 68726725247036)) (node (lf 6375596055) (lf 55530505183301) (lf 436900847076180000) (lf 3326251)) (node (lf 15503646887) (lf 3984911095072614285324) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 113261375897744) (lf 15436611686) (lf 113261375897744) (lf 113261375897744)) (lf 106114751766673) (lf 5973401685) (lf 2056403)) (node (lf 2214797321) (lf 68723570860061) (lf 123709890977949) (lf 572022031244836926)) (node (lf 53328528777241) (lf 1630279) (lf 6913040483) (lf 3195211)) (node (lf 127555161325704) (lf 1712335) (lf 16040960235) (lf 126454307012636))) (node (node (node (lf 14027202705) (lf 125357748158536) (lf 14027202705) (lf 14027202705)) (lf 29140480991253) (lf 123709622509781) (lf 7986667575)) (node (lf 1270064576834289691) (lf 106115691405487) (lf 9298167940976811344028) (lf 141304291655872)) (node (lf 106113677861009) (lf 119310502125765) (lf 130307766132963) (lf 3285391)) (node (lf 128655344124075) (lf 941365585509941392) (lf 8389500973) (lf 139649520484396)))) (node (node (node (node (lf 40133852274697) (lf 13893025846) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 414377900465750036) (lf 8523735087)) (node (node (lf 10182836931263069331460) (lf 125358553464916) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 855784546461073558) (lf 14832853203) (lf 16980599003)) (node (lf 88521223397517) (lf 106115624206496) (lf 122610245099679) (lf 3277077)) (node (lf 10773348923200854310916) (lf 1925325) (lf 9076870068535266394310) (lf 98966247473176))) (node (node (node (lf 112161730035853) (lf 125356808634426) (lf 112161730035853) (lf 112161730035853)) (lf 12819226791) (lf 4353854988144777773078) (lf 1007715)) (node (node (lf 10671562903) (lf 138553901154406) (lf 10671562903) (lf 10671562903)) (lf 4501284809600976371738) (lf 53332555767837) (lf 140754468946156)) (node (lf 12819112095) (lf 55531042086981) (lf 123710025212065) (lf 3326269)) (node (lf 11208532105) (lf 14027432077) (lf 860233) (lf 98966515908636))) (node (node (node (lf 5435957257) (lf 1695811) (lf 5435957257) (lf 5435957257)) (lf 3691421747) (lf 53332287348761) (lf 1728691)) (node (lf 119307817394327) (lf 68723570745373) (lf 123709890928845) (lf 9445881521099734106334)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 6913024035) (lf 3342667)) (node (lf 32438613270563) (lf 1712209) (lf 16040943843) (lf 100067101294636))) (node (node (node (lf 1466517) (lf 14227767375) (lf 1466517) (lf 1466517)) (lf 33538661720085) (lf 123709622509721) (lf 16577781975)) (node (lf 12550643867) (lf 106115691372703) (lf 53332690034775) (lf 3195139)) (node (lf 8264866511433774596240) (lf 128107668906121) (lf 130307766132933) (lf 3219847)) (node (lf 24741897609229) (lf 6107603027) (lf 59930162339885) (lf 12080144436))))) (node (node (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 3984766960640735870988) (lf 14698602707) (lf 139104127590605)) (node (node (lf 1466523) (lf 15034081376) (lf 1466523) (lf 1466523)) (lf 99517749035156) (lf 123709622395033) (lf 8523849851)) (node (lf 14698373275) (lf 105015911309471) (lf 69825498701855) (lf 3326211)) (node (lf 2886000675) (lf 8560262142083443769480) (lf 8707908163813707907236) (lf 12214255623))) (node (node (node (lf 13490135177) (lf 126456051843126) (lf 13490135177) (lf 13490135177)) (lf 4228243499) (lf 121510599237829) (lf 1076488969238724782)) (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 450613) (lf 14967070875) (lf 16846250171)) (node (lf 990878240020267148) (lf 140750441808032) (lf 9371954918370892693662) (lf 3178789)) (node (lf 1368103) (lf 1679437) (lf 9076870067985174806694) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 13423345736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288702993) (lf 9076798002144061571222) (lf 679987)) (node (lf 118209782161559) (lf 1126004372998013082) (lf 51132995575837) (lf 69827243663455)) (node (lf 12819095703) (lf 117111747322053) (lf 9445746397716005191888) (lf 3195205)) (node (lf 11879620745) (lf 14832738445) (lf 128108541542600) (lf 109961632350236))) (node (node (node (lf 10805715085) (lf 15435874371) (lf 10805715085) (lf 10805715085)) (lf 12282405043) (lf 53332287332377) (lf 974935)) (node (lf 972865490711134344) (lf 69823216705591) (lf 139103322218653) (lf 9408965512754617893054)) (node (lf 123708011454623) (lf 1646665) (lf 1876069) (lf 3277149)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 8389501035) (lf 13892943916)))) (node (node (node (node (lf 2508919334607006007301) (lf 138550545711156) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 130303739125901) (lf 51132995625029) (lf 1067481769849749676)) (node (node (lf 29139004497941) (lf 15436734566) (lf 29139004497941) (lf 29139004497941)) (lf 4228309015) (lf 1008925627771322520) (lf 8523833451)) (node (lf 51129505521691) (lf 140200551833775) (lf 105785658228184424664121374) (lf 3227913)) (node (lf 55528357404707) (lf 876621) (lf 61029808365639) (lf 14227767303))) (node (node (node (lf 24740957888517) (lf 12482797626) (lf 24740957888517) (lf 24740957888517)) (lf 4058562945784431853606) (lf 990910679573217428) (lf 60480388137040)) (node (node (lf 117110136316053) (lf 125359358771296) (lf 117110136316053) (lf 117110136316053)) (lf 34638710399027) (lf 68725987057755) (lf 68727664902204)) (node (lf 4228128799) (lf 811075) (lf 53332689952801) (lf 3309863)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 57731273498697) (lf 117657945423896))) (node (node (node (lf 1433759) (lf 14362869846) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 1777753) (lf 2023635)) (node (lf 1253401) (lf 68723570860085) (lf 105181121517887267174711324) (lf 572024230805094462)) (node (lf 1318945) (lf 116561924391109) (lf 9445746397715736690848) (lf 3293511)) (node (lf 1044931881714614408) (lf 647239) (lf 7449960547) (lf 117658213859356))) (node (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (lf 1499315) (lf 53332287234073) (lf 8523800631)) (node (lf 50031738724379) (lf 69823216672799) (lf 139103053652125) (lf 141304224555201)) (node (lf 106113677893777) (lf 3837319124235667931144) (lf 486445941139456036) (lf 3342687)) (node (lf 129205167055019) (lf 123709085556937) (lf 7315693645) (lf 125355869110316)))) (node (node (node (node (lf 581639) (lf 12214362166) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 414379549934633028) (lf 8523735147)) (node (node (lf 46731190509573) (lf 17047347326) (lf 46731190509573) (lf 46731190509573)) (lf 100617327796375) (lf 6376087579) (lf 8255135803)) (node (lf 3394471141484863324172) (lf 141300197744817) (lf 123710025162911) (lf 3260687)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 4353927054535982366758) (lf 16912449543))) (node (node (node (lf 112711552966797) (lf 116560715481146) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 1761367) (lf 1007735)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 4501284810151336230938) (lf 68725718605853) (lf 141304224768237)) (node (lf 6375858207) (lf 55531042054213) (lf 436900846807679008) (lf 3178801)) (node (lf 127005875364007) (lf 14027432133) (lf 860261) (lf 138548666662936))) (node (node (node (lf 1187857) (lf 16913006716) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 48934106603545) (lf 2056371)) (node (lf 3246771085906328846344) (lf 33538661785629) (lf 139103053766869) (lf 141304358887647)) (node (lf 53328528777233) (lf 56630687899719) (lf 7181475939) (lf 3244363)) (node (lf 1400875) (lf 1695943) (lf 15906726115) (lf 138548935098396))) (node (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074917) (lf 119311441764553) (lf 17114783975)) (node (lf 10671595675) (lf 106115691405471) (lf 9298154428528259072156) (lf 141304157438144)) (node (lf 123705863905425) (lf 119311039013063) (lf 128108474425541) (lf 3342703)) (node (lf 1417261) (lf 1008921229322190992) (lf 7315497005) (lf 100067638165556)))) (node (node (node (node (lf 9739988966106397196292) (lf 116560447045686) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719403) (lf 414379549934518292) (lf 69826438324327)) (node (node (lf 10537345173) (lf 126458065109076) (lf 10537345173) (lf 10537345173)) (lf 1107989974220161190) (lf 16846135515) (lf 16980598971)) (node (lf 720662262378037388) (lf 140750441922736) (lf 140202699612319) (lf 3195163)) (node (lf 12148121765) (lf 1794255) (lf 9076870068535266394278) (lf 100065759117336))) (node (node (node (lf 385041) (lf 126456320278586) (lf 385041) (lf 385041)) (lf 16040452263) (lf 4353827965996922093590) (lf 1007699)) (node (node (lf 12282175639) (lf 139653412798566) (lf 12282175639) (lf 12282175639)) (lf 138001260044443) (lf 68725987057741) (lf 140754468946140)) (node (lf 14966595743) (lf 55531042021381) (lf 141302345474265) (lf 3211583)) (node (lf 15637733541) (lf 14832738501) (lf 128108608659657) (lf 100066027552796))) (node (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 5973401673) (lf 1126035161941164210)) (node (lf 119307817394313) (lf 11658617006051033448476) (lf 139103322218709) (lf 9445881521099734106302)) (node (lf 106113677910173) (lf 127008023060679) (lf 15504023779) (lf 3244369)) (node (lf 58826892337187) (lf 53331750395977) (lf 16040943787) (lf 102266124582956))) (node (node (node (lf 1728661) (lf 14228774996) (lf 1728661) (lf 1728661)) (lf 270245118056103956) (lf 119311441666201) (lf 16577781943)) (node (lf 14698127515) (lf 140200686117047) (lf 69825498701915) (lf 3227907)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 130307766132901) (lf 10200743943)) (node (lf 33538393350181) (lf 6107619411) (lf 110016824868412175078228012) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p2482749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6444b869b0d6e228c470898f0caa02bc5224a4b815e0a0a3acc6990d6e228c2428758948b29142194a49832a25aa523c0b1050529161e0893e91ab181c46a4a038c1a280a51ec1b5053d1ade34c86b70cae28f44618a438f720aa44154a3d8d6e195c34c8283050201e40cf87f5147a22ec0c5864b054606d445f8a238b5a288a520c4bd08310eee1dd83b90d8528fe1fd8418947b195c51dc1a3050128e60d28286946f0f0c2c54a3587ca14e2380c0010dfe1c043ab85e5072d28ce06582a2946319a44154a2f8eae0e5a516c657050128ae2aa856c9453031c22445b9866e16e42b94a278132289625e8a1e944715542f8856e944315c4321841a943f118c19b841e93a70cc420f46b78d32204435b89d3115928760b581289437199445f4a198ca617142c24a17818e0a8250ac5c10b09284e049841a93a71a6444b869d0cae195432582a7055620ac3dc8859018e254c15182a1036a0bf402a81750042039c23e847f0a4a0d8c22648d58692160a35bc69908aa0fec46a86b70fb202644e98419097a22d235bc6990d6e0aac04f87b88d6f235435c869f0d32210c44b898f0d6e0b2c42c87f5006e04a40b58a0b85561ee235bc8d50d721adc34f86991086225c505898e942303ac0eb82ba9417097c3428859054e0aac41587b902d604a4091802b078600dc0758a0b0fea22ec0ca85f1056e0824503c2e3140b090c18e48d58d32225c4c7869b140a022c04c80930fb21ee446a885902d61b0c1e48128940b1a6434d869f1086225c4c78a0704be2814303860d11761fd4507c19504fd28161fd8455140a106a506c0db0395281634c869f1086097c34d8897131e281c1fd86671409282e32b86530c96162c2c181bf141302fc1514a07912e0b3416587d90fea235430686c2940b0cc434286530c9209fc0c585690b1622ea4e9c6ef10b11d6634c8897131e1a6c32a89d28e070e5c3818758940700dc10d4a018caa0d1c23b842c93ff08dc0fa49fd8c7a15ba47bc16511ed27ee06389f984de0a8a4fbc0c7054527d62af867d06be16fc2d149f38b8207324f8c66d13df1a1c4ce49ed8ade18f435749df89ae277a4f5c26d05e60b124f4c17504ae0c924f3c26905011d0638b87750e8127962f686ae93c701c402a49e1869a10b24efc403086527762af834b0b7e16224edc40708852766061805493af15842c149d391c2274a4eac2ff0dbd274e1a3842c8ea701c411a80548df71bec3a9839693a3186428186d2939f15542b749cd87d618d24e5c3650b860d824e4c6870d5d271e12f82cf04fd27160a284a70a49270e1fd843c8dab155433585928da71b5431b86d293831a4c15a463b8c761904368496982f225a24dfc9af00aa26f607c8307058926be0f489ae9377093c18e89b9847a074a4dbc34b0b0526d630c862e9367194c36049b18d020a8248cc6eb12311d563aa8396935f0c1416149ad860e01524d5c1a3050926a633d82a0934f204c16587dc934b1a7c35286f08dd31ba428a86790dc1268e05689a189da1004217497784da03e4183896e929f253c2e28976933f097c166827e85ef0bd417b499d8a061b424cdc13913070b14164813d130526661258054932f0c24150499583620c1414e49938cb210ba4c8c0a5050505b60b5816d10a1263e34d869d07492636375832113170c041818054931312ec29c498785e60a824c2c1b100a9260e11c80549303157c2c1497f8c1216124bec6550d8125ee1e083bf0d7525e634c86ba92ef0e641ea83d706a60e024bac35f0cfa11224b9c6870bf61aba4b8c68d0d6125be150896d8c960b124b5c5f10ae525a6377832692cf0d2c2c44965928a214a4b1c2a71029258617f867b0dbd257e17e831c92bb0a9c40f495b84ce0a024acc327063a0bfc37842f785ee01524a9c1b112a60bec32882a492af08cc4aac13d00a9254e17d829c92a3093c0d881d2929f0f541eb8386929b130c16e85fb0d69252e127805492930be4162494785ba0b4442049458aaa16b42b84943880610ba4a0c387070a0edc1a9493f8d7a1b0c34d88e0927b196449dc0a3086124e633c8446926f0d7c2d1471f8efa1c7a49ac26b118524ce2f889318b6e15ca497c6090d7924b624280a301c924ae25e8465083d1cc63be87308fdf067c3f7492987f6115420d4927880a0222492c6e910a1248e243817901cd248617386d0923f186c30a891d808e0e5c389877d0ea9246e27686be92331a6435e49178802112248ac26b122702a414149118d3e197a487c55f0b82167a486c5030a69242e27d86cc921313b436049078bc61af2482c0fd0591240e27284d507492406230887091ff100422148fd814623ee202842e91f3132435848f782ee015247ac16300a923ce264841891e302bc144471b8ea21c2602387090e3523be0b3817b00a923b6198841a91d707d410c48e98816197a08ac119022a00bc07688e78002011c37e877d0e25239600088e38e021bfa470c4d709d20e9246fc001072e1bfc3bc875691bb137c35d48db874613da46cc68d0d5d1cde388877b0e6d235e418883d106e0cdc20b48d589b613bc1d241ad835a186c2c948d387c6130429c48d1896213f429a48cf919e116c2368870919f229422f8872919b116c23887ae9197226422d889a91930d2c21648c78b6e16c445b48c58b6e2092461c0a10505) (q (ReplayFast.packedGroup 6 0x13140c184b30242026c208864914c6215433f81b515f904862f188e3105a0b3c346825f12c60b1c4e3818b04de0624019809f024106260c585e310962614326864b154e0cc42b5858b10a504860908a11042d060e34682cf0d621314357825f109221143c582e3056e0ad424a85cd072e060c3ab809b08221de432486ff031200020c1c2e3059e1a3412f884b109221140fb82b50d5e271c0eb85e30b9a062c0c18217072e00cc3ae8ac30e86216439a86cf0452079a4d6c7c31207132453648e392c6212c47189ad0f860b6c2648541109626b43e184c904da240c59249ad82d226b2471c96304da212c47187c305b6132404c854112060a844c280c70042213c5908a3e91c7258c42582c7135a1dd604f8a9a8e431a9c16144f5897629b2225c0f3063700044718720858f103435584ab15762be416387e106361eec27a82db05561e6c22584ab15762be41638ad30fc1112e3768aa90fe90c6e59a8b310eea0c6c255844b0fce027c59747758eea2cd259bc4fb08851dd6255844b081a1aac3ba4b3196622cd6155879a96671a242f386ac966312ac569c44b081a1aac5698320965f095c1278055163f030c07081c111b709bc14e444b85fe0bcc3fa844b0fbd0b1e57c82c7163e094446d4b2d88aa11ac3d74b2b8d0203341504b298cae1b8224fc49f09361b82572c2db0d61236e46d86ab081a13d418e8543063d236e17982ff0d56103427b88db15ca13d2593c2ab0f452c8e129898504da26fa58fc2ab0f462be41638b1f0f860b6c2558b23137d150633d8540964709b4591867b164b02fc1504b2389561502590c44f08aa039c063884e963f2c7c58d882c963f0b1c3e182db15f212ac481c3090a832aa442c42c795f20b1c48182510a812c7606384448a8305cc18e817309560aac193854114da2b7e17988350f422b7c5644903858e240c57c4abd804e03a2482c6611579240e4258903095626fc13686a703da241258dc4ab14d92c5e1368aef8d4e07b416144f18d0e1ab2163c2c704a20b1c355840d15de2be4278831d063e05bc0af86f1162e015258cc2ff05492c5e33d8b1583622bf6137829e89e31aac2068aef05fe2b240b784f0858f12ac16389bf94da20b2163c6ab081a2bbc57c82ab0f4626b412982c6935b09b44df864b130a0c144d642c7806605a416386e495f32aec57c8afc96230b6c16787c096130be43714af995d22c242558963054e2c4457c4b1384a20c9a588c81d0d5610345698251063a0c9c17b853f161f0084586c0e900f2039a285c50b0a122472585c413082d2c2655d8afd12c61aac20684ab054e2ba45698af904a20c7419382f90de12c1e309862e960b11a423288728e47011c0ad87110ef61c8a581c619107d2c061ec83d50a9d112e1678aa8888b1114327844a95cb12ac5368ae510862bfe16d8aa889ef0e641cf84f695fb0a9c3ee4afb8b7e160a3bacad306391d063a080468e2f1dd438b4af994da204a278c6f1064d0b1e1dc84f10942027c08f42c1858e195c1604a318cc628c257bc46508d61ec257ac18b04352bce232845511492bc624f84a105892bbe1cc839f09e12bb6333866910412bae41d88430a0620e2574c2a705561e7a573c2e306452b9648187c08827190c209857095c703042234ae18342157c2c44adf80661b922c3c1a10abe161a56ec0c7088d2616150829f0186261256dc0bf01c12b66564829e95af06c414f4ad5817e027c0704ad382d605e427a4923818e009c4914ad18b6216f443b4acf85c6184c3674acd893a126c2214a1b8cc6286a565c0c708fe009c073490b8c26242a4a5c321064e051c4a54ac985fa0bec02a4ac78caa1b72562c25712952b0e187831100a92b060138abf818e039a55ec6670cca213c42a81b513f52aee2558ab08dcb008403b46e38dca192c37148db873a236a55cc6b1156f18fc20b4ab586aa2ace1fd843e95630b645554aaf874613c2556c3e50c6913e60d986250b3d13d627c839b09e92aae2fa86b495531a1c3584aa79252106c42783f9154b1a0432f4aa38bbe07ca550c0fd02452a7e01281d2953b0ffc27e843a953700cc0b481288df31dec37c80008e931de43a44a99829e14e254bc1b5152b009c0e94a93816a10fa387c7790e1d2a4635a86ad04fa27f2547c4490896101c2924a8d84a20c7a545c3c700712a262768433086a10042464a878d1a2a1626186b095071d741cb4a8184d20a1a53fc4ab14fb178c3604a7b8c9e10b253cc477134129de276842e94eb100423b842e94e7135c254495585460a8411e895494e30a740de828494df1a9c4f54a6d859e25c2535c6590b4d29a6142865d0861299e325829e8d6719043594a65804e0e120d5c5b30672298c2ca85910356185446f4a638ab6157446f4a618976106252fc63f0831297619b8a2a94b70f941b94a598662178c2c54a5786ae165252ac255049a015239bc2490e6e011a522c1550a7111be2378a3492d71a6444b869b0d6e228c470898f0caa0d3421980a91022028c505493f85562042389c713008d244e34c893f10221adc4518657122524fe34c8a0b0d32225c34d86b7114623844c78655127e22ec1a68a4c927f1a6444b898f0d6e228c49f87f50eb221ec34d88e10b7a29144088195149e0cc44b54a5386ae29462aa8590949f1954526c0a3086524fe306893e948b) (ReplayFast.packedGroup 6 0xd0a5d6ca830df61c1c3a2877d84ca1df41a14bab912a1bac4244ba987c612e42994ba788320ebc20d44cd8e061d9c26644398872164224cc3fd01de12d45cc8498974b2e642864ba385c61cd25d0c32d0652106a5cfc8110dd61fea5cec6090d812e6e3fd86ef10112e661fe849308312e5e1fe84ad09fe12625cac12f02621b425c9c3d307a21b3237fc32d0dfd2e4630b86cc96f71a4c2838b7a96ab18d431883e316a92e3e34982e9171b18743674b8b970215cc19e8718936726cc2c54b898d361b025c3c5ef145d2e16171831c9707186433586cc8e9f0fb43a7872e970317942ab856e96ff0ff4256841896fb185c2f2863096f70bac3684afb86922bea5bcc03511d52dde34d86010d812dd6193832105fa29525b9c8b111522dc61fd8b6296df0d54309859c96db181c3008b6b90060e925b4c5d50c4d2d9e03c82a296cb20741d24b6388ce02445204b61810a197a5afc69313392d76349873496b706941404b598b3a168c11f8628846b08d43134b57866e15c25aac6170e312d4e2af86350c66178c30985830b3a0cc45a8c35506d92676336899c8e6b19ac39a4b4f8e0a1d1c1ad4b4d8aaa16525a5c143029612a25a4c4ff0a0e2472535ca6b08992d1e25e8534968b1afc34e86c3168718343028b4190960e9259dc83516752cfe2f885b8932309ac4c8473387c624720f3c0010e66079a59ec5e30c692cee35f86c30d361a7430683a4892f1dac286444b892e112a59cc1d911cd1c6e1e7871b06b92cd62c4858507820d3a598c6770c461672597c655085d2c8e1798b2184a20c72577c27115de0e9257cc88708e21eaa560cac1110d2bce35484a89583116c4414901958224043d34ac188be11cc3d74abb88e211b43d34aa3888a111c33e836294e7158432f4a6384c2239251ac3c5078210ca4e7c6a9020e0b124e5c6a5058525263528948938f093412a877a935f155c324496d8ca225b23bec5590c911dee17b805501f20b023bcc6b50d5e12dc2658689145d1db632a84308ce7197421945a18b4219342d241ab8ce606aa3b0c46d14691d5634e89ae8e870f5c4e5436587ae0d921b0c3d706c10d8e1eb836286bb0f3c1ae435b879e0d6a1acc3cf06b10d76195835c86b70cac1ad435986560d62383c7430e0d1cf63a1873c8e771d0c39d40478eda011a000c76d00011d3e3b687608e9b1db43a7472d8ef21cb23a3c7790e991c663be87548dfb1df437e47158efa1d1a388c77b0e21011e38c80468e231c4402347058e2a011a000c70500011c1e383800083570ccc0d5411585a204524e2c455147d266e028899a92df09b44b741ad8ce606b227cc67709f1161e2e08586935f100c53949998b5a273a4cac26d135d248e1368994835f00540d7434386520d0a310c3d30c4114361e8850c8a1f0f44287434586520d121a0c3290681007e008801e86bb005c1ae435b802e0d6a1acc01706b10fb61e683ec91ef0c2447b475387b61d4a1fac3d507e90fde1ea83f687e70f541f94903846e06e2313c3db0c4d232e57988ca8a4b0f64292462987b618a2315c3db0c55148e1ec85228a4f0f64293475d84762a8a3adc3d913891d5e1ec83d50ead06161ee8632824304843ae8999055606143ad879912061e823adc45508ca11a4588875b1246132422a8469089e271c5538aa9115a2b0443d49c7889e2bcc5608b0492471f1c3e889230f9d1d6e15387bf1206204a2e5c6190aaa164a0c2cb11030a132404c839794be1ac20c2c2ab054e2c443e087990f7e29b4346825f0f921f143c081f7097612cc26287d1154e1f6433189e50fa6068455d8adf0f9e0fec32481850136298c3ea81b513e50616346825f138e0fec3318649139206142e58729072e1db43ad4adf8d022b4e063819d84de0a820c2c3fb12521924006818503392aee33187cb05c62b2401081cb036a1cd43ea4aa785fe28463768324937f008456449ad8dda14542a549998eba0484153831d05e60be43df882b12af0b6c2648aa8920b19f41af859c91c70d7c53247178e2e011a3aec121058e1d741558ae9063a1eac47148f78cf61a94373439789660e5a3a0c74105e1238e5648033024a01ec09447758c9a162a37ec6fd00011d7609082c7019e0a9c18e82e30eba0f5440e8adf04be1a3416789e511c6222a3aec31d0eba1dd4564475d8eba0c7417182a71026097c167868d13ca2094471c1a1056a1abc0eb85e304291d7618e877505ed1d5e2a48886872f13141cb47358c321b3a37fc32f0c911bce27d86e68ad712ec35645418d1a0b3c35742338a521bc2090c12112c6212c1198071092a15ac3e182db09920aac2a087a30496261447b826d10a220b42e6c68d082115ae090823300e2212c15587a302ba266224ac07112ad08ce0908963109608cc24a87c305b61324155854116461e8a24ac2330242258c42582ab0f46092c1298055018609bc14e809f03820382208c4bb0d6108ce11987c3099210444df4233824208cc4b1884b058e1aac24a885105561e8c1298ac300aa1bcc0a581430a96153424383f5077a049224ac41109ea20b2208c1210466258c425830704a60152090c121164d0626322856e8307032c150412191c620b409084f502da26b2090c963024211a45908027108d0486471882d135a238c41682cf0d1a097c4b18849108a1e2c48286b10d5e))) (q (q (ReplayFast.packedGroup 6 0x18642168c2708f220e231dc82d19ba21042b3818b032a1f7c1288b3b0dd6210c4df863b107d26fe41a81b50cfe32fc4df81ca8f132a9c41d84bd106e130425884ab19ba2104045809504f61e224bec557180123d62dd85ad106223d441f47898f1220bc41985b7170228bc47285590ade15c42f1833112fa10ca152c257049e2b2402a80c3054923d60da88350b86009c242895103a6095c47a8cd295bf02fc4964917818e1a0423c89168c77155430c8593034e07340e580270b8d03d641682a70556204c3d0831b0b6e03d218dc6610cca199c331883f1072210c0da80c7163103d6153881305561e8407a8adf105a2a9c41d82a710260aac3d08cdf01ea3374420831b029e14d427d8aeb0dd61a645ee431b905a2a9c41d82a710260aac3d080f5106a0c6c31d824304a2093c3ef80550be218d41f28195018620c42b780270c8a0384045827e8c770c74416431b905a03d408bc257063903d64168aa710760a9c40982ab0f42337c41a8789105e0b8c56482ff04ae05d4010884319c220e4575899d0a6a18ec299863f0d2205441ee843d0dca02d401580e1011609fc08b819103320c6c07a4ce1818e0384073808b08fe11e44188a1f106d337e236846508b620c441b8cc710713376553883b19b7130c66bc2db19ab17b435a4aa7905a0a9c15588130f42335442082db02f2335c6698aa71086336634389e499af113c2438483106220dc19b84c91571335641682ab0f420a9c4098cd50dde05e441a8cd3064a2c3c5644cd585561e8423e8487090620e44188cb9106d334e41a8257049e2b2402a80c3198a038c0e0807d0539332633b8cc8993712dc64d496984a225a2668c4b109fe14ca0dbc67f036d312616b8c490fbd333e37c8ccd8e8a0d02665c2db1391332631283010dbd331e01380c71259331606180e6998703a409d80e4998308941108592997f06d405f82a4997b0a8c32e8938997706444724cb9813232de19b8928996b05bc0af805499670b643fc8bfb83462fea02ec05b00ba18d2658c16b064d275633d89d505fe19ec190831f16521d4a62ac49b093e315436e4caf800e0d12656c05d00b214da655cc03087532a60a78324994f185c3994ca58fbe17ec41e4ca386ae1102287c7690a1d32860568434993f193c2184c9d895e326e34586b099331ac435783b3095e28ba64bc2e3029e0c7264ac0b505452ca609d813f165131ee0b7815f159231ea649cc810ad91426284866d0c321b32648c5e70d121aba647c61d0c2e2472646c3e50b6626d236cc6d904820c4a645c1a70b2d3226199836c990f16cc30d8632990b16cc1ab837094a316ac335861914a1172e2d585ca94a719b430c8a52990712ac3584c818c7a1ab2534c0af14d131fe198856c96532ca41504c7d83160a1a63dca55063d31e62048681019609bc22482a3036a0d8a63bc6c10ca6161263ac3e50a6d31ce03c8448951f1cd431e8590829711142248a8f0cba052c5954c71833e0a02637c34f0b0531b603c80e898cb1a3c6324c6b87f610ea36ac1d303aa069c0da81a1107e1b5441e4b878bca2e1a634c4010859319e30c87350da61a3c5a44c658d222472631c50316921c6c630c33506d9317e055828298bb190c2c84c5b89ae10ba62cc6910d991cce1f5873298af1a7426b86be98ab0c043134c538c7e309a628c16f189f095c1934c4d8d36183a625c60d0c0a0e9246bc3fb081a20c422988d69893312c59d86051891312e35e86c30d36312641a88e0988f157c2d14c458cba10ba621c1a30511310621985810d8130fe2428430987b09ac1434c3b846e07ca61cc27101fa0b1261bc62d06d930d60cf89e6930f09b44c34c3386b21d1c5174c3186a210b24ecc6510cb6170c2ce476d8eda0efc59741b795920a7c15081b713b130be13382a2985b02dc4734c2b815e2a02614c6550885309e33685030d992dbe336843b16de1b32612c463083e2dfc199891c984715b43218416984317d43574c1f84d60a0a3ddc9910f753076065840912e9306e052828688af115c51f491f8c6a18c41f583e3123d30661738b5e982f102c135865e982b0b4c5544c1180763042609c08b125130460528128981f02943ea4c0d806604a2605c321064e09544c54c09825a04d429a4c078d1a0b5447c4c058aae15b2601c6430b292f561e983cf0aa6157c5ea888c980328bc2ac88e497ff1e043e2891c971b1c645de8b8d12392ff625d84f097f709ac1404bf9859e1fea5fbc2e70d9d2fd61fe841697e7090c3184bf188e621ba5f7c6170d9d2fb618e8b2b14a926a617f89a897d702943e84be9898a17cc3564be784ce2ecc14081a5014a1eea5f2c3cd07a214ca5f1c32d0652105a5f0c3cd07a618ba5efc08b11d91e4e44488650f2624725eec67b0dc12f6e1238b5497b318542c84bd785fe0c825eac6650b212e2e5c08b8b0bde1c625e9c7730c412f4644983a4979f13ec3684bcd92261afa5e5c87f07492f26198858a978f1a6c34e8b40978b199c4e14bc38d361a745b54b45968a1f825e0c7db0c1a18145b54bbf8cd21fda5dec2ef05da1c4a5ddc68514f92ee60c5895a931f1eac4c74bb782ae14e25aac63516aa0fac38944cd973210645d384cc976b1bfc13188169767099c1414925924a1bac37788b4924b249442c4bb1879a0f4c3194baf87560ea420f43438e92) (ReplayFast.packedGroup 6 0x1cbe401872e8e9b200c0da867f0e5f1cbc12b824f19b91cbe2e288030e5d011e3ff84a910061e143fe88010b6e238440286310486011c40681b50cfe170c397c26f14dd011e2db86630c5e0fac1f186310516155466f8591133233040d3818118ce06bc171872f11b61d3402380b506b2141c4e145278cb619340da85c314dd12a640186190a4e2034326865b036a170c25448e18cc616dc20687ff0ffa200431783e311c21b3431e868f0d2215bc2b686fb001a3332470c52f0a5631e2293c6130c3220340da867f0b86167a09fc5e3069604fc4078687080a34bc35644a9853e33e4537413f869614a43628b6d09ae1a7420189df119211dc09f864d11c234d434987f8827f100c46484770b8a259c20584a90a4e0bf409f88db15b306ec18e48e1900e157c683880c81ab11c429480d50f7a055456c880311c2202c63c84ab1626329e34286c091c317144eb89b70ca623843604b139626198c3c287fd100214a425584b10d8226945e187f91402201c2818c2716f62e3c65385369a8317142c14c798a6a13ec28188070d0211dc47f835506be29444064c638be2091431849d7869617144eb4b138d861af42748bc295b314a4362880f0de21a1c26186b105ba0b543ed87f91513094467640d590061b1406a86f116f1035627686c10caa2f0c1a380d1814e10ca00ec7fb08e2200c69885290d8a033c1b38c79100a00740a7815302aa03540ac80d10f7a2b642c68aeb100e1a043bd8c8d0bc62c4c2768a890d82202c2e3869b178617c469d87db04a200dc4754b13901e1bc42fa8b130fb52a2627686c117860d340538a8895b30d9c40187850ffa2004406867f0ef61fe46318ad91015318e34985bd07ca198c5c7837306e20cd438d8503184e10f41ff8c8e803b0f9423888030a521b1400e880f0de214e426187bd16f334a46288ac8803b11c46a0880d0cfe06d41f28367100614a400e85e315b2202c2f887db04a214e425586c10d86195c4d2869b17860a7c56482fb16f12b6633f81b5188e28cc1b0401d8b7a11c43c287fd10022b641aa83e506e20db429c85370c5e00741d784ff0a0e323a56cc80d0cfe06d42de83e510061e143fe8801188e202c29b862f0a0e184c30b861d0b4e318c32d805715b135061f2836715d6201c340858d06c614dc27d8d2298f334c42948367019e10342478d4118f2201a6a1cb8516b9350623886630a06270c0688c7498f30d9c63c4c478b82311a69fc6010d7923b62a9864311da162214bc65d052e113269ec65b165534d6179869f1a6934ee025802912a12cae5648b2b00a934e613681b1060a0a7a69bc079085d34d613689eb01020a82699c4ef0d8534c615582a90fed34be25584c31a5b10cc695c0a70f7934a618f8321049e32d2575c5b30c322baa693c09114492d362d78b4c895302040648527095134961a884329a471024065844c9a430f9c29b4d1f81fa049a52bc5af0aaa295a68ec3350676237a68dc75b0899346634386cc9a2f02d45594d158c2a07842e94d01873a3402689c5f1032a2662688c431085e0efc1a84c1b84d6306a12cc155098614e2036c1cd00da0962687c1b1061e0a7a601cc03087d34360da82a29a17342c40782cb0fe5342e16782d30fb534262fa89c899f3095c5644a6f853e074c0128ac88ef709b417982a1053e06c467c825104ae01543bd814114de07ca485c35f120a242c2214d078c32309a682c6870e69340e22884bb0a061a1c35685330c5a309a680c3a309e523ce04888f299ff062c0d18999115d33f605287d296331a7c58c4cfb93221efa1a9c3c106a533e665a831c99ef0b8c4e84cf58c8e09fa679c2e716b933c6054842e99df08e40f94ced85e60c7a675c5ed133133a6336850313860a3c4ce4ce78bda13c22e5c66b0b9533761378cdc99cb17b42b54cdd9592337402a4ce387b60f6436e4ce184c60b9c14a4cdf8aaa16ac2c94cdd81920a82669c32d0652107265fc02503a9312e2cf83790b4d31260568485086906260c4827e83a3132422b406d839a01b40e84c018132023c3d64bdd85b6215a59dc687150928ce1378a32963309a41624b038f960e92575c3570cda140c2c8863d0d99278e09c89e28b4b19f42e1835f0b492b1e34f86a917a12a9e42182d50fb12a8e3048918946f0f5c1ec83db0cf22b1c22648f5879228da3c4c2d1056d102e205807b09511d6604c89c48dab297c356431b88360a76321856c81b30364089c2ab0f4103d625884ff0a69036641680d905ae1f7c1288cdd154e20ec4df80f5004e044c3ac831b0b8620fc2aa829c8637074c36a81b516050a7618d86190b26069c13780bf053a0a8c171868113a220e23acc84110861d6437589d4822716a42d681d3036a20fa07ac82d154e20ec4df8cdf01b23374420883101ea289c41b40f590620b5c3ef883b18921bac1f287890956044c47a80f518ea13ec57580c715451e2641d87890a6613ec575868108022b724dfc2a7102523d641a86550806312c36047899076113c23c848515d620c431dc3e50a6503d641d844f08f212145758c751061036641682ab0f420364334831b1025036641682ab0f4233744208aa7107603d425e883709560a9c40988f50f1218ec13f825b0c8219142b785710bc60cc44df86c1107e195432581b5086610b406c82a2937f246436088430caa)) (q (ReplayFast.packedGroup 6 0x375c44787291106100469b84449b2b0f5c1ea85c51b2935e636286ab163a1bc41ec83d51b5235e43e585290eae12ac0268dd71552223c16d8729100637544414da9809a1b143558b1d0de211d4240888310da1ca46d4404d8d8a1aac58e86f11096222c2f6804d1006272427882d905b60b3c25587e70f9620d41288173024221fc0538aa098230944090404d9116212c2f686c50d562c743788687122a1ab443f84ab09921f2c0b98c1b009a0e640cf8c109b37068c4f388351b6e301c3e54b1d963a200c6cd8dd31bbe221c6f0888b1bc7068c60d4de18d0e33926efc84b1ba60f541ec8173064e153412884ab0fce17d42784dd39b362c7440187cb09922aa427882d505ba17b441a87e71ba6222a58ecd9b10960f541ec82c7163a220c68188870a9a37740b987ab0f96024c0e84ddd87aa0f640bc854c963b366c42582a7055620743d58681163a031c23e8987110e13d441a4ddb8bce2e326cdcd9b10fd3766153881c9bab0f5c1ec8dd5027e20726eac1a313ce20d434382e70e6a36a66eb888e9b37366c6d3c9151005366e6cd8883080209cc153881d0d02369c6d487ab003a221a6cdc687109637544478dd7111624544f2880305b20b6c3f387cb04a232c46cd8ae89baf0f5c1ed855f0b8216746698651103a28ec6c54dd58e5221b430c868707aa0f6461388870902151c25584e115521ab43e585ed0bea0b5416d888b0fce20d44018dd38342279a394c6190b62198c343845f06ae2c4c2cb8735016a069c14982e311b62072000c0010e52066a669c1b519a5016602c83729ba30d5c21d4d458be61ad261ec0b1187934d619885728dcf17cc26586b4873f0e841cf83991a6a0f641ed8d4505f21b9a6e7cc33058929ae1eb83d907b629aa6d3c3d707b2369a6e6c6ef02f20c826e5c1570a6d372604088da9b8f05ac18e4dc58956115c43f84df110e140c6e1c1550a692c761eb83d9163937061ec83db0d3219ec3734dbf880202bc2184dbd8c7e2e0a6ddc69f0d8136e61348a469b6f02ac1444db5816a11026d9c4c31b630b745544daf84ce0a126d6c681142d36ae0f982c29b3b367457c4da987ae0f6423a8d969b4f031c2264da585b62cea6d1c19f051136860588bb29b3b0f5c1ec844f1b39338e0558bb2946f0f5c1ec83db0cc2198c33286690cce225c447881d11061b8c6718a370ca60a642d34d9f866e15ca6ccc3d907b636626cecb1d15812c060bc8b009b370e7c1d08399059e34d4676884a9b330bfc3714d978d0223fa6cac34b06fd364e1338b670505338e33d8ce29b2305cc2a64b0987b20f6c5844a6b8cfa29aa6c7c6ef02e6139c2a64d8d8dd61b8a6c5c2a7100534a662882f71a513626163884c9b0f25744024d85866e20626c1c2a710452cde5288b8306aa2cda6c0c9630ff535fe10c82130bc6062c2b74d7d854e209a6bdc69f123535e627085489aef1cd44064d758bda15ca6b9c6bd078a1afa6b8c123024e019c01d4aaf873a2aba6b7c269050535b626b84e916c935ae304869d0d8135a634884ff0d9a18b42994d6788ca12ec6b2cc810daa15bc6b1c08b1ac3062c1444d5f85a61aba6aec10b19f5272e17c89ca9ab70bd41604d5987f6140c336843a9aaf0fe420c4d558b76354e19b846906353546368822d0d9907be17a81ef0585353e354810105891c862ed872095c710245714d4d8a6a14dc30b84af0e65352e25f86b489ef13dc3ab4af382022bca6a4c02101c1351e3288c5e971b19bc5c644cd9742133262ac6a318a91d36195874c965319ec5944d458d4a1a843518d3499a70f5c1ed85a0984b12ec5544bad86522eb2473cba111cd2e365c98b8c9763334c612490b8cfa242a48fcbb1123d13361e884cc83570ca40d54d1d86523472674c45119d131561d18c54991f0f4c6474733879a1cca616c0131859142e1e8850a89331a5c24c4b4987a22d22537c67114dd1d361e8874c9a7b196469b4ccf8652333a284c6910a112ffe3e48bfe9a1f0b545434a538b56294a659c2d319652ca61888b28939f1aa44e742978ca20a5a52ec5af14b933863378ce0978b19ec6874a298d0228a25cbc691172d2bee2af8afa933711545e2471b802e1c6a024c049133528ce3408a329663158c5984d35906a0e92563c6a7158d2f661fe87070ea22a0c1ac8bd896af15542d78b569a5f193459a4d238d2e192267cc1ed059133de1a5843099df181435e4ccd87ca16cc1b64cbf8ffe2bac4034c79876e0fd2619c2f503e60b224e7c10704e20e8c4e78cef05912c4e2d9835714df317421f401d8556007249bc1b50cfe311a397c257197d149e304821a89530cdc20d437985e609b414f40d58b8619fc0da835f0a4e168c12b824f1a79011e2268379088d007669888010ffa200c33187fb003a1ffc25480470bc60354402872f101617c42f785e50fb6094453785030e9a201c5288681101a149e0da85c30a4e24da537c8030d9a1b4c342863f0d260b8c5b187f9063a1ef44ca8cb48e9b140c27f8c328e5f178c06a88050952198c238874d101a16c439781a70b26165c31e8355184e1b3440388e189f604fe3408d22808f1ffc254866308e21e143fe8801008e202c3a6880d0b6204fc402872f0c5e18c40d383e307d6164c31e855b0d9a1b3c1118b488e5f198c3978681100e140c4e180b519ee236a09fc13f01a9) (ReplayFast.packedGroup 6 0x212c401417f809605fa669c02319a53376011805499a705a40744cb98f7219bc3cf4cb58d361a745354c7b85b61efa61ec1b514652fc62358bf08e87169c3a1859e986716f41b64c0b811610d25dbc273176d2fb6375869913a92ede42b8bf910592de626d84ef16c92dd641682cd0f852cae300858a963b199433388a896130b3c4098b038d4a0be461c4375885e0dd42194b018abe09bc32f4af989d20e92577c4ab0ec10e7e2de85b710e90e662068399073d2b260d88054958b279445d4ac38812197a560c2cd0fad29ae1a683a494ab1bac48d499784da265a51bc66510a9285e333884e93c70d8c22149c7816a26360d3898b85c6236a4c2c0810589260e2748b4087b310041ec404d809a34a206ac04d01a925560268ac4929f01344f142a5809a0a923bdc04d0ef5252e0268cdc91ef013459548ef809a2de244bc04d18f5052e026814a9127013465a488f809a302a0dbc04d036d222e0268bec910f01345ba43a5809a0e92441c04d15dd21fe0268a5490db01344e3485d809a2b2224ac04d0929212e0268ac2906b01344c5481d809a252a401c04d13091f9e02689548f97013447747ab809a260a3b4c04d13190bde02682f680ab013402a475790ae0b643f0473197ba1f0a2a2c331086913de2f2891c80eb157c5bb8b5880df01bc03a81d287b70b3c4f2431986320a821ecc47711910f5e25586c087ab0e8c26b839e875720a440f84ed0f7d0e8629a83ab0a6d0e7e45087d709d613645e8439989da135c2748b0286d702d4028c26d05450136028804d112628dc33188970dd6212a0fdc26714750146028884a83cb0d5c66641d78d0209b450b41878c2e174a06bc693056d014606b8051112e0bfc0eb405387d62eda028c0d705c6014c02886c503ca220c0fd880306d620d418a8b5d111e06d453580c7030d0dae06b86c503ca220c0fd880305e637620fdc04d00a601441d0839903f60c545638269186a0a0c03d8c3283f70f5c1ec813e83cb035c17181fb073e2074179883516ba223c33f8cd3036a07942e1888b10da0dac6c9880286d7013444983d907aa363c3e586ef055632e43d5836b10fd0f2e04c8418873f07ec398804d11260f641ea8d8f0f961bbc49a8b011bba200c24184ab0a8907ee21b80d705c6221c5608b5f133a140c41a863f05e610f440e80b9073e1eaa06bc04d1126035c328864b07b6225c1e587ab09ee1bbc4438af903f6220c00e804d11260a0c3ab808b0d8237144c887ca83f70f2c3d580d70d0207ea27bc7ab0c96194402688930d7a13dc3abc3a1073228ec638860e87970f6c44b80d7009a224c1e586810cfe220c4478dcd0c3216c44438d9d0a06309c31e863f0b2610f40d38729816a236a1edc04d11260f641ed8d8c8a8b1d6443f448b8e0e1d42158c16b1641035e06b81d7903a0e7c3ab40d7809a224c6e0889701ae223c30c85b115fa069c66f85930b2e222c31e8b8303ae1eac155826f1476200a0ebc0d7111e01344498dc1112e075c441850306ae221c43686ef090e2c020ebc3d707b2031c14b82a081af0f5c1ed81b5053e196c2d3404d8562035c43f884b009a1a342a2848b0f561ac44f286af015a05ac255888b0bc617d43f3825103422c8410a812305c6075c07582b8809b013444b83d907b620d447b881d0e52362a3abc81d0e630aa43d5472981ae245443f42b181ae21fc15887ab0556369a2a2c0d710fe1a3424589e50d5e222c2fa87e7034230f427bc2ab1005122e06b887f059e369a158c2b1110e013444b83d907b61f2c687883511ee0f2e40e839f926a362a158c0d710fe013444b884b0dda0ac43d5836b89062c02158c04d112e212c6cc81fb8552207206bc04d112e212c0fd804d112e212c325867911060fec22a80d7106a2c2417c86ed110e298415887ab18721f2c04c893510050ac602688970cf2220c1fd884b01ae20d458486ed110e0be43258b6318721f2a0fdc0d7073d07961eb83db0ead035e3468c070f96035c3568a6d0bea200c3f3819f1835035e026889710960f541ec84ab0976221c3768d90809b212c35583d507b21b1458e86f1009a035c0bc81e5100634dc43f82c70a9211f4243888310da1ca444785c119a637620f2c0d7009a068c0f288f110fd079606b8d9b0099035e02686c50d562c743788d3710fe035c2a28da909921f2c6bc818785561eaa06bc04d030e17141eb83d506fe0cc469b887f01ae220c1fd87ab08d6284c49488030116310a06bc3d7030e1eac69b887f08d61b143558b1d0de2212c1ec847b088a253c05a801909ee053c0b980d701221f2a0c3cd3710fe013436286ab163a1bc429486630d0e21741e5886d0b7a2fa41b58545091610dc6d484b31b2a223c30c8735170604dc28687690e621c6464885e70ab618c42e9859304460ac40fd818703c936561eb83db1b2936a6026868710961ab42fa87e704a204845fd880286d71eac69b887f0d8a1aac58e86f1109613dc0b987cb012213241b5845711050dae69b84f7009a0f5c1ec83db088a02d41b5888f1b2b19f43abc55f0b82167227bc87f009a1b143558b1d0de214a43ab84f7058e35e66f1880286d7186433187ab1a6e21fc23585bd0d8a1aac58e86f11096053c0b987cb0122132420f841901ae190c1b585909a6f013436286ab163a1bc41eb83d91b5236544368d790a86)))) (q (q (q (ReplayFast.packedGroup 6 0x1b026f8c60918ed37be34f86be839f00640e74ded8e920d026f5c60503da08526f4c33d083d379e25c83e30a7137962b085849bc7319448e8c8f0aae174a6f0c4ef1bbf18343604ddd8d2213fc3684a13865a0ca442f8a130f490ece1d783b29bb311c457b87ac951f18645474dd784d602841424b2b8ac22caa02cc0590a6d316e2018c5a9a4334843e74dd590422bac40c4dd3902a37361538dbc9b8b16dc2b84dc188ca16ec4ed414b829636f649a87fa9b4f0f4c1e886d282970a9c0a58814918709a44614d9b8a06116431d4a378c3228da644c71b1911346e19b836c9957323c63286ce987b1b4c3688691191d23a613888e895f309c407e8cf907492b4e26b8af8958f022c6b7498d829e31d2245c48b06b50ece1d98572922309a4488437b80be26321b5c33f082d06762048d1b0111052e0a5885882ff0dec1b1414b833a05fc0a58267158e26aa0a5c85102fe06744268465029632ac1b5414b90a22134232819d10aa2b4c013884706c6369c427868102952b4e0bf819d13552b1e01380af050a068c2028d10946f164c31e8b829357028405f80e482ff21440bf8a3710ae1fec4d58ac70f8526ae42a8687033a37044d5417f82fe28de61e884f08b60daa0bfc7fb033a21540bf884f15a61f0c281845b12ee211c51b884d09f202d45a6cdbd08792b4e281845b12ee211c0138d9a92ef16d41ab897682ff21540ce8681169a052c6e083630d02031c0ce802701ce05fc0d3814b06aa2b4c6d4cda910a5370604f8b4c9b6b009c1c2c34b0b8a0e126d3c5b51b4d29de0568a769b5315542d6859482ff01440bf88da9b4f0d5c28189769b3b009c2e2838704de02fc07380730fcd2b4e01380c701ce2b4c0bf85c5004e031c073826d0d3e075c3f3849500e607541c4857b00fe197a6cdc0bf013e03924bbcdb512ed36461fc843a9a431f5457587c6997b2bac44c414b818e052a493c0bf124d260e26b89829957099c0508b469947369442b4bcf826610f25a6c26f168f1a0406380e501c601ac3f34ac78e622cea520c503087927ee2768b2f0d8126ae683884e931b018c29b47ab958e1eaa0cec19d10b1198668987f482ff04f40bf8312879706c40e5419d833a2142183c6fd0e5606ba0cec0bf13f621540ce844f060e213c28183cb090a21341fd8661011602ac52087c28cc3121442680270a06113c070814f0cc22d1c3e14661804e038466f815d15920b8c65e43cb909e099c227884709120d5c05782850346214c21d8b4d0c7e069c4c586d0860f27ec133844f0d0211e423f82a1109a0d8c42382e3060e1f0c25e8bcf0832105c04583371356214a183c267015619820cec9fb033a13ec281884f08fe0d8c09f419d93f62154227819d016a031c4278307109a12146518846860f266c427419d8ff627ec42a844f060e1f0c0ce884f0796213424288470b6a0d5c4bbc43b0c7e190c368898d0b290f2e427844f146d067623c819d10990c1e4fd8855089e0c1c4268479090a25dc4278847105a16d41ab8b5f05c6236c0d38caa860f1fec4fd8855081a06744278489004e274417188db0362027c1e5419d8d020c1c171819c8797337c070815d00a90c1e4fd847f06c61a0422786d1179e1a4c41683070f8612f41e543079246075c1838055013e337a4bbc0ad19be248c4bb830700a925de66f897715910dbe1ab836e99bf00840b480e095932b2446d4cbd8c321b4a5e7c3f90c7e2f3c2264c7b8116355c2264b4f86560cb4430850308752c7625e87589617309c2c78648961328fc3f54af386ae1f1a576c013002e1102182c30511b608dc1614a3f8a06266a4fdc44f10b221444fd836a946f12f404c8a3e86d7213c28181b50cfe28dc31f8693087a0dac41649fb836a19fc4fd4a378a0606d433f899d0d9a0b8c309829f0cb61d0a518c1571a41287e1e78b4e942f149422649db866e2c2c50f49ad8d3e1af23adc40315e5198620480cb01121d6c09f441188222c743328669104e0aac3da80c7143619844d682ff033926b62088a368c6f031c48b836309f3009c49644118cd20aac3308a31082213e4576879f0a2a11f44ed86370dda05e44d6854f0772313c1fa46378cd2205427cc411146219840da84f90a2a366c063847d197913e62088a310cce0aac33087af142e0bfc3768d9313d2030c66f44118cd236745188411104a369c6c888290c6e17b43578b0918f510463348a311b3a0aac3cf8d911052369c2e0855f09f236346e088231b52104440f4dc1859e370417c88129b830b6459087dc9b5319a46ce8a3115da0aac3cf8da70b82157c27c8d8d08f2028c6944da78cd220546cec1b5146628c433081b5142e0bfc57e4d918cd236743308a3115da0aac3cf8699102a1bac6648d8d1b220c0c4aa83269b2327a4598cd910dc1276e23f835f004e170c4718b31070e0edc5b2851b13b536765188bed187a285a6cdc667055630f43d744118c6e10425bcc92f0d7a1afc30087dd16f20b5c3df4a318cc6199c4568c3d1461366616784109b2b1bbc44349f9836a27e26c9c1b511b50a960da82a49b23148402a4d8f836a0a940e94d8d82ea058c02a4d8b818e261a6bcc02301d134de06080e492ff06844bf49a388f2268a694c0e301d2031401080548db7195c32a82a10db6111a66fc1b51096015432d86250e8532862768ca09097) (ReplayFast.packedGroup 6 0xbcc6e4401b922a24d43da8855003622f45d9802b113e303c03c895306ee2dcc37787cb864e0c8417e895486ef1f2c5b941198992271200dc95b0d1a215408c82d305aa1fc43ea801b1b42029460688b7113e339445841198d5e099c51d819f116e17ec3f8402b97661a0442a802b107e045617981828057256c60782ad011624d473d889f0d022154133818314660b8c17e82ff10ba22fc3498955037a37e451d87f105a20454193802b11621bbc45e84c9194900ae50d88bf08121ed444f86810a5212f40aa86d109f6278c223813f06ee01dc0158118822b015c0a7817b116212f416888bf0d26286c44688670f2a0774367861d022939ee0548bb29cf302fc1378cdf10952be60808af8981b39e4606885d02e62c8273cc4e109ce227c45e82c717662032272c8bd05b20b6c16788550fe21f5441f8173014e13926b5c6ef0d850afe6ad812481ef0b6416d82cf0fe21f5441f80f7006e0afc44f80a701fa13ac09340f78d5203da15fc2db0faa0b643f882cf107e1aa435383a5006e215415f816b18bf0aac3da42bf858e048409282bf10d9235632b8c5e8d0716a43418d6b0ca61a7446a83a49ae30d2c2768c489ad735ac6f983a509b6027c07f8d708d07009c34d86010ac2215404f816b123203a4070847f017e020c04286830cbd35ae6b585de988331041b383511cef10142194c4196ee0e9420189df0d3a316c62083310d82113c241857d11620f942de8e770486075400c83729cef1a7436085e30b7a18d273ac0ad025139ce4e482dd05a61f5441f877b02e60bcc32589bd863a26f44aa4e7188aa2182550cbb7013e2a82606c171181928562af8a14830f1a4c0f081869cdf104412f86930c9139b620480c1089139ae2618e62964b0bfc5924b39864e0c7c0ba82f696231a4c15b89c101da2ce23d5c10104e21eaa560ce6916222b02734c80f05aa1ef2733c4110cce201a498c19512612d0e5a187e0969b19b45a64a938cba0fe454982a297ef1a4c5fb4e658c16180c5a04e638bea1a2616e86b48bd71a242f586ac8ebf1d243af4e61880a232272fc5030881353e01b803305ee09c46a788829cbb06141c14e17889e11a470b87ac9c3b185470e472185ee1c826adc89303d2356a72dc6070749396627686c284530ba415a82290d9d395e05487fb01462c9a72ac0ad164d394e03d807d19f139462f18dba9c9f0e6c1d1860e9c9b11541fd848b891610ea725c43d087602ec50f4c658d9a1b4c1118c6493b70cdc23185bb1442026c13289da9633099c58c4e498bf627b2723c6730505391642b87e105a620b2652c6b10d6a1a346524e4390ae1f8441688531c830b4c2fd88d88af715ec32f4e3f82ee36340a54de58cce0d5c2da859487d30f841f48caa999b180c6f2418384de060a42dc1a116550cae195832910b633344334e3d945e1a2c64c4cbb833232ea132c4b9095a10541324c81990215ba4f1c48f13c5074604881d09c770a1415181bf070501ae24a806b03a5011e226804706c538e60ca85b89bd312e46f44e3784ba097c4094e3592f6181c4c04e338b62164a374c6e90d7d38c636f86bf093e37866b986bd0baa0e922efcde1074908ee2ef823b0c4d38be1fe84188dd31ba433c8d73093e13ca3c8c8810f2121863338c6a8f2321843c8891c9a8b13146a24dfd8d1637f2716cb930d0e2242132c97d0ae1077613281dd138138863538e2099f31a9c67c47ab824e048c01b80330f5538ae1e1834e9c5320341af880697eb12cc5fa490d88ba2432713c42d1c4b0d1c1d24af995f21fc2711cb6718f938862ed82c89c2f195434d869d1c2d387e3538a729c3b156c2c84e1b834e172a70cc0a7085d004600b801106e124f61a585c5127a259a2d9c6190b66164270bca6b085938560138d109c2302c4276842f0cba0a0a6e2c3311251369e00b80150b29363e417869317692196194832f1b8a2192686c67f1a192c6606589b0950309a458c807b050506060cf8a8080030604000429d867a17bc14e48c391861fda31cc5c11c2102361fd8638801f023400749db88c6276a6c5c67f1b1d27e633f89f89a2b17a468a4d5988a23562425c67b1095238e2e188e297b31a046c54a558d32295231cc63917b132ae6d38caa801f0cec0074a378cd628da547c66b151d25f6197897c960319fc5804b138ce22c4a68ac6951a290c161368304854b19fc15246db8cf61b6a471c47f11c5032613780c888a719c42294a1f802e287a4dec26d1379295e3388a5695c317045704d6b89b635aa6a4c1751a91111e34084469bb314a46ec49978cf6265a1eac40d07a9384e1e18350952f02946b7439f8b52231c54b839e9c23157c4bf4e0f8f3a37e43cd4e0d96da1b02066c0cd00a9006e00d87f08bf313142fc86ac93ef1a044fb4e0b8c16180c5b54e098bae1592703c0a50fad1dbe194832f0ad9139607e84e5024514363b7850c9c0b190c2c944e589aa139457ccaf901ef1a9c1d2401b834a303c144400f805e065c00d800e8193032407b8088883b0424044429d853a10726c9cd93092a039a701c02101d1380619b8d749bff067c6db4dd186560cbc2c8445387f6114c6e84dfd89661ac2488c91100fe35ba6fdc9770b6a0d5c3658596947b19fc51e44478812032c2234df389de37ca6fcc26718e137de0a58b269beb08ac2c94df38c0e)) (q (ReplayFast.packedGroup 6 0xf946688d9b0a06130429b8a3102a2323c63286328a5b1a6429642bb81ee231c01f88b7044e22f421a8b2f18b60cc400d880d14fa15cc0ca87f10d82181430683a4844f006c66d880c81ef006c4068ad5117a089c3ea82db01ee2a1c41f40f78036203456a88bd044e1f5416d885501ee227c01f840508660d341388a851cd61a1c3f888bf139625240f68e8c844f03dc44f801b101a089c1a58c4918bd089e42a8ad5117a03dc2b3801b101a00fc44688670f2a21dc56883e508da2f4c3f88bdb107e097c53682cf0d1a12fc2578c9119322a0c38c87490e8e1cec63b837306da0d743b9821d1126048c07582b7044e0aea3b9c773059e324462086330c4227c417586cb195a1c4a63bc3450016003413f4c4180b609225e9c5f50c6a18bc12282d91d1e32444e486b5097e1c645e94bdb9a9e347a56ac85501ee227c00d880d007e0aac15387b5104e18dc1b288a908b6046c43b8ad107ca2b5400c802106e62174198867308662e46327880295ab2b5456d8b739b1a03744a94ad58c6e0d9408d8877086a0d34620411b890a36d207bc03f081a03dc08d87d493c7048c18e814112a9046e294801b101a0aac15387b510aa209c0b580b30236009c010848910ba038c473c0c312aa371a08dc16b15a903de00d880d007e12f404c885505560a9c3da882713c602ce34080c71a92254c4a5403f80363a6401f80f70b5221544638ad10342094408d80b309eb009c0ea411b81ee00fc46381a11d32227c00d880d10aa16a46f888bd182213d408d883e89eb006c27a880c81ef03dc45f801b101a3a6444f88e70faa02cc58e885511522dcc752883e96e7006c4068d0f117a2fb46be4acb8d6e2154296c6eb0d7d03de74c889f08ca14b407b8539097a239c3ea49a580b61cda473c01b11ce2032295c01b101a0a9c5108827066e21dc15587b502d62b2a07bce990036203420885290d8a37dc01f889f08ca269429680f7117a2dcc28188a901162dfc44688670f2a0fac295841f06622e4441f8b8f0e661c145e488b70c1206844d94bc999762e025c8c01b101a0a9c4138bd918bd03de44f84651bce006c40684110a521b146fb808b16fe219c3ca84bb072e1b54536898901ee20fc6ed807b13d6209a296c01b101a0aac3da8e9d1d32227c232808b003620342088b730a5a107c52f814f134a14a43628df716fe00fc0ab801b101a10440fb888d10ce1e5459082e30d9e1874647873707622d525b9c9a51d32006c4068411113e11940458b7f111a219c3ca8ba916e614c40ac87b5013e055c3ea4531991e1b346328a5f0a6218ca5b9ce99113e119400d880d08222ea44d2808b16fe223443387950a6a14dc25d83eb117a2f6c64785e3194e1b324d2ce990036203444f84650a0e1a0c3ea88e7813e317a341c4bd16e500fe74c889f08ca006c0458529101a104444688670fe22f243418b7f11ce20fc42a89a51d5a22f437588bf14fa31dc15587b5007e141c5d48dab0e321a3c5c84dab803620343a5835b1ab23a9a01fc79510ce223400d880d05561ed4232841116fe00fc5ed85031d4d2f6e5d48d5a807f00fc5ed4d5b991e31943184c7787ca119400d880d16fe223443387950c6a18bc1218245048e31dc2838c75029e0c741798d7c98ef185c5d884b9191d239e74c889f08ca006c045880d08221a0c5bf8bc90fe22234433879504be0b2c507827f0b9a215415582a7031606340c988bd0f6a209c37588bf0d262e3c5bd88e706c621dc63b85530c86106420d84bd06621f542c5816b11c2178c18e824316a931de1f2801b101a097c208888d10ce1e54324870711ca0fe41fd87510e0a22a41ae80c70d020dc422684fb1959239e5bf85c511ce091c5aa85e318ed1a0e3f88e99113e006c045880d0b5221544638ad11b5620fc16585cd05560a9c45e87b5104e009c34189510faa363425e8d5a9b572b444638e99113e21542d48bc90fe214a44d28ead117a2ddc00d880d05560a9c3da8827004e09b417989511b553ab600d880d1d5712ec5584ea989762aaa5e4c7f110aa006c4068e99113e2f2441f8c5f0036203402687d5163a3a9e4548ea5854e2f644134bc99d32227c00d880d05962f242e688bd1d0a1afa6adc9e3157f11fc55f4bc98036203474c889f05962f242e688bc941f006c40682cb04be283c45b4bc980362034045825f1d32227c165827f0316065445b86071a661aec3ea8653179224aa08dc11b1ab53a8e193832104aa0bda750c01b101a1afc6f786c31d0a20fc30682cb0fe13a7e00d880d05b63a7604f87d4927b121449e4e9b917e25ac37589609d33028c74bc7b500360aac4064b318cf220d459848e18036203420882e3133a1b4447088a8823b224c6ad81e9023a086274ac40108f210ba15dc25f05753a4e2f686d49d231ccc29c4e8f8d1612bc3564e8d820e0e92490c69312413a2e16982b69d131fc4610c2d3184135363658d4c9bb71a1c1f58dda9d0f178c2784e858d3a1a6c1d24e2184d235bc03d8e211b9d39fe2f6831a8037006c41382a91cfd3a0e16e89e49d031a34343883f05f222fa73fc9350f6939f61348a3a981f13246734c0d85ba27225b9c1510a69291625e8a4493c72714454420b841608c40f9401b84ce215400d883f05e6278c3258bb3143701e415049e390aa006c41f837793d601ec5d9402b93d6) (ReplayFast.packedGroup 6 0x22c474b885502f2006c40683b3107e0aec3f88b231af90aee01f88b110aa3a5c0bc80d700362034163848b09ca14ac45f82bb1a1114ae37685190a9513964aa8854891700fc4588e9710aa05e400d880d02421fc42fa82bb007e22c474b885502f21abc4e48e81142222fa1d9c68d1d12006c406803f11623a5c42a817918210aee01f88b1003620341d988bd09ca0aec44f43b3807e22c442a86ef1d4200fc45888551d2e006c40684e70faa0b5c16687f1107e06746be40d79d2e00fc458801b101a11f424188a9113e0ecc06b82bb117a122c25584e70eb21f52245c2bb1d4222f215dc01b101a0b1c16c82db059e1fc43ea82bb107d035e1d98e97007e22c442a86ef0a7e22f474f80d68767006c4068855007e22c474b8483113e05e41d988bd18221fc415388270bea39cc35788bf0d0a1bb44ea43b3807e22c474b801b101a0a9c4138483113e21540bc86ef075e20fc12f88ef0faa026413f803f11623a5c00d880d054e209c42a81791b2a1fc40ca88b70036203401f88b11d2e0a9c413885502f236543f8818d0316120c44f86ef11de1f5404c83af107e11f445483fb090e21dc227892906620ce459583b3064a255411a80c31d36236c73781c311d90ece00d880d04be215444688670f2a0b8c17f885d117e015c58843af96720c841c7c25705ed0aee01f88b11d2e21540bc809f1a9e04a213ec68d184102ce16c8d08807f006c4068c5f003620346be803f0956006c406888d10ce215405988bd058e227c31b83651152116c13e811b10ee2b441f28a6d0a722f4c41f814f16461fc213ec03f0956006c40688b7118e17b464082770d6902ce42a80b317da22fa059c01b101a2154059887704ea22a422d803f0956104443387950a0609f405a899b113e13b427484d70faa0e942e4843d0a6614d431f83ff02a23544399427d90aa09d44548027007e12ac4a98d8d01c2039c0458429138a227a13ac027018e2afc4a98d8c8167215401f84ab06ce0f9423683630a6613ec13088bf0a0622a448b80c701661a0463d889e84c319ec34c82ff0dd61b8210ec45b1481067634f8b23132a3632098c427085603a207bc2f304da0b0a06bc01b101a0b6c16782d90faa20fc3f8816b1536048c17b80f910fe0c7201fc03f043a1f5406b847108b611b43da88a910ee09d442a40d7843a1f5407b88c7116e006c406803f01ae227c0988261117a067415582a704f61ed442a88270ae615bc4d1816b14aa0cc431e8365117e19cc21988e10c9e278c150419d84c222f406b889f043a1f542f1819d0d322422130c0f7118e006c40688b7026217b413c827b13d904c600d880d01ee231c10e87d5116e14a409886ab10aa0aac15387b5104e05ac13087f105b20654724426184a22562098c0d7113e08743ea88bd026222fc52a88548263035c44f81310036203420880f7118e08743ea88b7007e14a4362819d04c20cc44ef843307f2193c32a84011152140c21e80b504fa1fc4507883f054e35ec41389870de909f62ef86051211067610e87d501ee22dc01f85290bc617c43f88e5913f6242437a86570caa192c7428433006e0d1c094812706c605ac040819d0919098600d880d0822223443387950ae630142b681950332064431e864304c20f941b986350c5e016c1128b4918ea2e5439b42618036203420888670f2a21dc53c88a90a06122a098c0d7113e006c406841101ee231c10e87d5116e00fc4468795074e0f8c2f786350c5e089409884bf07660ebc45e81951d0a1fc44848605074a1eac62d883f10aa295445f8b7b0e6e016c1bd83730a0621dc23b88a8826303dc45b85ef118e0f8c31a862f044a0e3c06b889f043a1f5401f888d0f2a14cc29c813100be1c243bb86210a061b1c454871b0d5a100445e89a1086611dc198836d10ed035e07b88c7116e035c13084b90539098600d880d01ee22dc463821d0faa13dc45e82bb01ae09840c8819916fe2234433879504fa1c0418d427d843a1f5445e801b101a104429486c51bee062c07b88b7032a1fc41288a03007e0cdc2b4887704fa18141d287ab107e39bc15583fb0f6a09d4454427d843a1f545018e850d8109d60b5802708fe03a2130c01b101a10445bf85290d8a37dc446886714422e2c19b874b06b614ac6ac88a881af006c40680f7116e231c27b88bd043a1f5415d84110a521b146fb803f111a219c3ca809301361ed40b58123025203ac5cb80d71702104c1328417067a237c4be82610ade2eec32440d781d622dc00d880d04fa065413a87f1006e0ac457c82e301ae20fa27bc4bb0bda2a4411342bb959622fa113c4bb1d25087607b88c7116e006c406803f044e22f415d889f08ca12f404c8855138a289c5bf8419053a22a443b83f909ee22fc35b8c5f116e231c11388bd0dd6006c406847f043a14d427d8939018e35f210ec47f116e006c406888d10ce1e540a7815102ae14bc10e8d79166114be3828bc9123913de232801b101a026425e841108320fe45138877138a22a414e8b7f14be2234433879505561ed423f89cb02a2055c2988c8f0a5e18cc367862f044613da4e5c01b101a14d427d82a7104e1a0456e42bb8036203462f801b101a104407b88c7007e22dc11388bd1d2a22a422d888d10ce1e5415d848510ee0f9442a82a7104e1dcc45f86990dd629f458389608ee7))) (q (q (ReplayFast.packedGroup 6 0x24cc41186690fda04c4355814b10da1f440b680ab11aa09ac48a89f305a620ec07e8dcf155e048a4f9c297101221b43e880ab188622bc09888b512e61fb2436c7ed02620b7414b8809116a21b44f1c0af183d21b6098868710d922a62e188a8926724cc428493b8346375a499c0bf052e20243f6813112660b4c16e883b0fa2351c4c34933852e20240988267135222d467187d10d0e24cc057886c92670a5c5d9880891f3099c4a98d491b1a217453880e090db23e444d42978fda0a5c436492d85b225ca493c5c3117b009c45e429790a20a9c41182970fda04c42fa867b0262150441d826d1649245e1df83b9071123ae1a5811b06ca100449d486d826217d416c89c911690afe2af865e841b21b443f820d01f20afa470c2e70e69232e09882dd148e1f42459c65b0b4d1da61af8e6c83db11dc33e419d840215ca098c19d026224d4404419d833a208c15487b0833b04c44048df912b62ecc13381fb0fda22bc03c85f119fe243a098c8b30822067409887ed03da1a7426b8403054e0aac41187b10ed222bc0ca85b70be234d4526476991c2112c1b2811b04de10a442888b5124a25845e289490d7507b60f68296873f0cc421142a58d3e33b417989eb0642093c4a7421995a6389a0f6c131116606743f681ed066208645358423115d08660f6833110a21fb434d8219054e208c15284cd115e0e7c52444cd880a2382211c195126508660f687ed1b06108c10c4429914a21cc46786b288471a6c20884290846112c1b288a50ac2046c43988cf04de197c33d86b3116910a619888af032a251210ccb890c02344c45741ed90a208640f644258c02275a10ccd83043210a45b98425063a2c7c4aa44258852217405f8d488433086449d44218042039a20ec9550639086632e864f0842109410c80e900420b3642e88028433193c32e8d8d02ea0bec40141ed880a29320f5cd8d01cd04c642888b3033a04c4569829703d6195c32a869d0d3e0e943068a4d04a20f0c10c88eb009e08e447e80a3063a0ac406e841c83d704c456986c1173a18341d2840311fa028c2428d248263214434d813103da03dc6c141318c0a1a6c48487d10d820e8c128883b04be0b3415382ab10461ec40f58b2110ba0bf401081090262216c26681d5039606d414c892d0a7d13360c5827f011609bc49341eb84a236340ba81eb15160862225ccc706c6245a0cec19d10a106de17b82c4833b0aac0ce889b11661ec42258955049e06dc41188ef112e0a9417e80c311b61da426688b48ed31a644b085df129234044bc41b7889625540b183af1076095c3b481b68897112c6c141b7916a27740db444b967220ec12f8cb10fa2112c44d809911960c9417182ff116a2d740db48cb9b1a254c0d880db0396062c13f4897919609d4582444b859a2ce441d42bd912e221a0f3c25f013602640f3844b057906760ce829785561ec2102c20503fe18c20cecd8310a222cc49281b71136104414b88a511960fec3598873004e13344bf81d30b8a22bc2aa8d131cde1fb40ce883a92ff0c5c4aa88e78186236a266c411052e22943598873004e0fec30c85b11166069c0d885cb0b2628dc6c688af0aa618f42ad85c50e6a25fc17187ed11ce133416b864491cf022c04c80e111ce1f42322c64504fe062c47646b38c3216c41ab8c8b0d650a5e5ec8275018e20ec1b1869316ba2e0c17184fb1b5a0a5c46d49dd8c3210445fb41b7836e09bc6c141b790a2226c1538823036e18ac0da817500420a8c45e80c70b82170c4528489115e21cc074833718252766061805493ab2b3c14f49cb813625f24d0cea31672058c43f46e584ae1b924cac4010c6e197a4c5c2d1162126062838b950a6925d623b844292b31a0451480c708fa285a359c3570b6a186458980b513162a3a2c6c4c901320b6c359827e846b163411a423b8b1a08ea00dca15003525262c68b68808f1634023432b8b1a0caa49cce35003524de6c9801a92531634704490f9a1a006a485ca3d0035241649b801a8c7318e400d49038b1a34820bfc58d02fd0a96152801a91c7243c00d48e19602006a463cae1003522fe471801a917b362c00d48b793f2006a3a1c743003501d603a801a81ab035400d48b18b1a35da454c90b003516962d2801a913f312c00d488d988e006a43bccc90035219e2c68c5490ab241400d483f96b2006a413c981003520365b7801a8fe3276400d41b7836e006a3eacc1d00351ed657d801a8f2b2d4c00d45878b0e006a3acc9dd00351c064f9801a8cff27d400d467d92ea006a0d9c1b300350d7e1af801a8c4b189400d46238c46006a2cdc59b003506d60da801a8cef19dc00d46378cfa006a2e0c5c10035170e2e1801a8c5719fc00d45bf8b7e006a313c58d1205177e2c68626837316340dc45a78b4e006a2d0c5a10035167e2cf801a8b47168c00d459d8b3a006a2e3c58d118d16662c6862a8ad3166400d45658b1a15922b1c5630035157e2af801a86cb16341b2453f8b1a171a1b1c58d06c514c613489488a5712cc71744e58d3a1afa1fac6e30cee08ea1dec3bd07e9122e25d8b3287673a3c48f42bb8b6e18ca06bc1590a7100fe25589c4803700fc458885501ae1bbc74b81790036203415387cb104d035e15d889f1d2e028c01f88b110aa3a5c0bc801b101a0a9c41380d7017e038a15dc8bd007e) (ReplayFast.packedGroup 6 0x1a643e886bc87af0eec1eb886a90a317c431743d79092198c214880107ae1bbc33188dd0bc6214435e48eb8cc61b321ddc3bb1091132e1e883cf1ce10eee47583bb094a257c26586be894b23ac252892112bf244c331885092431afc6b987b189a60e92252c8eb0d361af42f1892117c10eee47587b110020e4c1c8838b008a010c02083d107a6113c493893d10fa11ac22a87a90f2205e431b832105c60eec27184d3074a1a6c35e85d50da6225428a86dc87771afc2a8854b094a1a6c1dd83a4927b086449dc4df0d7d23ae3d888010dde23ac493c471126a1ea2475c7b110021bbc26588ea92431ec4400839307220e2c0228043008216dc5fd879291d72eac33188dd0bc6214436048dd8cc60e4c1c8838b008a010c02083d107a61b345f086930b6e20cc73e879291ab2f846ad46758cea3932467c66b1bf51de62f68778919719ac4bb48bd8cd61aca45ac6751c9508a63498228915f10a44ed43db8d1a0f6a183c015060d229624288ea913705ac73a466d8cda397a44bc5f11c7116ce33585b2910b04f44b7476988fe1da2372c1750dc921ce3378bf690c719bc4904219890208623adc4d90eb51bde0258e3e8a530ab456044898a521222247c529091d05f6294817c89e714a4279448d8a52123237ac5290de9153e29486f687ef14a41fb43f38a520fca292c5290a49148e29485228263153c09845498a9204c22a6c54d0261152e2a581308a8f151c09845518aa204c20bbc177026105ee0bd813082c30584098416582ca04c20b3c16702611446288813089ab135409844d389a604c22a1c54302611346268813082f305e4098447588ea04c223ec47d026111ee23d8130890f121c09843f187e204c229ec53d026114ee29d81308a2f145c09845198a3204c2289c5130261145628a813089bb137409844e389c604c21f7c3ef02611386270813082e305c409844e789ce04c2241c4830261137e26f81308ddb1bb4098417382e604c2377c6ef02611206240813090a30f441e986850d321b3444a483b88ca2f923d8c8490f62208e15587a8901316dc31747b186de10a443585c3117a0a9c40d42198caa1a6c34e82188de318dc1af85a288532124214813105561ea4404889112d21f943d8887d08d216f41b783cf079a1bc42f185f1111217041b68331104d2026424842902620aac3d481790f6221f43788c110bea1f923d8c7b10fa3178c37847b1909216f4214813106de2f843d888890b8218b441387e50bea22443778cb511b91ec62f6889109be35aa316c1a1003510a6208842907af11b41e883cd0de2178c7168b930a661a141eb442988da0f3c1e68429066230ca214c36f085218b444446f18b7a2f82214c89508da0f441e983cd0b7614cc31784ab0bc617b4214462d8b82157c1e983cd0b06178c2de862e8b5f12ec5f244cb89562f9225bc3d107a63462225c3cf079a16bc68d442991222eac4bc436f8852225415582a70f52206c42482ff06de27a4137884a86df212415587a908522254153881b05fe0dbc321863d08221bb43758131112212dc44081d7089620cc6cc887c896f0f441e7845b087510a61b7863d07a20f4c20886cc86df10442d883cf07a6164214bc4051c31052e1988d74826304c40a587b1055627e4404414b82621f4414b8dff1012360c09887d1052e37fc404841106de02fc04f8cdf1cf2015456482fb02950dbe1b781310fa20a5c6ff88090822057404f8e7912be052a1b7c29704a22142129c25304960152098c823124e0a5c09886ab10a2094450788af034228341b784290396008442e86f1064910a6098836f116a208c493829710a2094450788af0342283446581b512762024608889b127a112c214436f924e208c428829704a2283c45781a1141a232c0988897110a218c467893b1012235441d868d04be304444d893d10e616f435884cb096e1abc64885e3145e006c3a4844b18ee22941b7835700320db40e5862d191528366c681b1141a254a507c9270262208c14b8251141e22d446789e50d1a235441d48cf90460a5c09882db119d283e09886ab0d8a336437882d519da20ea411c927112e0a5c0988823054e20246d1808b015e226c13584c916b63a4c45749278f62249c1548822924f1ec414b82ab119f37e44044897912e20244678af7122a226a467c2970142368a44bc89711360aac15387b110a2208c493844b119e28260138ade924f280c49388ce940706d45194897881a0a9c57b8851112e208a4b7c13b027225ba4fdc63706be31ca4fcc29717d6368a479cb1b02510dbe43985b5114a233c1b748d5817e265a465c4110cca199c3348809114a208c13380c7121d21b61378a088fdb18ac1bc4297852e20243f681310bea21b444d80a911aa0a5c404826b10da226c46587ec8ebf0ea41a0875f07d921b6098829710121fb4428886d05a60b7441d87d102621aac02680fd0a621bc2436c86d0f62214414b880908d604c43f685f513f218fc346868711e620ec45a87d101fa14c24fcc6af026127d6054828692671a346af47798b6e1abc31e856d0ade1ad43738779001a13246f6486d852e20244998131015e226c05587d1099221b455587ec93e705d47014933852e202443681310fda17d446ac1310d5e1a346b7883a90db21b43f6813105a60b7441d87d116062142436c2971012)) (q (ReplayFast.packedGroup 6 0x28ba0d5c0410e09063602081aa808f011c7424093920a06d4519836080eb06d447140478776049c1c58393039225ac34f8653008e201403a858307860edc15582a707a21eb203ac5c10b8a06fc1cb886f146632f2023c38b072625ac34f86850c96195c23280470ff201d42e085c5031901d634f87f907160e4c4b586990d0a192c329858306620efc1a487ff0b7a0f941b6835500ea22c465f8b8305ce13ec09f87f6808f0e2c1c9896b024e072434f86850c96195432b86530596022c0498099008e160c1e183bf06920edc17482cd1a761e644498128808f17042e283cd137e2e0c4ee84fb1baa1e7c060804685970e2c1c98465024e25ac34f86850c96195c32982cb0c8e38dc20d8331079a160a165c12703160a9c1c581a112d61a7c342864b0cae194c13f82ab134e0f342c183c3076e0b343cd82cb0f410f362e081bf17460a7a1ddc1a3024d0e4e37783d686332e841fd8ba70a150c1e0bd885c824f28b4093869d0ca62db42c285c1145a049c34e869b16d6194c5b6858b06921ffc0e4880512d611a434f87f90d0a192c32b818d8ffe22c417182e70fee0a8445e80cb100d049e0208393039225ac331869f0ca6049c742860711ea162c2c2833106920efc2d486c30dde0eec0c682cb0fd21e0c3f1846307ca2dec5c783730b8218644d28632831b16a441887df0b820f9430c8c8d040218ca093c69d0d360e941c981c90c96195c329860711ea162c1db83bf0556063404582e9059a3004093879885d3022c1538ae9143a0f3a0c6c69f05d238dc0c642e98726194c47a86070b160edc1df82ab054e0d2418c83d312d61a143258657059a006c39a82e3117a0a8406587ae831b0e4c32988f50c0e162c1db83bf05560a9c1a4831907a60f342c285a9066207244b586630d3e1a144098817103e1f7400d87350c320ba413f841b032606341838e0487a707242348e1707a30b3440f431990321e9c166c6e50599049e69981270252020418c42cd8c96195c16643cf8f7e026440f43cd8ca6181c47a83930777094410d4393839225ac34e869b0d3e1a143258b41109a181c50c801b108e0e4c234873505c622f40c1884e872f201441b89dd103d0e4e41688e11029072634d869d14d6194c0e48e5b0b05072634d869d14d6194c0e48e5b0b1507262e081bf03461a6c569869b0d3a29ac4b5869f0c96195432b843303921fe430c8079054621cc3fb41c99cae0aac34d869d14d6194c1c5858b037e07242e0869b0d3a29ac4b5869f0c96195432b839708660e4c3d0807913ba0a8c3cf43978d0a1ae45d1831e87271a6c34e8a6b149d0e46155879887171a6c34e8e5a819b0aac3d3404587e20e02021c0cd008a0bfc02140cd80860bfc17c8d5d0f7e0b544094043808603341fd846514c2022c5d9436f83461fba0a0c61b048a18ca021c043081a20846ae80cd10521bac34c86e8819b35743df8c07102614c402282dd0fba01ec6d140459aba1efc603881304d228ec41284bd044e1ad404585fb1b461f72021c26713522f14022825712aa0944066814102921fac2988261107222ac1698a3b008501161338a3b0089089e23284bb072d011618f86eb008a119458c88a7044e358c6754045963222aa021c4bb194901061e6887d0eb20f3c1e883d30cca0f3443e80410faa2202020c3d30cca0eec25b842910d60e4c020804507160e4402183cd10fa0f4c234844b0f260dbc3c888008853212423d83d30cca16bc1dd84cb085220d43e844298b5e11ec214881b0776224454687e51012225433c86e10d0a1a8435186a5074a20cc1f782d31906151a265c3f102f604c2214c47b088d0f4e1e984cb10d610a440083cd10fa11a43c8c1a30f51132e424839307220e2c02280430082132c3c8863706be035440d87c908f6202444a85150812110a404c6691241132e1e684cb10f91f5622a8c6a8f930f3443e87598776224425d883a8b5f21241e6887d0b5e11943e483bb0fa916be1dd85af0eb221243eac6ed0fa116be1dd8891079a21f42d787c98cc6225437688488f5316f44af4759877622441e685af10f90f363ac839307220e2c022804300820f3420886650cce19a44008791103636845ff87a910d611dc3ea47a987762244261846d17c90f361e683d387a622221e6c3cd100210a4435834b06de1d641c983910716011402180410f92116c2388791117e1ea23e4c3cd100210a4435834b077622443ac88090956130c3e48c49104520265f28758879b20241e6875907260e441c5804500860104227845b08e21e446df87a8879b0eec448875907a20f3c1e685330956130c3e480b108660fe4200843b110120263ac83cf079a0cc41a5886b08da0db41a588dc87a70eec44883d3079a17b440447598eb2245440044b79122145425b889492bf0f4c1e783cd17aa0db452c862e924f126c251842c92430eec71648dd8b7a21aa3acc3bb11220e4c1c8838b008a010c020842906de21ac24088dd17c216dc3c98e610eb212ac27081a117fe398c3f248dd885221ac1b783bb11220e4c1c8838b008a010c02085e30bda1e4c2df855f136d1f467168894894b0d7c4ba43bb90920eec25243d789c61b0a1ddc3d70f520eec1b7880107260e441c58045008601041e68927122a264443e8a4517fd0f5e1dd836f126a20021ddc3d717560eec43583d7112a) (ReplayFast.packedGroup 6 0x1a1c67440ff8466013206fc2a71196037c40240bb8ffe0a9c15487850ffa140c22d866913e22674369880f0d0a18fc21e80bb1b3616f41f2870318ea187425584b70d82225459e40df854e237440782a90f3a028c20287fb0cd2140c07f80df0eda1ffc46f843306a20f0436086851339237e2558d9a8edb009c24280e886a32f0c0518405085e10cc24283510c7238344e78c190ff103fe051840509da05ac53b889b0866048c24283c301fe1c8c1a840df814610146c68163049e06cc3b688df085e10cc360848501be28d41a885c103a5237e27484d70da20e9434987f904e207ba3b6c0a3080a195c34e869f178604243b680dd0111237633489ee91970aa448a88c5926a1eb2030c0610a6522de25b8c74912b140c1bd47c78d26198c44a899d0f9e1b4427f86cf0c262dec3c087c50e6a06d45c7861719561c6c39985a518c21f1a44ac46508e211b422d87cd0f321f1c66387ce8e532fb43ec8239112a1a0431587cf0b96140c0d387291335225644885cb034e2bf2448c26f121508e63778238892f0edc24b476b876e1daa3f6c1b50fd9223e1358ac2911301a40328382910b09c40db810300a9220619e86b890d701e45d94849854e204235bc02710f515962e2896686ef02a4678843309020d4209ec99110b2212409e88c110d60ddc3258bb300f2261a1bbc377109104f63ec88591092099c49a87b9122a07ec4518bb30d6e01fc03c890f11022dc445686810cbe24a42b286c1073a04f2440c925047308e407a486b90862a9c435487d8d02217456b88f690d71a34435827d0fe921ae424826716b62b12424c935148520ee2db8e7e8e0f0d5c2aa83370b2230dc52e46f7957e031c37b87e6896b11a42dd83370ada354c2b98c050c86156400484170e0e12d426383929067028405f88f8819302fc04f8cdf01920152411c4df0d75206e30c8a6f151e271c2cb4809817e22da400c0c301c11fbe2fa8630809b2fec026417182e201523f2c5f518191f5602386be8f93011c69f47b589a6123c56643f58d02134c24d8407159a1134063848e8273138c35d407188be140c465406782562552026c89d00ce1fa42f88071106e0fd4451884d00ce1fa402687cd181a019c450869f1c4226b2024c269063e0c844aa804902721a9c160820b13cd0fd6134884d0a620be41fa831f028a25522d7c2f319da0c84442895480e301c42d7884c8e830c0c41a895502f60c9a2d7c0f50f9208e642e817b0f95069607786b881eb0c7c190816712a901c649a80710f9a1eb442682a911de207a038cdd90f5a042c0aa884d01ea198c33488a3103e2f5c17f8b29063e01c40be40f5821622742db80670fd21e3c42f827d114203d445189130a5a24646b9860f027b0e8c27940f591a617c45bd8b8f01ea0f4c12385af03c20f3a033c84d027a178c0cf8a8d04a2019c193413d834a2132033c21b042a019c09e41a58e8222843da88370d1a069435782d50f9a067c546825118a20854193813d827a08e23a0c1a50d7a011c44e85b7034a1af448986c30d361a745e584e309de1f341e38047113a12ac3da88370f1e217c49a87ad0cc611c40aa8b7b171e14e407a873307a62e041218af4834b0694450860d0c0a2f2c34e86bf093a182444e87410f93207c49a87d08e8316dc15ecbb9042315bc4cc85530e81069610881a50f6a20dc34686af05aa306c3e64211909a084415e87ad111e3634180824d063d0af63da88370d1a0af43e682d50d5d0af642682bd0f51084644e884d0f6a20dc3e482d50f9a0af440f82110fa30aa43d642119b6e05ac10883268f93336445147b5909a26843d6884d15121ea6154881e87eb1a9437083f505851e4e0b3817b00a91d9626783bb0ec908e611c80548f2319e428a86e080eb18ac03a47838bee0e5a3bcc4d309c62d023b9c0af1a211d6625385248e93100c26888c88e83099c315865e8e47011c5bb8df307491c6613182e71d151c4603281ca87571c443df87410e220eac1448d308e231d243ac8155104a07dc38888c508e226642b983310e3212ac39187610a6a208440c84fb094b18dc20084a48eb320940ca8d610fed1d260548d30875720940fb8711118a062c355840d0f7e0eac4cc857306621c643a0c0b11a611c660678433086a100438c848c8a8b15142b9434186821cde3a481c88e331204242879f1a621c64414827d1cd6204c6dc87be8e33113c242879f090211dc4108d310e4602a438c4723881a1aac2558d6d07561a6c0aa88150a6a243427d882b0dd619dc31186dc8e3320940fb8711118a10141358433066231f42b9471799f61fda388c7dd0be220921c5c8e50355049e309859c808f1c44023838b0d361a745a087b5024e068c3fd8713854e024c40a4711808e25ac09386850c96195c0d187fb054e0aac40a87a3017e2e8c1504041808238f2384c0410ef11c1602089ca8e0701043b9452f808214ba37dc041170d1ba6020898a84cb010413246b98082237a2d7c0411bc5151e020897c8a1701043a044b780821c8a046c0410119118e02087368897010468e44298082319a20dc04117610f5e0208c2c87a701045aa43d180822ef21e7c04112390f360208bac877f01045c543bb80821bea1dbc0410e050e5e020871887270104541434980821c22174c0410e2d0b3602087128597010438841c98082))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c2bb88db13521934325808b013e0b8c17985990532121c29f81a10afe07c42f08593116e046414d45938dde1ec214cc275017e236c17982e30aee09bc4d4883316e606fc20688090f960a6c11989d1121909d60e081b10376363414c8577011609d4421809f05c6069c40483f505e60bfc0e0818b0b25210e41982f305fe0b8c404881116ba1fe23d8c6bb0dd3138c3d845938fb2267c42143f58cca0fd213ac1c10362363456c41bf837e25446c6859304de02fc2bb80e713521ba413a88da8dd3228c40482e305e61ba213ac1c10376069c4d488091b5a0c9444c8275038a237a40dc2fd11cd1c1e3498c26837f07040df8593101209bc05f88db13520b8c17988a30dd32d7441b46b782f2120c0744593817e028c2bb41eb92a607aa2bbc9531b1a03822bac1c1037a008442e88da8843240c3ec43f58b620fd220ec1dd0dd10fd630c87350c7a164a0e2c027090e039a0e0c1c1038a1f2a13ac5b111de028404f88a311f220420e2c2911419070613781c104ea06c46c68421083a07141fa88ac8843031c210887c87eb212c17f8116838b10740e082750362363413781c50aea26a435b80e6838b10744048665038209d40d883f51b1a069c13783670b6a117c2bb80b51352039c01081c510ba200c05188a31a5e1c1c45d457788be0d5c2da86651805107613a81b10aee107214cc299063910763628809038209d40d883f51b1a069c13780e7004e00840e2885d100610740518d2f11ad107620e8809076319942da83b0883b206c0e0827503623634137887101ce331420e4871804e008443e887090371b1440481c104ea06c41fa8d8d034e09bc1b3881b01ce00840e2885d10fa200c32680a3166a23d240dc275036215de6c685758186107614c841c87eb36344f989d901c50c5e010885d063909d64bf881b0395070e03886ee83832dcc227880904ea11f4376848709061bbc0e0831d05c6217417980210396075414c85a901c2022c45b829b013e046443788bd1145046608c81c3151e1f6214dc8ad16ba20e20e1c11915e5070613a86ef0906121c376847d16e6113c137880912aa095c4bf83170186200c0d381c303820384460808b1a5e202446b88f5196e238445d427596e609bc13a829b12aa095c4bf80c310fa070407080a309110a6e404827506c62dcc137831d10ba0bf417f80210466072c0ea8299053614fc070804700fe197c2ba85771366028c24483f512b109d6404827506ca12140138b73089e09bc48e824312aa095c4bf80c31096069c0e180e10116244c4568899013e16c430c87cf1cba12f44e9491392b620242d88913046524762428275004e20245b9831d09ea072c42e82ff053216a42e281a71a9208cc4ad88f5122723bc486cb9f1146027c47c48f591ea22b247ccb1d0fb123de47788f58b96229a477c503146d238645e880891bf1bbc46048d790ea172c43d48cf8936148a460cdad089e26a446d8233034e120c45188a110de226434388cf0e6922de4608879117a22aa330c8110cc222ea40dc02110ba283418e43b186ae117c40d43ad87620eb41b6416582ee059402a489586ca2022430c17707e204c2323c6470fe30aa43cc46c98906137c47e4647854e173e49a87bc86eb121c55e435186a20d6c613874b0d1e0e5a1a8c6c90c92163c2e7428f854e02ea146c3551b220dd207fc0a70f3102ee05d850301fe0a3c4cd40ff851a037c08d80bb05ce1b1407f82a90c8d03fe07f87c106a21f3207fc0ff106e09ac52340ff9b7203fa323c7ad0f4236e43cc45cf8b9e0d6c1ffc74703910a3614680de86a309a4525428d823602ec17382e30d8a0a341a88857108208cc024428d855202ec147828d02360bb4177866907fe245445043ff89861a1c281845b00c21bfc576843d1a320ffc1d044bf86d214ca06fc11b01760bb417782e705c6116c36287fd0f0a203c3fc87fb0d0e037c3ff82330b7a366c25584c3095e12fc3de8c271a9a323c0a7889506460f4c10685f50fb50a461278d8c81bf1ff43c2811b101e0d9c148880501be202c34380bb05da0bbc22d8c2719ce12bc25f8c8f112a17b42db83d285231a1c05d82ed05de140c22d866907f612ec1488d591616116c4308061143d037e2b383670236203c20680df0abe16fc32389b709563a1a06fc43706ca0aa406f46478236203c1a588c70fb610146d98d2c8237116c334811b05521fc405d82ed05de0b9c17185030d8a191c44a806107d612ac29b863502ae178c46b88b71b761e8246bc6f50d8522de2f18dbb0bc61f0415887df0be220f402386c08883279c49a87a0823702ec17182e705520a9c334828f0a06116c4cd844102360d5454085bd0b6e037a030c0610a6922d62af85848c8f140c5768437169e191c50f88b5153a314c1d0c617191e1ccc1d08533098212da323c50315da10dc5a78703116d133e299853702ae133a148c647052210f22c7c5030c8610ec31e858f184d1fc605d850308b62d342d88293146d046e3fc8915106d037e402879d0ffe046c40540bb93a20a9c3f880bb054e1fc422d80df0ffa140c1b3899d0d221a3c6ac835b0e962ea41cb47f1933a1a4c3f880df07f60aa422d8bfb11ba12f420c8ac711ad1fc615480df0a06356460c86d306aa184c46e84bd0fe20a0c04589c491bb24d43cc8a970f41232e49a87a286a3) (ReplayFast.packedGroup 6 0x5860b081708757017400f428d81160622068c0d1051a211c1d589910ffd0eae1558347854e1e9c159c0db10310a361e184ed068e0a3448d87d5189a1b0a146c3c309da00bc14684a30902086448482b310a638442db85e309021fec0ca8e550a890ace10c84a309da0dbc2ca428d8786264414687fb0dea15fc1e18347178e2424017860f0bae175415388531212178c40a867b014e1952146c991068e0f0c27680d1005e0acc2bf80a70b52242430784ed0b5224242ed85d50bae178c52a86750cba0fe4327828d01ee1c841d5879f090a334a146c4ed14ea399c52a87110caa22ec412883d114e1a4c22d8503051a2e0c0da85a68cab13b44988d130662312421a8655036a227a388ce67173e202c3fc88070d2616dc22d850308762dec5c78b83143e1a7612389cc8ceb16a453a8433085e0cc4242865501ee09bc32f862b0b8e19d4515880a8ceb24c445d883d0ca6229a32ac3ab0f3d16a632a869b0d3a3894219457f8696029c2bf42b387862644276828b056635c41ec8674856700bc1e1899114aa0a2c2d484ed08ee31a415983310b8e1c44389c2a710151c462f88a2a8b530a9c2d447078f720a3c3d74347868e0f0a37bc2a9102919f615587fa868f0d1c33e46db95d234c43ce467d89da029c73b467595d216a2329c6190e0d16a64038b9f01bf037c3fb40638c320d643a887470b5226d4318806307c60d2417784288b5317a42fb874d18b207222c9c5f70c5d0f2644c828f103d034606883c2805700ac17989bc878721341e187ad0556264440243c381b624d46c3421d854e2012068c21d0b2616a42088a5509da0d9c1e1846d15d20aac3dc83e50b7a0f2420086810ef61e845bd80d1082229543dc86810ef61e845c7843706620db4329867384de21f2329c05702de095c6a1871a87930d9c2468296878713b444d816b015a048c0408d4900760f0c1e484330caa24222d4c59314aa2644408801d0f3a036c4d185998fee02ee05d8806843b08744c887fa843b13b41b3802f0822166459389a3015a32844278361086619cc22784830cb20fe432783e50b7a0a9c40a821d10b2212c66f80b5087e0d5c48281b50e86214c3098850843b22f410e81b5192916660178331164e029c1b389a30d92213c15385990e2620545758e7910b1166642985bb149115fe27689df0e450f2627683c1079228d421a889b0afd16566f98b771681164e37784390caa1a6c34e83a509da1b0c0538a348aff100424645238dba1b7c181852289fb13f433a43af8ca6158c35e8d730c1d0a4659c8291075d15de1768274870f255454a416787e200941c3402f805e1f742bb81668afb06cc54a457b88f614543c884cb106915de01787dd055215da2bcc6570d7d15de49a879a894f05543b042b3880227ec62d86370565128e377893c892b34f4454444d880211d4217436f89021d2218bc5b1123d0ae670e86b8855b184c5f942a38c5e089423141278bc615f42bc81270c5d09d6318844d0c5d059e15387da805f0c5c01787e3094e059c2dd836e82cf059c01787e3094e062c25187e104720dbc70087f282cf1f840b387f505721f6c133886b1351059e0b380b50946032c584416782ce099c18b41678fc2059c4c387df0d261b1401784a3081a0a8415182e305fa26743f580db036a123c1b1827482cf00bc3f1862b0d0201c43f5402f8fc200bc25184950fd60fec0b382b916c60ab22bac047057d125624a84be8a1f0efc1664167892a059c25fc6810305059e3f584bf0f36128c3f0850f05721f6c24a816706421bbc3f981d10f75059e3f0817b02ce01e456444958fc20b8c17f82f30fea1f7c34984948a1f2ecc18b44bf81b61f82022c3fb090e012c011804517be03a218bc3170fc100ae07b8893046e00aa253c2b912b61f6a251c2b90fb624543f444958e6a07060da85c303810ace200847705651136031846288731bbc49d441d9216386c14f42b985721f821e5c5550c3229442b683690c5d0de636786d30c7a10e218bc7db05730aac01742b386be19f447f81490a490ab63dd87da85370fec2288503101900be06d879a805b00bc016826308390a6618e831f04661e4a13ac449088a128c29241eb83421c4429341d786f2071e6e4896c83830bf442e8955153d06fe3038601074905de1b085a6827f0d541b28ab30c563252022c05519ba05dc02280e706aa345a084c65d172103261cb850e818f03bc07683ce81430acc32082b88113099c4874073804205dc07340518382036c05087fb08221a04063826f146610240c181a7036a01440138abf08fe1bdc3f384951cda1b6c03983551b5217140ea857b0711014606d81c101421fec04480a3109a027c3e18a33036a069c340840904de022c2088051018e211c1b18a29089a113c23e84fb097a16c41138857144e214c023865f0aa6165425f892a81131a041378a3303062d1c0d880890369028634080c704ce243c61789b1014206c45a3808988fe0d8c5a3847d018e10240648089027e050c2538759132e0422028c9350d02031c06d87fb037e20b40eb899700a20b8c42c81a707ea06d20dfc0db055a06fc5ba41c181b6213a0dfc26f13ee10240d880c88233092c1e540db838204640e3857501b60c5a08cc2751466046405f81ea823309d440d895503a616a40df88090382113c13780bf10da)) (q (ReplayFast.packedGroup 6 0x245409d417d808e1ecc0be802f00ea1e7c34f87a10d321ee4173898f074e32e4141877f0f4a060e2f885b7171e2dec6ee8cab048e0f4a0bec0750cae31c409dcae90f3901d6141877f0f4a19843d1813b0f5a00ac3d0817d0306098417487b90d262e3c5bd80750f662244171885d1bba015c28742e98f461bac17f871083071e8c07b82830f4600ac0c187a082fb1e8c01587a1050604ec3d68dd902fa03dc0c1c65316ba060c3d7417d8316256c3ce802b0f420a0c0be8bed0f7105f6130869302f909862de87290f4d05f60da818b0cc201d43d98195005e09440e681cb0b8600643d3833714b504ee09d817d01260a0c3d1813b03f61e740be87a70b7a11b401587a104c21ee434987230e6a060e171818284c30a0c1f280470efe1e94375896104c22954551861309f61e64017862f18ea28c42998141092a17dc0a884b1079d05f63d1804700561e8420682830e5210945698b9d07b203443d786530f721bac4b082ff0bbe08d4192804b009e05f209dc7a300561e8414187b30cea1ee409d87a70cba1a4c42e82e90cc206d406a890b0f5e196c28187430c261b3232ec13b0f4e1e8c12b80250cba06d42e181d28cbb1e8c33a813b0f4e00ac3d087b90d260a0c3d982e98c32198439a86cd05c6140c20e87af0cba11dc59b413b8cc219d43dc82830f4600ac3d087b30b7611b45bd840d0efe1e945c78721005e1d042f185ef0bca056c02b813b034e172c0da415b87ca0ba45a483cf0e4a31d4668815a8277094442e841d11b60c7432b813b121205f23a0c3e5191a09d431a81b50c26118c02b805d10ba0dc420e835511651c8614183e50efe1e940fb85f101a2323431786350f32185c123870319a21c6c1a48c6107251c4634c8e3085071d2414187b90f461ba63a080f485071e8c11c8282853b217418f42838e921c443d187210f661e7c07a82e30506138c27384df0dd2263c3cc87ad0b9233bc35e8907005e38843d0829d04c616dc3bf87a50ae60cfc19e817085071e8c3a4871101ea0b8c39087b30b6e1dfc3d286bf1bde1b0c3ac8657131e1e842f18c7105060e9c131802f015202943d68799170215cc19f8170853b1d2438887210f6616dc3bf87a503161d3404587590956138c27386e9053a263c3cc85c919de00bc0cb818f0882069434982e704c61e223acc18b0e921c4451686be8e9b358438847498dde1e8a388c79d0e221e8a394c1c111211c8e3d787a706c22414359c4110d651c863ea87c90dd11c4611c8ae88da71ee433acbed0f45198633187b90cc20bfc3d1466188221e7413386651215190634c888e8b8f0cf455b85f88af712044644577973a00ba2adc7d50f922b4a163ce5705050afe4f387a0844b18d4112862e834317140d084f4841b19dc34c82be823b0b1c2b5820d0bc60474090454986e232bc1b6452b808e24ba294c1a1005d12be399862e892b156c68a407580ea18ac0da826f13a911ce2de8aac88c314145e742bb87d60dec15d43518a06309c2ca86d30c8218fc1a8843a886312bc6b48e8e87df14ac3b58ba48533098c17389c0843311c414c8b9b089e11c4230880708d6201423987ff0532137c1ec880b0b6e31a419882190d76178c21883ef145618da218c21909be1aec2f1880707b2202c2db8c69066228ac71443ef89be29d42008c72853311cc3ff846b100a118440384710ff60a6440886ed0af61a843518b6b09ba280214cc80f08d620142308807080211cc3ff844f05320fbc40588c909562aa21f7c29919b2203a14cc80f0d0e1fec235880508c2201c20084730ffe11c422782990ff239a4270817307b2202c1f781ed0102029c09143ef900a100430c8b3710e61a043fb4299901e11ac4028461100e100423987ff08e2113c14c880b06960dbc464843109c213743de8b6b05ba394c0174299901e1a1c3fd846b100a1184403840108e61ffc238844f05320b743de84e102e60fbc0f689fb0102048a1f7c17309c2198c30c86cd0e6a13ec171875b0a920fbc5b586a718710a664078461100e11ac40284730ffe16dc22784950c3200bc3fd8251101e17b434386630d8a1b3439a813705c614a43408d39053114a63c285770fed12562f686870cc610040f684f109561252253cd5100c20b3205bc0b711a91146443802e88431a9417c86de86fb114420b423786fa00a20f8c75d03e208dc2cf408d8aaa0cdc19e808c854b1f4c15287d70bda1a3421085290d5d108634686470f7e37e44f282d3005d0f1e15582a70f32036c3df42a58fa60a941c8c6470f7d0a961c887bd17da08e448a87d90f9a0a94394439181b60e42152c5b705c6217402b87c683871d1c37d40f781b62fb43dc813d127d00ae11c8bed01b60a9417987ed0d3e2a0407b89eb005637242e383c718760e741d1860116ee12ac279867513ae10840e187b9094e21ea0e1ccbf019a070c32ac2ab0f5d171e179869f13d637240d38bed0fda2a0411c85c70cea23d432a88ef0cc11956179869f13d637240d38bed0fda171c11c867511ee195233ac2f3097d19566fc80db141620421e3cb9d04a2068429383c704da0bcc6f58af107490d161948737068916a63cf88c3102515fe2bf85388b2b13fc62c457f892614da100c20103fe26622a2c4ad082d128e20b83fd0d7108b61168df4878708ac0d7417185a21a4c3c481dd0349) (ReplayFast.packedGroup 6 0x19e410a821b0c4e072c0e6807902fe019411b8448839f1b14119411b82360f1c3de411b823607ec1c8411b82360a943e0411b8fa61c1c37587d90b5a1bbc23285cb034e1f143c0802b0f7e046c02d8367066e2d5c52e83e50a7e062c2f8837304a2073a383c2a50f8200ac3df82910fe117fe13580a90bfd03ce079871f05991a6e03a87b68b1b17ec2c6466180a220820dcc1b903a5128e3bf878701b61e2a216c6bf1ae61f242698b40878b101410880a9031636ba046c33f011909965c08573144215c42f782650ab2128a1e0c4a7130507de34d866083430f041e2842c805f0684017411d823a00ba0f8c1f703e107ae0f5802e8dd3382c01746cd83ee393a068c1f701a10ebe0fb83ae8233046401745278a4e00ba0c0c181005d1b2e0fb8d0a8d8f377c017425384a600ba316c62d005d19d6463802e8b0f161c017466f83ee3882330ccef005d19763d5802e8c97399401742b1856200ba320c1f71c8918e60fb8e428c23216c017460f999a00ba306ccf9005d182e31c802e8c1337ac01746059bf200ba301c1f70ead17fe51c802e8bcb07dc4e745bf951a00ba2cdcc71005d01b60fb806c8ad330d4017453196b600ba296c88b005d14ae441802e8a472c84017450f90fe00ba090c121005d13e60fb875c899f2c5c01744b183ee269a019c033005d083e107802e849b0934017424b849600ba01ec1f7007912a60fb8610894f181401744a18c0600ba24fc1f70c1d0946128802e807707dc01d41f383ee07ca10bc217005d00de01b802e806b00d4017449d8c1600ba247c60d005d085610a802e8437086c017438f8c1200ba0cfc19f005d095612a802e80932ce41c78048884310143b943ed88fa152a1f5c2410bbd0e864aa8b84872b3044017438d85ee0c721bdc52b005d0de602781631a510d7623c88fc83d307a4017433b83960734013853e85d3028c64f8e6c8427084c01742bb8c6e1da2130c5fb13310456232846d08b6045415380511042207c40c8219818213e208ac2a708e21e8c466879f0d02086408a87a0843311c4153879f119a1a0403a87b708da1e9c23287ad089e0864687879884330a9c3cf868100ea1edc3d180d50802086401782610f66029c67b4261832a33aa10cc0a704de21f40b7803311e504360518d3681e3014440a406187fa13fc348838d0cc61b3430e8b971302129c5bf85450432018429a81ab0e2a1c7c005810d11ca1df4078421988da18ea106c3bb0ee217fa101c68f17dd07f610c879c83eb138414b417d926a20120adc04d100901761f683490ec5016609d828300ea1e7c02c805d02b6181c48c8707111e196c51d415b80b2017403a879f02760a0c1d286010ac22464447870680b304ec02c852d041a1ecc0ad8e7d0f41056e14180750f3e1c1c3dc83a30d260b9c0ad87350abe16fc1af883e82b71b042f182830f4e16f41f289b502f9016603a879f027601643d0815b0dd6080c3dc87b30d260b9c39a817c82b701643d084db0f32135c3d6849d09360e8c09d877f0f4a1af40ad85e30f6607f40c187b9093e1b7443b8e4f106a16dc12a84b50f4e09ac32f85530ad2166c0fa856d1afe0cc4444405989420e8c03a813b04d22bc429882c905ea1ee40f9826916b601643d9420d80ea04ec29686bf0f72080c02c87a080bb1ecc03a820d04c21bac02e426180ea04ec6f0842100bb1ee402cc05d00b108363d987a1040604ec6b983a50d7a175c2ea828303061ee4320852284071bac0c187b883fb1ecc09d86bf09ae01d43cf828310ce1ee4383805d06c61ed20adc0750f3e04ec6b986bf0f9214ac1d284a102b61ee40fe861910e61e841348dce83fb04ec6b987c9074a05f62af8c1682b704ec35f8d730f920e9424e886704d6083209dc64b02f901ee37686e880bb0d9c2db82830efe198c03d86190aaa017414580750d021ebc46685030ca62d341bc8133057608b4285407b8f461b1414180630f3e1c1c31b817d03061e84574879d04d2244461a8d6f0ac601ec6e740638c5601d202ec5b705061e7c08d877f0f4a016e2aa86190cde29440d6859506b2018c3a887470e761bec317863107d6092202cc5b705061e7c33787a50f4e0f9423680590c32155464685950c6606b42f185e50be217bc1cb87390492017c29c84ab1b7501663d382830f3e11b41f285b702361aac3bf87a500ba0bbc1768059071a0e5427f815b0a660dec2558e510c6901661f2805b0c2e1b2c09d805907410176141879f0cde11b41f285b702361aac3d28ddd00ba18f4347805b0d8e04ec1b6856d0387070c1ae413b866a0cdc19d8397076e1d2c386876706ba133c00f837080b718bc31986fb0e8e1c3c1ae836d06e20cec02d801e80bb1e7c33782831bba11b41f285b702361e9436886cf0a0e187409d836d06e60d7438d81c300b904ee19b813b0f59060e1308183005e01d43cf82e70d260a0c36287070cde1dfc3d287ad1bb216dc39a8863171e2dec3678ddd09f6184c30b873315d21e7410182e903fa196c63842e98f5a1e9c247833716a2110a101c66f05ce1a4c36786130e6a1b14383865907f207f43d384a90116368a0fec5c310a9060e03a879f05061dfc3d282610f5a0b9c33785f10b6e060c0fe84b9067a0f8c1da82030ae507f6173866f0be216dc0c184b9067a0f8c1da829903fa15ca130c0750277))) (q (q (ReplayFast.packedGroup 6 0x6760ff819c8fc7204c14788388fc31a7c32e89ad18ae129c5a0411b88ee046a3efc0b109c223ea3eece1302511f6e15b86790279129633d84a48fb3099c55247d78cee1b7a3eac0210fa70c0c18080548f9f1edc3e6c2a910511f1e37b87a280e701cc56444c18cf60bfc37040318bfa1304018833507691f160b583268f831f043e1c6f711951f0613382c68f7f214c19b84690bda16ec41d857304f608143fd47bd88fe0d923ddc03302491ee601981288017120c05684e1085d000e005800302051ed60568e948b0b178c2fa85290b091ec626889428f57144c1f5479b89b2250a3ccc1e5109d129618486de829302b427084348237100408d84a513f605243c8cc5b0a491e0630984fb02790f065a283c10d79112622481490a4913ce27784f28c1b03f4306437d87f60df23bec02507e200cc03b477b87e201da37ac037043510fe1fd8a1f087d1bb603c80888dbb042c35d43eb827a0fac37044f389b62d0208fc5f114b9042e08584f2807b042c01e4039821600e2021c11f00850496092804289cf139c02144d589aa010a0aec15d0085057e0af8042806700cc021416f82de010a0b4c169008505ae0b5804289db13b4021409f813e010a053c0a7008502960528042815702ac0214037806e010a275c4eb008513be27780428203040402140fb81f6010a07cc0f9008503f607e80428d8b1b1437a43138d8a0c4a18ac6c50629149636285248c531b14314413d8dba04f2370c6e102791b7e36f813c8dc71b8c09e45198a3204f2375c6ed0279188e311813c8a3f147c09e430b861604f2186c30d02790c0e181813c86030c0409e430f861e04f2188c3110279146e28d813c8a43148409e46258c4a04f217cc2f902790bfe17f813c8daf1b5c09e4309861204f2352c6eb027919de33b813c8d471a8c09e46a18d4204f233cc679027919ee33d813c8d331a9409e43ef8d3204f2063c2d1018d01160b2804487ab2e841f7402d85a200b209fc437027d03fe1ea80fe8e1f193c549442d808e10b2338c6710e1d171e26285c683d709440f5458f8cd6163a27bc46509ed1cc655087308a8b19947194511808e1442081c5bd02050d06194834087fb0ff42a24377880a0dda3b9c6870d9d119e2338a44830f17a40c34771808e38323b4c04716f11d9e35488e885d311e41744763890e2182272c4d309c90ef6133890a80d301a41de475d8ff60a9c078475b815228d237fc08316c11bce0288905086e0d820b0c16100851b1e30986f30279144e289813c8cbb13a436340ff80861e8407f865c89cb1bbc27245158f5a0aac40244118292039a1a1c4110d1a097c37f42b78a2a04f2020c4bb157232442bb804100160d0a158c05705ee0ac402184bd00a508a632b8a66823b1a1c6d2811c80c312b4030411d823a010a079c22901e60ada3acc4030906134421741298252010a091c123008507be0f788848047008c58647579b42010a22ec50308ba20323a8c8ab051e20a226dc4db0085136626c80428a2306fc41143478ffe14441a3474d854e0aca288cbf1019e0aac48a81fc88171444205474989ba27821f6c51107d9023e048808f10091d0626383b4879b0cdc19e833f0799031e15a878903b2031a118c243195107ce11881f28e77093c18e47218c661fbc39047258d0e1c42391c829054e203a390c3e510f11c7e3fd8d8910ad1c562088bbe816302c402147118bea15aa2e6c2d30b991c3e1ab8c028e0f100423b8cf68d5f132473145a78482169a2c6c1950b19191e45f88208c3f2d1427184d3178e2d0c35e416d82da010a164c08101060b222fcc251064d173e116813704e907d60fa8730815b02b40214297852e010a2bbc5f31a9513f60238576827b13f409e88488ae30d2c0518531880a30fa068c2d701a2010a295c487004e331402244fd827a2044505882b01b6216203dcab31a8a37f403d44e189c2010a22cc051086e121c44a8d9c881f059407480e300422762129ccc504a5079622c81e487f3119404c8b7e878f0f84319439182061bba0b9c1730085052e0c5814a85bf0b544b8412786622d4409342af8dde208a152c2e31a0907ee0578bb280871f0c1e387bd008624543e641ed890a29a2083c56f0ada065c0c78cce82070f942368372806b09c416182c503d2041c08180550a56094c01a821a823710040f6404383f61ef402189350f31010e08d87c100860aa43e187ed0f7d00be128802e846f062c4f3423381161054144818b1ae908162db85b91ac6354a0fdc3c70f85075e27e86b882ff1a544d741358c7a1a5c440857082371f0c02186470f7e0a94064c7290125010e02187c2808b011402a407b826a0322032c2df0e7a0e4a021c0650f32010c15487be80870f1c3de826700f6010c51d87d28087046c3eb80430b5a25cc30c820519d501ee03d87c105e60f1c3de804317ce075c70d87d280f70f1c3de807b02361f5c02186870cca1e044998be70fa616b42aa8a5d0ada1abc35685f9067e103c2598649079a0abc30f86ce80f70f1c3de811b0fae17d42f687d304d614c2021c0430f3201961e385ce80871f6403d811b0fae0f1c3de80430fb201ec232811b0fae12ec1e387bd00ca17d449987c11cfa1f4c2d68d6480cb046c3eb87d900f60a2c067846509760f1c3de8251033e307c045845708321b543e783f90bc6) (ReplayFast.packedGroup 6 0x5660cf8c2a82a7215c126803f091e12943e0803f04da0932006c5ed1d1e16dc2388c93190217ac006834107520f8c0ac8153054618d2252c03f109a12ec238824d0b6e13dc18585ed0b6e2114032448f8f461464426826d0613067c478426d90ae153c2f687fb12c619ec2a0882d094a34e418484cf04da123a28cc85708ca12ec2db85ed09ee35943fd44f99ae61af436686be89e713e42b7406b84da133c04f84f300d61bd21d4ce8f0a7217ac1d48c92858f0b1c42641778cb210040bb44f98aa6155433b865e80d705a403542c38c4a1f5a11dc6eb04762034161449f8d7a35cc2ea849e87e316dc12643119ae60e9201fc03f0dd60c4407a437784a20b0a0d0c1a118610d4e06c87f8864709f43d0417b82f6120c5874311807e1f4c3758838861b0a9c13e881284771bac34c86e10ca208ea185c0911d250b0e0b98322854324cc3fc42298cee1a8431186de83371a6413484050cbd0596013848718da071208fc1650a560142035c30d06160152022c19f07bd00fe126819b04520a8401f892510ae17ec16e8705109a16dc2fd89e513fa062c0ca87ef0ff500fe022803f05860fbc41184df0f4619f4202875b06ed00fe15082290cf601140cd824d109a13e442b83ef007e0adc3ed86e1048201ac35d8949140501ae114824d03360114150884d09f2215c3d183ef007e0aac3fd87db012211ac25587790bba355c3ec403f849a066c02282290542213427c885707de1e8c048867b0cfa213c133830f007e1aec08f884706a61b8409e8311129201542e181b507e201ac2a6435384ce0c3c33d84fb0a32015401283f10a7a0d94494865f00fe02141a98e3a8a7b022405a899a823f099c08f8b3f036a388a01fc03f109d13e63d1858d0e121fea150c5d70452066c1508638887b2c9c3fd42a184da0c2434c898505410c3e33d8668858701143d1822903360aac3fd82670c721a6418484a509f20b0a114c0450f8d030e23585c70bf6308c64085eb0d5a0cfc0c7868b0d71011602284831ba619ec051840f009606c418782291006042470a8c4501d214f42a186e080e705b40a440458186121c0138dd3008a26ac3fd4045909a374c028845507f6030c126804510ae066c49283ef0cce01cc689871280e7014424384fb0a3210f405a81c500e60c3c0b247b383162662061c24d0336213442388971b79011642686670336093435587bf108e1ecc40a80f10cf6115431c826d1a720a8406180448f67211c2fd82a70ff61c9c382c4c90d11066e0cd87050f66067c6eb87c70fdf02a46d747b38ff62c9c3fd87050906258c33d80a3081e06c41878afc8cd306c43f9421793fe085a333c6670cd203c2384c5b70bda13242358d648e0b1c243fd884d0f66132412689350e0a1e8a384c84d0f660b6c422824d0f7e1c223d9c84d04a6067c052828884a71fec4b18b2702da1efc4238121090e009c1294763866e16ec6118bf5098a0022393c16d01560dd2389c67b027a1b843b1862506220152382c09108d63a4a30fc2d510590a0e14187b68ae719bc02a406580ca1ad20cdc857124a187a004c3370b7635542b9856d180a00242ac870507761c9c0cd44a58d32129237ac30d0616206c094406599261ab42f5833d0d161a34032467185e6148c0e387928caf1f2c17f867b162a1e4a08bc26d1a7206dc0b78116853f19ec136830905420a7c05a81a70ce108d633d86eb02e60bfc19289550a321b8437186570d4208d448544cf8612133a337c271061505262708483015a05222efc6e10646146428745d789ce24945e6424d849a214a247c5df121511be2eb85d510a9083e24786f4824b04043dd812505ee083c16043ed89a605e41f6424d8cde2094126846f101519be126871288df0aac06d87b2849b214c12688b908de08e4412893505521eca296c4e70d7d114634f866f13590c1e2288307107511be2378cfd183d11be429824d117214b448a889d08ca24d43d98155012211bc4e28a5f10ea229c154882501aa2c645d180f68a5b12f448a889c849b093449a87b284771a6437182c30dc208ec33b42c584d20c2a01bc4eb006e04a2126c8530552209413382c50fde245444e84c9049a17d4603883d05e6074445386810a5a34e43c947ef8552209467e8bb28b5f16c430c87ee849b214c12682c509e21baa17dc1c107790b16154882504ce214c17d82c505fe19ec50d42c5858a093217dc2a917662092162c6ab039d06de0db80f900a9093641982fb10a616bc12682f90fa620f412a8d0f02de0c9a126c853063e0c84126850f129e057c687883d04d21a6416245af85f6214c34382a9104a16bc41e829d05aa2a1214ec45102be05bc287829c906b05bc02a42fb90a620cc41d82fb08a220d217dc8530f260bec41a483b863e0c841268792907305ec6274833906620d615488249067214c2fa85af126620f2415c2570fa51b36366810a854319ec18482a08fe70c3c14f430d8d320c34415430b8d320c2c3f9482b81f20b1240dc03300a920463ae8b268fcf1a8437040dd81ba05a43f343df81560a22018c3df0061203628c89548feb157c33b88b50952188c350859d0fb60d823f8c80f0fe21c8a3f9c1e905851fc642b80db0fd70aac3db47e985521eda3eec2ab101d15f62be8d8c838f06c40e38d3882931f740a443a987520d023f0c6c50fc1)) (q (ReplayFast.packedGroup 6 0xcf445f880707f627140bf8157031e075a117c44f08da02843ff40af812a02bc407824d0bf601ac08886db022e0a82088c16b022108260af8834822309f43fc869905f21cec18e8257110902be035806d015d025604a824d032a044415587b70bf60b641f889ec82230254126819500d60fc42f889fd020e0b644f2410781b61c8a04ac1f9020e01ac1f786a5019e0b5c1f8824d032a019c33b803f0be2045415384a30312026404a8865084615bc34e85590dfa08bc0a88111059a0914104422f854608ba108c0db103d041e08381f98556069636986da820f01b403540c3998625542be408d8fa6057c04640a187de1a9433b802703fe1f4c16186e11b1a104402a4067849a08440618067007e09844a6800f8be216b43cb87b710d211c40aa810713320f94007818b031e00c44f38c750afe1a743178635044a251c420861503f206941e781370141098601f824d00d6019c06182110be216b415c82611c82062c18f82730512359c38b80b1022e20da18fc24d0b5a00fc18bc2a91ace24543d642b98be226640c58e070511087e18f821f064d08461f7806b01861a9401f82110431087e0b787d28433029460f40c380ce01ac01f824d0186344c407894d1c821fe436d811785f21a6433d811683db344c12640c380d6019c057c0f70db5019e12685ad015e07b4033803f0be2030c1f289990316297431a82430676069c52b83df129a228410c88aa818700fc12685f1015e07b40338879129a030c126421988f21082057c1ed00d61a941f786bd0bc600fc12680c309f226640578d6083db019c035803f049a07b42f88d130ffe203c239827d129a081e12187f902d606b20f6c24d0b5a019c035803f0d4a0fbc2f88d130a7e1ffc1f28999031618d412181cd03aa069c0108a570fa6081c40341ad85f20c72046c6a50641019e1b3824d0aaa01ac01f80db00ce17c42d5808d043206b4511818b129a228463f81ec835b19942d585f10aaa12f42328999129a063c0cb879710d220a461181ad067a014c37e874b059a1a0c1f1850106b20ae210cc06b007e1a941f78211922a13e2046c24d007e344c0358067011a39ac40742078cf201ac12685550dbe1b8430985210a8a25540d3833a811b01ac06d824d007e344c3fb85ab0be2019c01385550d4a0fbc148835304c60234402848504320d942b6833107020f74317861303fe1f4c1fb86df09d229ea0ffc175161d06a633c83ef0d4a095c4aa87d30705023668987fd0f0a19942d585f10aaa12f42328999031e065c6118495011a0cf469186b880cf05ac2f8806d010a019c061c7b307bd019e689880f00ce2012042c0ad0ed9019e68987fd0f0a17c425d8ce51332390466a868b0ff207fc17c831700ce0c72036c16b0d4a0c8441587c480d700fc126806b018601b44238211040e0fbc0d48b270ff61e8c693884d0be216ec04241a98cee0f942f885bb0c5e184c6de8195054e15bc40a80f10aa606d40d44211908e0f9412685f108da16ec3c585551a2626640c5818f0ada2974317884d0c2a08443d181550afe112a108c8f10ff501b6061806b007e093403682079cd6215a042c3c50f8d01b610f87a307de081c2e185b70be20aac3fd87c704ce02240da830f00da062c0428210843f081c33b85b70be2087c4268dbd0757121401385c30b6e17c40ca82d7054e06242b788150116154c0da876d1986167c3a981d2843f12f42328c23066222fc4278b1d1b79055e04584bd07c615bc0ab88d10a8d081e1b388450f16041c10387a2820f15542db85f108e205544cc818f0ada234c083808d16c5081e6898dbc82af053c0ab811101c2082410380b5043e10fa1c4c33106f90e0e29086e0855b0e243de8382852b26e40dc40c3852a1fec06187a300d6093415682a9102a0da63768bb2855b16dc2f885550ade062c4ad87c6852b2c9c061c9350cce0934061806b007e1fec0ca829509da02b43da884f08b60fc42f889630cf6344c211856f036a0cc42a98743086a10cc30984850e1e18bc1b48846852b093403587fb032a21341f885f1167e211c0138d130ade19dc2e18553054e20540da81d3055a167a061c295049a16dc01f806b0be2215c3d182770ff6030c05886390d3209a4143818b080a13ca061c8450f1609342db884d0976030a14ac06b049a215c6de82778b6e17c4301819513d9097e0d38294835310dc3a1415d84e21832004c465066e0ff461184b9001103ee0ae80fb024504d62468c3080d704d4035884d0f4606a412f8dcd102a19ec13b8a09108d09de40a824d0aaa37940d3886c84bf1e8c49a87fb0cee0a9c1d48814845f234c66741a98f46054e49a875c80d701ac09ac2ab0ff6181437b406b807e119412685b7108a1e2c0a987a30cce24d43fd82a7102a03c433d83fb163a040c423802707521554035882d04be05fc3248697013e09dc0f1822f026a06440d4899912ca09fc2f7841507c60eaa117c33f033225120f1c26f061d06a6116861b0352078c660822e87c7302428289c287570f3c39980570a7201540a78800826b0fec23285b70aaa097c324869702fe04d413d8de90d7109de1f7827904ee271453f899882d305a40ae8054875306d44364103996e026c0814341867a308a081c4650b6e0cdc45783fd0206064465d86f90df61c2c1d542a387ca31d4136c7810c5d) (ReplayFast.packedGroup 6 0x8c06887fb101e00c40c3802301a2203c3fd828b0db61e143fe803100d2201426f86ef001a05e424182910a961fe427d886280d31bbc1b3800d07e2198c12685f108d20cdc61184ab063612d42b6808b02e618f4094812300d2153427d81450da2255457340318ffa1e141b3800d07e2198c12685f108da0f94646869d044a18d431782430c26185c08d880502f61fdc06d81b50c561fb40bb87f916f606241d38031066a13b41b68135086e1c6a0c4cb49187a325c29b417b801a0a2c14788070db61e143fe811b100a10041b380e9814603a208dc00d07e20f9412685f10c5e185c2368d9f00c201ac0c781970d71034608d81d3054e046c1268195167e06ac06d811b054e09340ca8b3f03560844241817906ce0fc42f888290dde034426f855102f631e4605818883570d9c006824d10ae213440a80a301e2137c241840f086e294c622899303620d8431585a71215046e126800d0cc606541f885f108da0f944fe876f08462e0434e8225066a0a9c15583e509462d2463a8b95096e33441e740d5801a09341f885f10c3215544cc8631063e18ba011c11b0ff6203c06a8023030f08e43fb40238236203c06a828b00461b6a073c47b081222a2011c7fb0dde1ffc013848702f2039c011881c82370354153811b030e211c0ec8818830f061c0d581d981b6074e15582828357093442b884d09be120459380a3073e10d20c3c81506162ba208dc0d5054e0aac141811b0566211a08dc2ab0506046c0f680db164e170c0da840d001a198c0788487004e11544a081d306aa345c49b411b849a0fc42f8881510522ba4377819502f20a441ba84b1051903560ec824d0be2076c06a87ff10f220640ca899901b60a6a06ac1db03b200341f88663049a17c408d87850ffa203c3fb802b01b61fe43ce81fd0d262dec5c7869d03561cb40c3818f032e06bc2e580d5143e201c1eb866c830f003406d879d07e209342f889990ade170c06a862b0aa6190c22e880682ff00341268557030d046e00683f1049a17c40ca899903be07840bf811b05360354455429b8556018a08dc829103e046c410417f80a205fa0f0c24d0be200340ca899907e2198c281845b13fa23ac30e899d0ade1a74321843b08c2287a0bfc211032a266441480d1051a05fa0efc24d0be206544cc81df15d218ac155869a83bf09341f881950be20034232842306621dbc4cc80cf094601841df874b06b63564028864683b7076c15387fe83b70034147828b07e209342f8876f054e1e14403805b05761b6a0ecc7fb108e09342f881951332215c2e182a7102a18ac0da81d9109a2c9c24280a3075613b447d41d9801a0fc412685f113fa15bc2a9829b0de2213a077c1db03be0e2a076c4c707c20ed2063c69305a20ad40f081d90f1203b407783e90c6a091c3a080c6858b003417382c4863f15b40cb82470ebd0c2e0bc8164858b2d7400642bf90aa11bc378823f0c5102160b5808485330b7459d800c82e30b4413182e7053221cc2e88170811b071c104406b897217f41a0406787f639ba01fc39707a100de33c86a30a361b82006c06b00ce00dc046803f049a0afc48a870908e21e3c00642bf843200da035c08d007e0e042618067006e093403583f1058a067c66a82d5057d0b16261831f06160b1218fc5ed1acd0b161358a4b063e20dc1628d8c870300fc0468067006e09341f885ed1ace0c9e02287ad051302c460f4037811a00fc1938289006e033c0fe878500ce003412643538cf61a644c3808113d50c2e16a8cd4801b0554261876106160032193c06b00ce00dc69882a38cf60bfc291815f02de2c5402a4289855600da032c4730fa6281201bc08d007e093401b84c300ca335c3ce406580ce01ac126806506a60be4291866f1b1901960468d0f007d00de046806700d600fc1268065006e1e74128828907b61e82144c2f905120c7201bc2a307b605ac18f816b006d0c7e41b831785f2148a151c16b100a00de29180ad010a1f4c01b83f300661b92144c15f02de15ca032c24d011a019c01f84bb07e213dc2f687fd00c909563e98320811b095404642618c0a20a212ac067045f09ac2cd421f80b219442cd40a18b8613d2046c08d0142203c3f5806b011a028408341d78cee158c311859e82af0a9c41440a180ce01ac35283ef03ee197462b83a4811b01ac046880f020e1faa046c0a1011a043e0fc8804811b0234050803f1bb201ac1f786a5097a1b6c36984c109f6370a057c49b07d50286033806b0d4a17e42df81750fa50236046880f0fd601ac0468106812b09443e2408d80ce01ac352821f04aa023428740678142055c0358067012a00fc0578e6b021e1f3a074c4791a21030e01385c3018603a20bfc5c30eda3634127857c82af01ac0338095021e09340508273007e0fc42f880af0e2e0c5c3f4410f85fe0ef2057c9350129028604a80670cee01ac01f86a507de1afc1d7849f0dbe04f4181888f119d02560578095049a00fc0ab80af012a019c035803f049a0fc405086db05fe2242050c5f107de1a943c2867701b60a4411787f706a6098c050869d07ca0a8c317822502a2184c1a486df027a1ddc17184fb0c4214cc34a810f0f11055e4a6880e814308bc352829106a6036c38a87f70be21ffc0ab8805090a02820abc7ff004e0b4413187fd0f0a12f46118331067e)))) (q (q (q (ReplayFast.packedGroup 6 0x5e4068882881430944050407389922b943fd404f809e24d4006804f00962134331824d001e1fec4b1875d0132115465b8847004e047c08c818b133e20b405f892280a30034607824c809f10f400786050f8d013673d879c80970034126804b0902013402880730bda03bc027800f02b21fea077c02715be01444b1407380a21b2442b405182f2028c1ba404f9392187c3ef8bf90ff1012e026848300e610843fd824d0096003434386ab090609cc4238d8100a2028c529840f0c56279469c8bb6809736f44b1800d10ae137c24180ef1b76211c12680510146294c207842f165e18ac0da804b009e042441186d902ed03be0078b4308060682039c04d049a01cc241842101de17b40bc800f001a272416d82d50a461fe417b80a313e503be007817901cf041c068c6ef0bf1029637784df1bdd013605280d101ce01343fd40e7814a2c9c068c00f03a6245406840d58af2166a068c80f0dde137c62b8bc10d85029648a80a4809b01343e340a5849a17b400786db014a2c9c15586710a821e82052c24d001a17b4343800f0ff619c427889e50ff212ac05240ab849a003433185b70bda1a1c00785550c3234142e78b82814b1e7400782d5055205cc3fb852310ba34ac3dc406b82da1cc2026c00f033e1fba024cacd0892110a018c72f10f9008e02a81e90581005e0068693001e09340f38de91442066435c400f806224540188023002e00340078687049a17c4026827d09e2279425582dd040a05cc41b80a5010900c600b8023001a003c343824d009209f44f2803105b20b743fc87ed0db6005c1b38023001e1aac006824d0be205ac0a481cf08e6090c59c4049802e0034007868707e209342f884f113ca0b643c287fd100a16e45f483370966063c0cb8c050d71005e0558915015601ac011801710de1eb402482fb0f51021607e81228093005c006824d0be2003c02680d4802f003412685f1001e013434380170f4e1c144f2817305a6034441887ed0552206200bc273001e021416e817301a20bec38b82a9049a003c006866307e2021416e82d302e6034407385f109e208cc02486870efe1e8413480170f5e03bc18e825712aa093c07c81b705821a9c105828081df0b8c17b82030da2015c18c4017846e005a073c5c302e6113c2358b2d0f4218dc1af826901ce0c740b382f681cf095c4aa824f0a2e30a40db40d1801a003c065c6870e6a0b8c18e82430b5d02de06687fe815700340078687049a2794007806b00460b6416987f9016e1fb436d406b926a01aa044c0ab183d0216126800d19b2003a026c6870d5615ac0e7804c80d7008c044808500d502263a687fe810b00340078687049a3a0c042406b804601a4011824d0be20034331800f0d0e01ac0bc808913ca0b643ff80b7090e009c0e285c3057602d44a08ab5100d022601180db001a003c1a3824d0be21a1c035817908aa071404485c3004e113c4a082bb1c520a9c4104089801a003c343824d125a201c06283a1116101ae2b58069900a0a9c1084023801a003c34383f1049a17c4011806904fa13c44f2882d09560b6416e87fb016209a4723814b050d01a600787bf1099008e011800d001e1a1c12685f100d201ac044884709e2279424084ab05ba02c447d4089801a008c00786870d5609342f8884d0e0a13c44f284ab0c8202dc3e380890c5634e40b080790102048a05bc00d001e1a1c12689e5040216ba035c069004600340078687049a211c741872680d3003c006824d125a1fea011c00d001e1a1c35583f1049a17c42b582770ff621340118473053213c44f280b10956391c198819c8047003c12686ab04ee1fec2f8800d0d0e15ac4268299108e02c427884ab14ea2ecc427828f1029003e0118915049a17c40078023040a00c446282a906d20162024c00d07e2046c1264031801a0fc412685f10795003e0188049001e008c034887910520bec06a824d0aaa003430c83f10be226640c785cb0ada18c43178c63035e0cf4123874e80d3008c0248031001e0fc4006824d0be21bbc49a823901ea0a0c3c3881719f60164171845108d6024440982d102fe077424c831b067e2202024c00f0046211c018881504ce01a414182c70046099c006866308d601241de80890b8606d4315814700d6213c5b3813f1ade1684120831280d7170c37885a50ac609043144049804609342f88bb9133100c6007806905520a0a00bc00d07e2198c12685f10ade27f42a980e6801f008c1268031002e215c43c882905f6036c00782b8802f00c40118049049a17c400b805912b62ecc0c589990dd9016648a881e802f00341268059002e1e1c3c68a5105f5016612685f107e224d403580590f3e04ec32782bc80d701ac67d80a5176501ae23283f1049a17c400686630ede018434e806b16c6024425e863f0c860c6c4c0856f067e323c0c786b901de174a024c0310046205413389350f460b1c12685f107e2003433184710d3a1e2c422806100d601244278503016e28fa024c02304ce00344228663049a10dc340841d05c6080c0e4874706b229440658088806300c406888790fd2008c006828f1156073c15d8049058a210208dc61d18c50346034800d051e046c06882a90f5d046e154877e81a309342f883f1001a1dbc0348031051e008c02d863705520162034c935004500c614587c30047) (ReplayFast.packedGroup 6 0x1442b868700120a2c0258045164e341c0784045801218ac1d48005164e00560048001000a213400787fb033e02c46d7401389da1b145a24009800a00243d18963000a003c02287fa80131bdc002c001000a217c1978329065a00341268663001213b41f8856d0bc636ec6c7882f0eae39bc3fe4009800a21a4002800f0002217c00487570ffa00541a1882e801300343438005102e0034331800110be0cbc196800f0c92363c12e87fd002e0602002c009001a0014025800f0025005e0588d2a802b0bcc0468522801300540048716802b0aac00240098552001600780010096003400a800500121aac00b87ad00ea04ec27686810cba1b043d784a70ca603fc1d240178516000403482108013003c0048005802a003c000800d000a1aac00b87ad02761e7c276865d0d82129c1d2832701fe27743ce4017802a093400285ad00960034007800102d601a43c7881f002e0a3c40285cb0a46277402d81a7106e0d9c17b853f006601bc3724005802a00143bf80ab0f6d005600a862b009e036c03a404f802a003c0044015801e012c006824d002a1aac02784ed00d204ec3cf865d0d820a3c25387af074a18dc0c180fe80d313b40b580ad025201a47098e7680d302b4276848511f5013e000881f043a005e00088c4802b003c00083270db60016025800f001a073c04a4001809600340078001000a004e302801c8013012c00681cf053900160008009000a0aa43c340098002033c006866300961194206800f1b1e284c2b487fc800b00040068663009611940078005001212f40aa809100a6297c4698981002608bc3fb401380960034331824d08ca16dc0308c8f0d9e003c5c682ed08c62df2004c00500020aa438b40058556000600780170002383c00b8dbd01b6000600b804f001e00043db87a3043e1e72000c017001a003c0008013002a128c3c28ce1033e1102000c00d0cc6093402584650b6e001425e805317c6003c0308001171e2dec23182cd16fa0f4c2f783968003005c006804b08ca001425e8be30b520a3c0008935017d00060258465001a093400284bd17c6018400b800f07ca28940048dc1012e155430c80010a89005e0068663049a012c23285b7000a12f40298be307f2026458e8de90832297c3218981002e0a2c2518c8f0a5e1b3c5c7822d01b21fb407887a2802f09342db8005009600343318465097a026452f8981083e0cc420c86431bd22c7451383f900a62f8c0688c8f0a5e1b3c11682ed0f3e191c40c4005800a005c0344005800a0a2c006824d0096013c2518017108a1e8c42b80f1020628fc42380b5004e027441686531011027634f8305013e05a40704017800a012c027800d002e1edc031807500561a0404dc7a100ef194c3d7401781b6001600b800500d336f43d14005801a012c00b8717051e01a4331824d000a1a4c5c78b7b176a21cc43182e70e6a185c27f80770136060a03bc00d00960a3c00780450f0a02fc3998009849a012c23285b7001e0cdc00481c306d9001600b800511ba1e72002c01701121e140078017011209440b587f90a460bdc010803300ee0f740068663049a012c23285b705c6080c1588717013a2e846f48b7f072e1c3405f833706e62884002801e817f0034025828f049a16dc02d80a1900e0aec3ff409d802e05ac006800f00d2198c04580a1017e048c25584ef09b60e9404e818b07be05743fc409d849a012c23285b708260dac04e40bf81fa021c2cd87f8813b0034126804b08ca16dc5c08061013a099438e833d076d02863fe8d6f1b1d026e31b87ae802f258c0068663049a012c23285b701a2003c05f8693171e2dec5da80610136062c0c882a70f3e05ac29182e316ba080c36880a11b0a005a04dc00d0cc6093402584650b6e034405f8693176a026c00782a714421e7c198833702d6148c3a682e316ba2d7c323409b8096119412685b7001a01843498663013609ec5c08413079a099205fc0d1001e01a405f80d503160a9c40982510c12083c5b284db02021e7c0b585230f760bda06ac24d009611942db8b7f1bd22e84027800f170228840e48393067e298c39e82e104fd02fe05f8ae881a30a9c25140bf82d6022c00782a70a46204c17b80331a9202040214069809e1edc41482a70109014635f84db0621013e025800d0d0e3394126404b80960144426804f001e02fc3d6832700d102fe0258051009e0aac10c8804810b24d44074051809e003c02880bf04a6014400680bf0ff6013c331824d001e215c2738b2712c620440b68085086e0fec41686931cde154c2aa81b50c56027c3a181290c2600cc367826f05c6200a042c09f010902fe028804f02e602fc06a800d0d0e003c06d8523072a0b8c3fe87850e6a03440e080b681ab02fc0278173001e014436d83950ffa1e1406881650ffd034612685ed001e11a43b140bf809e05cc0078051017e036c18382830dde1f7205fc0d10e45014610c804f80a2013c02580bf100a0aac15382110f5902fe0068051009602fc4508687001e09344f282d50ad220da05fc04f00960144377823912ba056a028c051009e003c07780bf05060aa407a86ef09ca035418381f709c62d9207ac00f04c1035637780d481df014402780bf05060aac6988239101d02fe49a8051009e003c077800f009e036c15380be81df05e4068880e817f)) (q (ReplayFast.packedGroup 6 0xdc364804a806f00dc00680470d8a315c35e80bb008303045a04037801a012c0a386a5006e120c0bc81fb008100de0a38037001a1a9433b8059008e012c0b481d902f601b41b081610b4600f42ce83f3047e1b9431187d300aa0e9428f86e0806f051c025800d0d4a016402381d902f601b40b083f3007a1b943e9803704520e920a3c00d008e10e40a38663001a016402580cf03b206cc0dd85e302b60a9c3c388171042045440988190a061a4c1f285bd11d62d7c30e82eb0a6e1a7438184b6837706cc02581d90cc607dc0ad82a70f0e205c4108115103216f438141b3809624d40ad859882ef135c1ae415b8c6e012c23c80a315c60de43c84147801a051c05d80c1074a179402c414782d205ec023804b0d82027426b8427023607fc13881ee80b306dc006c1df00b2258c00640b1836605da02cc1e700b2012c041c1790dd620e412a40598106079c02c8857001a02c42fa820081631a6433b8169080a09c432f4059828e020c02c830d0019016604181e70cee0be4735817b009607640b4816b00b20c741b0815b0b3a06ec0584157817a030c5e840838106051e0ab800c810700340f38083028e05a40bd80010403150441641478cee05a40bd81c10ece051a0fdc51309a2152a0f5c6eb0d320be42ef40838cee012c0b4817b038209440a381d5039a100c35180210366197c3e980551b1a021c041851f0299077e0ef804a83cf012c0f381df83be076e0ec804b83d6076c02541f7808e13b436041db808e076a025c1eb03ee012c3d141f7855600320f6c6a5036901360bd8169009903ae075811a83d7245436d41e989da06720f3c00d03ce258a093c84707ca16f409341e7801a09cc0f38722816305ec0b4801b017e175405884a883cf079c0068169054e05ec0ec8001103207a4665800a83d3073c23984f10486130c3e24147817e051c08d41e795d20032026c01b024e02fa006c00d00de0132000c585000107863a48000808314440004005800a01020efc6f30001049e093800083bb39f400041db899a00020ecc5710001075e21680008393116400041c58e0e00020e1c611000107062948000837f1094000402f805e00020dec38f000106de3058000836b0dec00041af800a15220d5c5870001068e316800083430014106419f8af600020cec4fd0001066e2ad800083331ba40004197837e00020cac1eb000106462938000831f15d40004189800a0d120c3c7c90001011e023800083070dbc00041818aca00020bfc645000105f645280008127024c000417b8b8200020bbc8e30001006e00d800082d3157c0004167904e00020b0c9390001056e446800082b319fc000414b8e0200020a4c64b0001051e3078000828b31bc000413f8ee2000209dcd9d000104d61c2800082532cd4000411b94d60002086c769000104261ec80008207275c00040ff9a82000207ec8ed000103d64b3800081df32cc00040eb96ee0002074cb6d0001038e3ca800081bf1dd400040d994e6000206aca3b0001032650c80008187128400040c18c02000205fc589000102f624e80008177181c00040b1869a0002055c581000102762c18000812f162c000408d8ac20002042c34b000101de2e2800080df256c034c1a3000101363fd800d00970324000400d8096003404287b6801b003402588cb001a012c03489e3000219dc2af804d0bea24cc0cd87a080d30034025804d126a1e7c03487e50d0e02c42708173024603ac07e87190f4101a600082891cfa130c60a87a0809b17fc000400d80961e743fd800d00d201bc00086eb090617042b8804d014610143d886b70e922dac0de81d680df39ac0884069801a1fdc03487e5001501a66d98001051e201c23c84010c6e02b43da879b095613ac5b58c150ff209c470f400b880a002a02cc479015a05ac06080e2801b016400681790dd6018e00085c10a5209440ea87d50649003633b8001005e1ffc236800c80b31fdc00085c10a5218b412886e90e0207540d980211b1a015405180bd01c61d6423c80ba809b00042af804c809f09f4416404d8b120d343fa404b922a34c2009c7f9001f0be411d400d80021ffc31686750b7a0f9409340058ace00060028845001a000406d87a480030014000885f122a0aac3fe400d800a205c00687a5126a0a9c3fe400d800a0aa440b40058002004c002884d0422001400982a7000205f2002c01300960034026828b009e07ec3fd8059000a003c416865301e1016600988090099001600680051946012a027c04d01b6004a026c04d009e258a007c04b001e1f84006404f809a004c025800d049a003c08a82a704a20164006866300960fc43c38005009e20643818821080203a202cc5cb14a2069c1aa833b031625140518405066230fc1748dd4809f121405180c2809b004c00783090fee013402c804e80b711e40864059801a004c025828f100e11e42008785049a016c1b380a31a21013e007801306120034025828f100e100415d80e8809b09342dd85ad0096003406f80a0802b0aac3d64013802a004c593824d000a012c00682ab009a1edc015806300ea03643408076809b012c0068da50009011657786c0802b00040078013002a181440240158026012c006804d122a0072009c0010db6016448a87d080131ea43d6400580020014426804b001e00340098015001a) (ReplayFast.packedGroup 6 0xbc01b828b042202140568530806f05ac2fa806703b203bc01b407f83b2361a033c00d0b6217d40ec8077004e01fc42f878f0372090c4aa812b00cd029e03b83868027035400980938fba1eda009c0130142024c25d80a705b20aac4b887a0814f004c25d80a101261fe4365897081431b6c04ec07704a207040e6872f03622174104852281271b6c043c2f3022e071c10481cf0f95020612181ac80270354009406787660032009c5150512004a02cc08d0749004e00686db0cca004c02c879710d2029c0e2802311560e6420285c90206176413785e30b62036433d858f0a0618644e8822d169a165409984ae80b300f402c82d90556029c0118c830d0e1a3408b87a080b31e7400b802309d613645b581030bb2101400e826f0cf6036201ec07704a207040e680f50e5e06c4326894a8047021473b4013919a029c0e2400d801a01bc00688090025006e2fa829c8027004c049800c80270034394843c801b03546c0801b0026008c006402d808e02ec09c400d80c607b44928047001a05a40bd805902c21e4c01683030fa6255401e814501820e9426986be807b00f4012877a805b249433b80470dc208a428983a48047360400d801300c61bbc0db800d0e2a011c0b4817b02c21b6c0bc829102ca05140608023103e1fdc086881916ca204c04c846907da05fc03388208047178c031800d054e20143fe87850ffe1fe42de826305ce00b40118339018d019637789ad1bde134c07440638dde011c296404b8dde06d2011c2e702e200b419985f701d9004e06a804b0046004c391800d00361b6c4b182a702f21bac40f86af00c5012e39180230026255c006895c8047004c00d880f00461fec3758677001a20142648c070ff21a6417c8e6305861e4c0f540238026203c0068805099236c400687fb100a132401184f10bc6012a011c7f7005e0aa43ce40139b02006c01186eb001e1b6c04a8013061a1c8a01bc8d9106d004e407827d0025008e6c080650036008c36d80370e4602cc0bd800d02d207040944037901e1fe413e817301d609440e085230332052c11e831509aa027c07d40238036019401186db006e02cc391407f85ea1cea01bc02302e6203c2fa84f10956027c09180f9010225546a4838c804705cc0068251009602f40618023033200dc0ab407d8dd609441bb877d0fa501966c0801b0db601360b98164806f04845e5402389aa008a00dc01b0f86360400dc0d5003600dc03286a50fee043408a800d103e19dc03e88190b7a0f94026807f031612f404c8cf5083101f603e81f880cb0a9c032407f8d4a0146023818700a1019600d80370d4a011c006867702d220142328061097a1b6c0bd816100ca01f602c8d8d0cee05a4013808701c201f403f818e810f011c37f4061808e35cc03040658ffe05142de83e50bc609b42994061808e061c35f84db16d500de006801b00b200dc40f88290fee12ec36d8d8d15620e5201bc0370036016436d8d8d054e1c8c0bd800d010e17d403084890ffe07fc032406182f601646c6800d100a11940b48027010e17d440384bb0daa0df435a856b01160cc4077868501c20be4164831d00c2027201bc2a70db6006c15d800d100a01646c6817b006e021e12881c10a461f540ea40618bb607ca02cc6770c4a02c201bc4650cee203c3ff84bb0b9a1fe434c82f90bea16f41f2862f0d8e14ca00dc03700b20034426846502d205ec034801b017e2054147884f0c6e021c09340599b0200de06a8037008e003469886db036e028440f8787102e1fdc071882100b21d346cd84ab095a12f436085e30201016601b800d0db6028440f8787102e1fdc08a80e3104201841b385030cc635645d4805881c7045440b8787001a207c0bd81b70cc618dc15d874d0b7a0f94030804d01c6062c12182470812063c12d82710962204c13f869316f602640b58b8501e502860bd81b70cc6003414782a7100e028440287fd0f0a18dc23685bd07ca01840718245048e10240c782710ff20b9c5bd8c891955034e20f80d30721035613580d48203119433185031ab228fc5d480590b7a0f9463a869d044a04b425b405986a20d6c30b83fe806f00dc3e38815051e054a01bc037126a006c2f1800d00122ff43e7401b80d2006a01bc723006e003402c82a705b2046a02cc723006e1a1c0068711100900de01b800d00b2068a075c00d02f6070412881ab01d60734715839d042d01662f180bd0186055c27884bb1795012e00681c104a2012c0d5403787360e8c01b84a9006e178c006805907922ff43a84037801a040401b859907921d4416c8c24806f0e8c01b839b001a05a40bd8144818b1aa42038b4b02c6031428e81050299040600681010b320f243a88c25059e04743f140eb805e03aa080c6db0736040208dcc25103d03ae00680ea8203003415d80eb869e06aa011c101024a05bc0af82f70045021e0b485c3057d0166006816902f6070415f8128809738ac10d403782d2170c42a8159047e05a42e1862910a900360ef8037001a076c02583610cee05a40bd859d0c46016408d816701760e9202cc0370cee00340b4817b0096076c1b08405031e167402384d7010e1d5436b86be8097012c0068169006e19dc0bb8479008e265402c827101d613a41d280c10c4617840b4817b03e103ae0758c6880ab13b43da4037801a))) (q (q (ReplayFast.packedGroup 6 0xf44144035801a19ac30c85b1002e37440e7801b007200d404a4039801a19ac30c85950b621194000880f0ffe1a1c5f4877309160f941cb863313121ce4111805f0491006e00b86db039e006c01c8eab0fd500e600b86db039e006c01a829c8037119400d402b87ce035a00bc017051600ac10885150057005c06d80390056005a01dc0750d021eba015c00d008e00ac01d8071191a178c0fb86550d0201d40aa80448077000405b402b801a00ac00087f90d2632fc45882e3097d00e60068001002e036c55d866b0c3216c40e78dd10b2a006c01a829d016e1c841f28c8d048a091c00885f50bee17a45a487650c75006e0068001101e1ffc3ce83e5191a096400d4017802e1b6c01d895d001a19ac00086190b6200e401f82a71032045440b878707ca1654021403f801a000402a82a71ba900e60068047037a07a432e82510382064410a80390c4e065201dc001100a1fdc3ff8599007e00ea021cc8d0c6605042fb85e9048e2d241e7815118e900fe00685b50f0a1ff401ec00d0cd618642ca83e5191a18cc0a085f70bd2091c01f842880770034200847900aa011c0008363037a067432e8251038201240c880df007210ac4f940179b0e005c01a86db039e02540b580ad0f8a0c844aa82570286048c02184eb007500de1ab81ae806b36943f8402f81661faa00bc00d00021fdc3ff85b50c320f9400b81cf0c661fe41218b390db5002600685b10d2618645c184fb030a04c2000c0010616002200ec0650fee005c3fc4001801224d400480db00120074000802f00da1a9403b8291006a01fc04c82a71026267c58e818b104206a427a4035801a000401786a50522009c03b806d0b6207b43328047100a1fdc3fc8465097a125401e80350d76013401b810b12f60ee4156404d8c9a19e407f8389100d00f6131812b05ca302412f80a6806f00341d180ae806b00343c287fd0bc603a4248891f0486091414a873315320c92017c00d006a00bc30c85b10cca01dc03f8465006e0a9c16b8b1d01321984495817f08fe0cc42c88355006100de006802700ee18642d885990fee11fc43987f9006e245c2f2810a806f0034000802700ee011c09f86c114fa03144da895507ba13d405582ac806b00340b58001005e18642d88665008e0d9c03b8027137606e4121807f08ca37442ca86310c66178c2f485f707ba1b041cb82ad09561d2c198837d082e0d6462e401d83b20026000804700121bbc27281970d79003e5d78592801303540008009034a00740008009001e1a9402381550db6130427d8dd90a6a12f4087401d80020024352819a801f1a940fc80608013003401a800f001219ac6ec86db0516007428185b10ca62e0c31e868f0d222d346d38b4f13a204cc116850b0e66372a01ac00f00121b6c006828b0cd6376430c85b1169e165404e801d0a06194c4778aed13a2309c5a6822b02660bc434784af0f061cfa00ec655100d003e36d80010d02007403a4009801a000400486db0056007404d4009837e2b4c08440018012003c01b80010f6e01dc034826b0e5e0aa4414867b061e252a007c00d00021edc01a88a108d6003c048803700ee01a40ee826b10820a1430c86930e6a0b8c173882901fa15140d3807911b500d601a8037812600060048000806301dc532400980120c2a000c0d50001009600684c90d0e1cd45c184f1026e179c2f9809108d607441ea400180120004009c6eb0cae1b6a000c0130d0e0004007802500260004004800f086e00343438d0509e2179c2f98b83155204dc16d879d03fa201404783d4804b1ac416d879d100e074440240138002003c2648514800300d4006801306ca002400080310012137437584810306021403b813506fe009429d87d30dc60e942ea8102800300240c1800f0d0e00c425584dd15ca0002018c405033d004e00484810306003c20081c503c2004c054810909562bfc0004013890210040f081830dd60adc33c84cb074a1f4c3f3400196d60234081807700021a2406140098012004c49a81068027002400784c31cc600ba004c00f00121edc00988ab006201a41358285006a022c45084bd08ad0026018803503ba003c00487ad180e1e82004c00f006a01a40ee895b001100d603480350cb627d2018c093001e004c0188515007a00dc3ce403d89860aac0478457100d00c600784c30db6398c01e401380261edc04980310f99004e009804d0063099c03b806900610136026801303ba003c261800905be1e82004c0090552024440982d5044d013600980a9038900d603481808027004c36d800f0a2a00d401bc2db1802089a01ac79d012200d416e8226806b01dc0e0872f0ce5004e36d8477010a12fc22382fd05fe249c292400f80260134007402381960032007c0d5001d005e679800c801f024c009800f0db6028416c8d090469003e00680130ffa1e1401a8017100a003c14582350d0e17d42d78b830e6a13c41238245026e142c25984c5092a0f3a007c00d0026005c40280350f0a0d9c3fb85b10bea0a8400786871a0a18642d78be90c5e0bb4177824700b9005e2708017004500d6006878502e6027403e81c10fee341430c85b105c60bb417382ef0ff209d42f180c90069004e00980890026036c009803700ce1c8c25d85f50d6a13c416c811080cf00bc0094037801a00dc0be88a0806f) (ReplayFast.packedGroup 6 0x442b80110002003400487fb09761194536882d108a16c44088d81138a0a7c13c80048023001c004800d0026000442b84650cca122c25d871f0ff61e2c4228d030c3210c4554868701e21dcc398898105da053c748400b8002004c5ee806a8013001c000884c800f24540048013000e1b22004c01301460004009800709061fec0fa8857002e21140058d81081e00240f1400b8026002c003c013126a004c00680010b62199400d840d108a1fec00b885708da0f940238015002220446c08357190a0794051867b153a387419880070312277c1d3840504de016432f401580260034000817d06c6006c42b8047002e0f94236819d078212ac4c186c50a66070c27d8331084e00543cc401b922a006c05180128037006c23680168037004c00685b1003a006c16c8e6b155632442bb8c9d09561ed4000840d108a005c42783bb0e8a00341f28036803b0004009800d0d561e2c3fd801702fa00cc000800d002e0f940e087fb108a16c4355840d003a32442bb8c9d077620443a28036803b00340008bb7003a213c0f283311cee13ac26c81491682023404b401d8026000423c8e950f3613ac0ae8b40803700043fd40178002004c006817d108d005633c88fe802700043d18b270dee01bc3fd400f924a075a001c00d07461eaa000c0d50006000404180030002004a004c00d0762005a000c0030012003c00a800101b6006c00e845f08aa21e400f80a510dd007600680db0b6218640bc86650002374400e86ef0522007c1ab8509162616cc5478e1d0b2e1574171829307860c943958243078e0e5a00fc00d10322774418401d801a186443c882906ae2c4c54782930b2d006e006880f0fee019467987f8802b000c007801b02f2008a007c009001e1b6c0068001086e240435980cc801f003430c8001086e24043ff879d162602e41d887f68013000c007801500120a9c33040098036003423e80b302f2036c39182a70dde0a4440986930012281c39a4017801a1a1c30c86650ee62e0c64d8c910dce005a00dc17901ce05e400682a50a4500560078655001e000c00a801b0fca074a00dc063005d005600d80030096003c00e87eb0d0e0b6c35884c90029007600d80030096003c3f5800d000600041b182db001a1a1c23a861911d61ac427d84ab088a01e4226401b8006003c025801b0fd609440b981210029006e23a84e1052d005e09b8496801f000c00d8017001e036c00e801e801f003430c80010ffe16d440387fd000607f43ce801f00ca1fe43498021100a023c39a88eb026e12545d28b99001e1daa010c04708ea137c1578401085e102c074401f8f0a007c4074017801a000c00d88070096203c343802102f2005c4584021801a000c025880f0d0e00041b1879d1706009427d880508ea365c36d401b8f0a018c407801b003f00342fa86870b5e1cd45c184f1048a091c09b84930692143200dc063101e1a1c0b9800d0e6a005e17185228007000c00b80f70006005c06d801b003e1fc41a98d0f0225007e00d800301b6005c04382a305560c8c3db401b8002000c06d8abb002e0bfc40787ff0f3a0f9412c80870ff209f40e08251063a05bc10480290231000e0068017003607b435285b1004200ec067806d052200e423683e501a205041538813092a00ac3e98057000612f404c853902a2106a001c00d0072204c0018665092a16c41f28141019e0344236800106c6084401a882106ae079400f8c84806b19e423c8e6c8007000c0c9899e8057003423680010cca0cac352802b10422c741ab803d006a2a7439b403d801a0f9423686a50b6200ac4108357006a06ba01dc01703f2006a010c00d002e006c35280010ffe018436d82910ff2033c1f2846d0fee1e140f685b10cca12540a0803b0fa60c0402b802102ea00f44038b0f091207946428357081a001c00fca9d003e062438588d302a20b2a01ec00d0d4a0184023867900b6201425e853309f604f41f58949073a0e8c36e403b801a00043ff83e508da1a9403087850cca00ac40381e5190a0d5c0038a9d006a06340c44035801a0f9423685b1075a234c118863480571a94023867903521b8419284fb1319006e00b802b0db6033c000803901a200cc0b5801b0e460a9c2fa827d102602042394033801a11b4332832b07ca16c43f882db098615dc6488c9d150a014c29c863d02a20f3c6608c868057005c40786db00021ffc1f2846d005617d413e8e6b040e11ca015c01b09860b7c29c87f9029e0c5a00dc00d04a207040b585230fa6008401981cb0c4e084a00bc00d0036005c33584650c3216c46e8802b006a00ec01c8011801a19ac30c859507ca32340088633028217dc2f4824708520f3c5a4812f18e900ee0ce84ab0072003423285b10c320f9431d80110c6614e4283805f08c60034110822307e900e6000874c806b005c00d802b000200d436d402b801a19ac30c84650b2a16c46e880010f0a1ffc1f28c8d0c6600ac3ce8039007a036c3fb4039801a18642d880010ffe0f94319819d095618ec29c8507029e017c00687850a46118c171822107e900ae00685e300021ffc1f287850b62119402386ab08ce018436084ab09de136c31d853900562dac28380d30b920ccc1e78245034100d600680b7055601c401d401b801a005c3358001003618642d88dd1006a1c943cb887901b6)) (q (ReplayFast.packedGroup 3 0x422a804709ce002c42386b3124a19ec01686bb00060102005c01302da027c1ba4007800e00340048013000200143fd85b10cca11944088d81086e2c741b2800b0cf60044423848906ae0f945598371016a006404f80e48023004c013813b0026027c13780dd15b5002e00086c500a100160048013000200343fd85b110ae0014301800b016620446c084550cf60724423829f009d002e7548008800b001c0098001001a002442b871f0ff621143328005001600444088d8108aa19ec0e4884706ae114c648807a8023003400080130012001442b87fb0cca1a1c4088d8100e61154359816d108e0484125811e800b) (ReplayFast.packedGroup 1 0xd5001200043fd8005000e20446c080030132003c00680010026002421b836508aa1acc42384871b8a00c2001c009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482749 : (runProg 6 (evenMask 217) (s2482749,get4 s2482749 0) p2482749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  intro h28 h32 h56 h58 h60 h64 h73 h84 h94 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482749 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4023,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1091,(R u121 Z2093 121),Z2784⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4116,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2260,(R u121 Z3041 121)⟩,⟨Z635,Z1588,Z2386,Z3322⟩,⟨(R u1 Z814 1),Z1866,Z2586,Z3897⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4042,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1135 7),Z2144,Z2832⟩,⟨⟨(R u73 Z469 73),Z4138,(R u73 Z469 73),(R u73 Z469 73)⟩,(R Z1390 u92 92),(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨Z700,(R (R Z1655 u92 92) u94 94),Z2427,Z3445⟩,⟨(R u84 Z903 84),(R u101 Z1896 101),Z2643,Z3944⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4063,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R Z2195 u171 171),(R u57 Z2925 57)⟩,⟨⟨(R u73 Z523 73),Z4167,(R u73 Z523 73),(R u73 Z523 73)⟩,(R Z1494 u94 94),Z2344,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z742 71),Z1734,Z2475,Z3610⟩,⟨(R u84 Z1002 84),(R u101 Z1937 101),(R u84 Z2677 84),Z3964⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4087,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),(R u60 Z2233 60),Z2999⟩,⟨(R Z593 u92 92),(R Z1524 u32 32),Z2368,Z3260⟩,⟨Z788,(R (R Z1813 u67 67) u97 97),(R u121 Z2519 121),Z3694⟩,⟨Z1032,(R u56 Z2023 56),Z2748,(R Z4002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1102 u150 150),(R u121 (R u73 Z2106 73) 121),Z2797⟩,⟨⟨(R u73 Z436 73),Z4120,(R u73 Z436 73),(R u73 Z436 73)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨(R Z649 u69 69),Z1592,Z2394,Z3328⟩,⟨(R u1 Z830 1),Z1870,(R Z2591 u122 122),Z3907⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4048,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u7 Z1145 7),Z2156,(R Z2856 u120 120)⟩,⟨⟨(R u73 Z476 73),Z4142,(R u73 Z476 73),(R u73 Z476 73)⟩,(R u60 (R u28 Z1404 28) 60),Z2325,(R u121 Z3150 121)⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1666 1) 37),Z2435,Z3495⟩,⟨Z930,(R u37 Z1906 37),Z2647,Z3949⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4068 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1203 u20 20) u32 32),Z2220,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u73 Z531 73),(R Z1498 u94 94),Z2348,Z3226⟩,⟨(R u71 Z749 71),Z1750,Z2483,Z3635⟩,⟨(R u84 Z1009 84),(R u101 Z1941 101),Z2700,Z3969⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4099,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1268 121),(R u60 Z2237 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z598 u92 92),Z1568,Z2372,Z3293⟩,⟨Z795,Z1819,Z2551,Z3752⟩,⟨Z1051,(R u56 Z2030 56),(R u56 Z2757 56),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4033,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1115,Z2124,(R Z2803 u120 120)⟩,⟨⟨Z453,Z4128,Z453,Z453⟩,Z1353,Z2276,(R u57 Z3117 57)⟩,⟨Z663,Z1598,Z2409,Z3382⟩,⟨Z873,(R u37 Z1879 37),(R Z2615 u179 179),Z3923⟩⟩,⟨⟨⟨Z267,Z4053,Z267,Z267⟩,(R u71 Z1158 71),(R Z2167 u122 122),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z485,Z4148,Z485,Z485⟩,Z1449,Z2333,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),Z1712,Z2450,Z3519⟩,⟨(R u84 Z948 84),(R u37 Z1911 37),(R u60 (R u56 Z2652 56) 60),Z3953⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4072 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1219 84),Z2224,(R u121 Z2938 121)⟩,⟨(R u28 Z552 28),Z1508,Z2356,(R (R Z3234 u64 64) u191 191)⟩,⟨Z762,(R (R Z1761 u66 66) u97 97),Z2487,Z3651⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R u37 Z2716 37),Z3973⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4106,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u73 Z1280 73) 121),(R u60 Z2242 60),(R u57 Z3013 57)⟩,⟨(R (R Z620 u5 5) u9 9),(R Z1574 u32 32),Z2376,(R (R Z3311 u120 120) u124 124)⟩,⟨Z799,(R Z1843 u164 164),(R (R Z2565 u58 58) u178 178),Z3810⟩,⟨(R (R Z1070 u69 69) u81 81),Z2055,(R u56 Z2766 56),Z4012⟩⟩⟩,⟨⟨⟨⟨Z141,Z4038,Z141,Z141⟩,(R Z1126 u94 94),(R (R Z2140 u58 58) u170 170),(R u56 Z2811 56)⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,Z1384,(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨(R Z678 u142 142),Z1642,Z2418,Z3388⟩,⟨Z884,(R u101 Z1889 101),Z2621,Z3939⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4057,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1169 71),Z2188,(R u57 Z2921 57)⟩,⟨⟨Z503,Z4156,Z503,Z503⟩,(R Z1471 u157 157),Z2340,Z3187⟩,⟨(R u71 Z733 71),Z1727,(R (R Z2461 u64 64) u176 176),Z3546⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1933 101),(R u56 Z2659 56),Z3959⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4078 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1232 u120 120),Z2228,(R u121 Z2942 121)⟩,⟨Z576,Z1518,Z2362,Z3246⟩,⟨Z776,Z1787,(R u57 Z2497 57),Z3666⟩,⟨Z1025,(R u101 (R u71 Z1999 71) 101),(R u101 Z2734 101),Z3979⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4112,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u28 Z1300 28),Z2253,(R u121 Z3037 121)⟩,⟨Z628,Z1583,Z2381,Z3317⟩,⟨Z803,Z1852,Z2573,Z3854⟩,⟨Z1077,Z2064,Z2770,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1093,(R u121 Z2096 121),Z2786⟩,⟨⟨(R u73 (R u65 Z427 65) 73),Z4117,(R u73 (R u65 Z427 65) 73),(R u73 (R u65 Z427 65) 73)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2262,(R Z3050 u124 124)⟩,⟨(R u73 Z637 73),Z1589,Z2388,Z3324⟩,⟨(R u1 Z817 1),Z1867,(R Z2588 u122 122),Z3901⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R u7 Z1137 7),Z2148,Z2843⟩,⟨⟨(R u73 Z470 73),Z4139,(R u73 Z470 73),(R u73 Z470 73)⟩,(R Z1391 u92 92),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨(R Z701 u94 94),(R Z1656 u94 94),Z2430,Z3469⟩,⟨(R u84 Z905 84),(R u101 Z1901 101),Z2644,(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4064,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,Z2217,(R u57 Z2926 57)⟩,⟨Z525,(R Z1495 u94 94),Z2345,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z745 71),Z1735,Z2477,Z3613⟩,⟨(R u84 Z1003 84),(R u101 Z1938 101),(R u84 Z2683 84),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4089,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1248 57),Z2234,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z595 u92 92),Z1553,Z2369,Z3261⟩,⟨Z790,(R (R Z1814 u67 67) u97 97),(R u121 Z2525 121),Z3696⟩,⟨Z1034,(R u56 Z2025 56),Z2753,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1103,(R u121 (R u73 Z2109 73) 121),Z2798⟩,⟨⟨Z440,Z4121,Z440,Z440⟩,Z1341,(R Z2273 u124 124),(R u57 Z3111 57)⟩,⟨Z652,Z1594,Z2401,Z3351⟩,⟨Z864,(R u37 Z1873 37),(R Z2592 u122 122),(R Z3909 u32 32)⟩⟩,⟨⟨⟨Z247,Z4049,Z247,Z247⟩,(R u7 Z1146 7),Z2161,(R Z2857 u120 120)⟩,⟨⟨Z478,Z4145,Z478,Z478⟩,(R u60 (R u28 Z1410 28) 60),Z2329,Z3158⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),Z2437,Z3500⟩,⟨Z932,(R u37 Z1907 37),(R u56 Z2648 56),Z3950⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4069 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1209 84),Z2221,(R u121 Z2935 121)⟩,⟨(R u73 Z535 73),Z1505,Z2349,Z3231⟩,⟨(R u71 Z751 71),Z1752,Z2484,Z3644⟩,⟨(R (R u84 Z1017 84) u92 92),Z1958,(R u37 Z2706 37),Z3970⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4103,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u73 Z1271 73) 121),(R u60 Z2239 60),(R u57 Z3010 57)⟩,⟨Z599,Z1569,Z2373,Z3294⟩,⟨Z796,Z1822,Z2560,Z3754⟩,⟨Z1053,(R u56 Z2031 56),Z2758,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1123 u94 94),Z2126,Z2806⟩,⟨⟨Z456,Z4129,Z456,Z456⟩,Z1358,(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨Z668,Z1603,Z2411,Z3384⟩,⟨Z881,(R u37 Z1880 37),(R Z2616 u179 179),Z3927⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u71 Z1163 71),(R Z2168 u122 122),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R Z492 u66 66),Z4151,(R Z492 u66 66),(R Z492 u66 66)⟩,(R Z1468 u157 157),Z2335,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u7 Z722 7),Z1723,(R (R Z2456 u64 64) u176 176),Z3524⟩,⟨(R u84 Z950 84),(R u37 Z1913 37),(R u56 Z2653 56),Z3954⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4073 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1220 84),Z2225,(R u121 Z2939 121)⟩,⟨Z557,Z1509,Z2358,(R (R Z3235 u64 64) u191 191)⟩,⟨Z765,(R (R Z1763 u66 66) u97 97),Z2488,Z3661⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R Z2722 u181 181),Z3974⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4107,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1288,(R u60 Z2243 60),(R u57 Z3014 57)⟩,⟨(R (R Z621 u5 5) u9 9),Z1580,Z2377,(R (R Z3312 u120 120) u124 124)⟩,⟨Z800,(R Z1844 u164 164),(R (R Z2567 u58 58) u178 178),Z3820⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2058 u120 120),(R u56 Z2767 56),Z4015⟩⟩⟩,⟨⟨⟨⟨Z156,Z4039,Z156,Z156⟩,(R Z1128 u94 94),(R (R Z2141 u58 58) u170 170),(R u56 Z2813 56)⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,Z1385,(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨Z679,Z1652,Z2420,Z3390⟩,⟨(R Z885 u20 20),(R u101 Z1891 101),Z2632,Z3941⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4058,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1171 71),(R Z2191 u171 171),(R u57 Z2922 57)⟩,⟨⟨Z512,Z4157,Z512,Z512⟩,(R Z1472 u157 157),Z2341,(R Z3205 u122 122)⟩,⟨(R u71 Z736 71),Z1728,Z2463,Z3551⟩,⟨(R u84 Z997 84),(R u101 Z1934 101),(R u60 Z2661 60),Z3961⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,(R u60 Z2229 60),(R u121 Z2943 121)⟩,⟨Z577,Z1519,Z2365,Z3253⟩,⟨(R Z779 u32 32),Z1788,(R u57 Z2499 57),Z3668⟩,⟨Z1027,(R u101 (R u71 Z2000 71) 101),(R u101 Z2736 101),Z3999⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4113,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u28 Z1302 28),Z2254,(R u121 Z3038 121)⟩,⟨Z629,Z1584,Z2382,Z3318⟩,⟨Z804,Z1854,Z2577,Z3866⟩,⟨Z1078,(R u57 Z2067 57),Z2771,(R Z4019 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1094,(R u121 (R u73 Z2100 73) 121),Z2788⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4118,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R (R Z1338 u92 92) u122 122),Z2264,Z3105⟩,⟨Z641,Z1590,Z2389,Z3325⟩,⟨(R u1 Z821 1),Z1868,(R Z2589 u122 122),Z3903⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4044,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1139 7),Z2150,Z2850⟩,⟨⟨(R u73 Z472 73),Z4140,(R u73 Z472 73),(R u73 Z472 73)⟩,(R Z1392 u92 92),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨(R Z702 u94 94),(R Z1657 u92 92),Z2432,Z3472⟩,⟨Z908,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2645,Z3946⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4065 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u56 Z1186 56),Z2218,(R u57 Z2927 57)⟩,⟨Z526,(R Z1496 u94 94),Z2346,Z3211⟩,⟨(R u71 Z746 71),Z1737,Z2480,Z3632⟩,⟨(R u84 Z1006 84),(R u101 Z1939 101),(R u84 Z2689 84),Z3966⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1253 57),(R u60 Z2235 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z596 u92 92),Z1565,Z2370,Z3262⟩,⟨Z791,(R (R Z1817 u67 67) u97 97),(R (R Z2537 u81 81) u97 97),Z3742⟩,⟨(R Z1044 u5 5),(R u56 Z2028 56),(R u56 Z2754 56),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,Z2117,Z2799⟩,⟨⟨Z451,Z4122,Z451,Z451⟩,(R u28 Z1342 28),(R Z2274 u124 124),(R u57 Z3112 57)⟩,⟨Z653,Z1595,Z2404,Z3352⟩,⟨Z869,(R u37 Z1875 37),Z2594,Z3915⟩⟩,⟨⟨⟨Z261,(R Z4050 u32 32),Z261,Z261⟩,(R u7 Z1149 7),(R Z2164 u122 122),(R u56 Z2862 56)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,Z1447,Z2330,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),Z2439,Z3501⟩,⟨Z935,(R u37 Z1908 37),(R u60 Z2649 60),Z3951⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4070 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1210,Z2222,(R u121 Z2936 121)⟩,⟨Z538,Z1506,Z2353,(R (R Z3232 u64 64) u191 191)⟩,⟨Z754,Z1755,Z2485,Z3645⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R u37 Z2710 37),Z3971⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1274 121),(R u60 Z2240 60),(R u57 Z3011 57)⟩,⟨Z602,Z1571,Z2374,Z3300⟩,⟨Z797,(R Z1839 u164 164),(R (R Z2562 u58 58) u178 178),Z3756⟩,⟨Z1058,Z2033,(R u56 Z2764 56),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4035 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1124 u94 94),Z2135,(R u56 Z2807 56)⟩,⟨⟨Z457,Z4130,Z457,Z457⟩,(R Z1367 u155 155),(R u37 Z2285 37),(R u57 Z3123 57)⟩,⟨(R Z675 u142 142),Z1605,Z2414,Z3385⟩,⟨Z882,(R u37 Z1885 37),(R Z2618 u179 179),Z3929⟩⟩,⟨⟨⟨Z289,Z4055,Z289,Z289⟩,(R u71 Z1165 71),(R Z2169 u122 122),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,(R Z1469 u157 157),Z2336,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),Z1724,(R (R Z2458 u64 64) u176 176),Z3525⟩,⟨(R u84 Z952 84),(R Z1931 u166 166),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4074 u32 32),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1222,(R u60 Z2226 60),(R u121 Z2940 121)⟩,⟨(R u28 Z563 28),Z1510,Z2359,(R (R Z3236 u64 64) u191 191)⟩,⟨Z771,Z1765,(R u57 Z2490 57),Z3663⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u101 Z2729 101),Z3975⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4108,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1296,Z2250,(R u57 Z3015 57)⟩,⟨(R (R Z625 u5 5) u9 9),Z1581,Z2378,(R (R Z3315 u120 120) u124 124)⟩,⟨Z801,Z1846,Z2568,Z3823⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2060 u120 120),(R u56 Z2768 56),Z4016⟩⟩⟩,⟨⟨⟨⟨Z159,Z4040,Z159,Z159⟩,Z1129,(R (R Z2142 u58 58) u170 170),(R u56 Z2815 56)⟩,⟨⟨(R Z461 u9 9),Z4134,(R Z461 u9 9),(R Z461 u9 9)⟩,(R Z1388 u92 92),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨Z680,(R (R Z1653 u92 92) u94 94),Z2421,Z3417⟩,⟨(R Z887 u20 20),(R u101 Z1892 101),Z2641,Z3942⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4059,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1172 71),(R Z2193 u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u73 Z520 73),Z4160,(R u73 Z520 73),(R u73 Z520 73)⟩,(R Z1473 u157 157),Z2342,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z739 71),Z1729,Z2465,Z3604⟩,⟨(R u84 Z999 84),(R u101 Z1935 101),(R u60 (R u56 Z2664 56) 60),Z3962⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4082,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1239 57),Z2230,(R u121 Z2944 121)⟩,⟨Z579,Z1520,Z2366,Z3258⟩,⟨Z785,Z1791,(R u57 Z2503 57),Z3670⟩,⟨Z1028,Z2011,(R u101 Z2738 101),Z4000⟩⟩,⟨⟨⟨(R u73 (R u65 Z421 65) 73),Z4114,(R u73 (R u65 Z421 65) 73),(R u73 (R u65 Z421 65) 73)⟩,Z1305,Z2256,(R u121 Z3039 121)⟩,⟨(R u73 Z631 73),Z1585,Z2383,Z3319⟩,⟨Z806,Z1864,Z2579,Z3868⟩,⟨Z1082,(R u57 Z2070 57),Z2772,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1101 u150 150),(R u121 Z2102 121),Z2796⟩,⟨⟨(R u73 (R u65 Z430 65) 73),Z4119,(R u73 (R u65 Z430 65) 73),(R u73 (R u65 Z430 65) 73)⟩,(R (R Z1339 u94 94) u122 122),Z2267,(R u57 Z3106 57)⟩,⟨(R u73 Z644 73),Z1591,Z2392,Z3327⟩,⟨(R u1 Z823 1),Z1869,Z2590,Z3905⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4045,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1143 7),Z2154,(R Z2855 u120 120)⟩,⟨⟨(R u73 Z473 73),Z4141,(R u73 Z473 73),(R u73 Z473 73)⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨(R Z703 u94 94),(R (R Z1658 u92 92) u94 94),Z2433,Z3488⟩,⟨Z917,Z1905,Z2646,Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4067 u32 32),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1198 56),Z2219,(R u57 Z2928 57)⟩,⟨Z529,(R Z1497 u94 94),Z2347,Z3225⟩,⟨(R u71 Z748 71),Z1749,Z2482,Z3633⟩,⟨(R u84 Z1008 84),(R u101 Z1940 101),(R (R Z2694 u120 120) u124 124),Z3968⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4093,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1265 121),Z2236,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z597 u92 92),Z1566,Z2371,Z3263⟩,⟨Z794,Z1818,Z2541,Z3746⟩,⟨(R Z1046 u5 5),Z2029,(R u56 Z2755 56),Z4007⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4032,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1112,Z2122,(R Z2802 u120 120)⟩,⟨⟨Z452,Z4123,Z452,Z452⟩,(R u28 Z1347 28),(R Z2275 u124 124),(R u57 Z3116 57)⟩,⟨Z656,Z1597,Z2406,Z3353⟩,⟨Z871,(R u37 Z1876 37),Z2606,Z3921⟩⟩,⟨⟨⟨Z264,Z4051,Z264,Z264⟩,(R Z1151 u151 151),(R Z2166 u122 122),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z482,Z4147,Z482,Z482⟩,Z1448,Z2332,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z2444,Z3505⟩,⟨(R Z938 u20 20),(R u37 Z1910 37),Z2650,Z3952⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4071 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1213 84),Z2223,(R u121 Z2937 121)⟩,⟨Z546,Z1507,Z2354,(R (R Z3233 u64 64) u191 191)⟩,⟨Z758,(R (R Z1760 u66 66) u97 97),Z2486,Z3649⟩,⟨(R u84 Z1019 84),(R u37 (R u7 Z1971 7) 37),(R u37 Z2712 37),Z3972⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4105,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u73 Z1277 73) 121),Z2241,(R u57 Z3012 57)⟩,⟨Z609,Z1572,Z2375,Z3306⟩,⟨Z798,(R Z1842 u164 164),(R (R Z2563 u58 58) u178 178),Z3757⟩,⟨Z1064,Z2048,(R u56 Z2765 56),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R (R Z2138 u58 58) u170 170),(R u56 Z2808 56)⟩,⟨⟨Z458,Z4131,Z458,Z458⟩,Z1381,(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨(R Z677 u142 142),Z1641,Z2415,Z3386⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R Z2619 u179 179),Z3935⟩⟩,⟨⟨⟨Z293,Z4056,Z293,Z293⟩,(R u71 Z1167 71),Z2170,(R u57 Z2919 57)⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,(R Z1470 u157 157),Z2339,Z3186⟩,⟨(R u7 Z725 7),Z1726,(R (R Z2460 u64 64) u176 176),Z3545⟩,⟨Z961,(R u101 Z1932 101),(R u60 (R u56 Z2658 56) 60),Z3958⟩⟩,⟨⟨⟨Z334,(R Z4077 u32 32),Z334,Z334⟩,(R u84 Z1225 84),Z2227,(R u121 Z2941 121)⟩,⟨(R Z568 u140 140),Z1517,Z2361,Z3245⟩,⟨Z773,Z1773,(R u57 Z2493 57),Z3665⟩,⟨Z1023,(R u101 (R u71 Z1997 71) 101),(R u101 Z2732 101),Z3978⟩⟩,⟨⟨⟨Z386,Z4109,Z386,Z386⟩,(R u28 Z1299 28),Z2251,(R u121 Z3036 121)⟩,⟨(R u73 Z626 73),Z1582,Z2380,(R (R Z3316 u120 120) u124 124)⟩,⟨Z802,Z1849,Z2570,Z3825⟩,⟨Z1076,(R Z2061 u120 120),(R u56 Z2769 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4041,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1132 7),(R (R Z2143 u58 58) u170 170),Z2817⟩,⟨⟨(R u73 Z467 73),Z4135,(R u73 Z467 73),(R u73 Z467 73)⟩,(R Z1389 u92 92),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨(R Z699 u94 94),(R (R Z1654 u92 92) u94 94),Z2424,Z3443⟩,⟨(R u84 Z901 84),(R u101 Z1895 101),Z2642,Z3943⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4060,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),(R Z2194 u171 171),(R u57 Z2924 57)⟩,⟨⟨(R u73 Z522 73),Z4161,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1493,Z2343,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z740 71),Z1732,Z2473,Z3608⟩,⟨(R u84 Z1000 84),(R u101 Z1936 101),Z2676,Z3963⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1242 57),(R u60 Z2231 60),(R (R u121 Z2945 121) u122 122)⟩,⟨Z590,(R Z1521 u32 32),Z2367,Z3259⟩,⟨Z787,Z1799,(R u121 Z2516 121),Z3691⟩,⟨Z1030,Z2022,(R u101 Z2742 101),Z4001⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4115,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R (R Z1313 u58 58) u154 154),Z2258,(R u121 Z3040 121)⟩,⟨(R u73 Z632 73),Z1586,Z2385,Z3321⟩,⟨Z808,Z1865,Z2580,Z3895⟩,⟨Z1087,(R u57 Z2076 57),Z2778,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482749 ok2482749)
