import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13893058618) (lf 155653) (lf 155653)) (lf 7449468967) (lf 8120967241) (lf 8255299679)) (node (node (lf 1187857) (lf 136354743648356) (lf 1187857) (lf 1187857)) (lf 136901614297241) (lf 141302345490641) (lf 3408193)) (node (lf 1286173) (lf 125908377247941) (lf 7047028777) (lf 3449251)) (node (lf 125905424130211) (lf 1827023) (lf 811091) (lf 136349643374616))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 401449) (lf 14698569883) (lf 3326211)) (node (lf 10403111059) (lf 1024059) (lf 15369789603) (lf 3260747)) (node (lf 6375596055) (lf 114912455614661) (lf 7315742763) (lf 3506559)) (node (lf 30239724216359) (lf 6107603027) (lf 991351) (lf 136349911810076))) (node (node (node (lf 22541666164741) (lf 136352864600136) (lf 22541666164741) (lf 22541666164741)) (lf 12282388643) (lf 139103322218709) (lf 3277079)) (node (lf 118207768879251) (lf 4228309039) (lf 1044961022799544484) (lf 3244383)) (node (lf 2214830097) (lf 1679555) (lf 68726792429613) (lf 13422878792)) (node (lf 10920940892388331929636) (lf 14765695172) (lf 2039929) (lf 138549740404776))) (node (node (node (lf 918820095555379332) (lf 117661971955796) (lf 918820095555379332) (lf 918820095555379332)) (lf 105015777091751) (lf 6376087639) (lf 3522857)) (node (lf 828750302635278472) (lf 1614019) (lf 57731273498697) (lf 3309933)) (node (lf 2617548835) (lf 14027432133) (lf 7449960551) (lf 16912539772)) (node (lf 129205167022243) (lf 6510272597) (lf 16980599019) (lf 12214362166)))) (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 12819226795) (lf 12691900407449786056728) (lf 1720442135247568958)) (node (node (lf 5435957257) (lf 138555109113976) (lf 5435957257) (lf 5435957257)) (lf 136901614182553) (lf 1153045214564942032) (lf 3522881)) (node (lf 85837127537679366701088780) (lf 8412634141899923931268) (lf 128108608659625) (lf 3219847)) (node (lf 95119098552453) (lf 6510223437) (lf 2056439) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 97318457376912) (lf 51133398294557) (lf 3547567)) (node (lf 46731190509587) (lf 1423205655862673436) (lf 8634112179769926238370) (lf 3244369)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 15906726115) (lf 10469212167)) (node (lf 56628540203047) (lf 14295916691) (lf 974951) (lf 102265856147496))) (node (node (node (lf 110510650499205) (lf 14362001487) (lf 110510650499205) (lf 110510650499205)) (lf 12416606373) (lf 139103322218653) (lf 3391773)) (node (lf 100615985488019) (lf 860289795624386718) (lf 108203214782563847118798886) (lf 3440993)) (node (lf 6509830169) (lf 1925327) (lf 139104127639725) (lf 14228185172)) (node (lf 128105521225897) (lf 6376054807) (lf 141303956185273) (lf 13087637548))) (node (node (node (lf 647215) (lf 136353669906516) (lf 647215) (lf 647215)) (lf 105015642742935) (lf 123710025195735) (lf 3408183)) (node (lf 101165808427144) (lf 1613893) (lf 7047274537) (lf 3441009)) (node (lf 15235063971) (lf 15906480325) (lf 7449976881) (lf 100065759117336)) (node (lf 7315234853) (lf 6510272585) (lf 16846119099) (lf 13893025846)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 6376087579) (lf 17249042656)) (node (lf 10805715085) (lf 105015911211163) (lf 1153045214564843680) (lf 3227973)) (node (lf 990879889489084556) (lf 98530627489893313900199942) (lf 136904835899593) (lf 3441021)) (node (lf 125905424130181) (lf 6510223377) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 319495) (lf 16913031292) (lf 319495) (lf 319495)) (lf 3691405331) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 30238247673875) (lf 4228309039) (lf 59930162274341) (lf 3473749)) (node (lf 12819095703) (lf 647245) (lf 9224444023324234498218) (lf 11543085063)) (node (lf 127005338443943) (lf 8043744303020015894674) (lf 7986667575) (lf 11274936360))) (node (node (node (lf 6198790635083801870468) (lf 15301640271) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1458340) (lf 139103053652125) (lf 3211559)) (node (lf 7895918115861830975622) (lf 105015575691422) (lf 9076870068535266394278) (lf 3391845)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 139104127393965) (lf 15033491552)) (node (lf 10994520702001000833058) (lf 118211661586583) (lf 136905708339384) (lf 116559775957036))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 9076626847213796245654) (lf 1843297) (lf 3359035)) (node (lf 102815008792731) (lf 55531042021381) (lf 8121032805) (lf 3359091)) (node (lf 1351717) (lf 15906480269) (lf 1657385142991847472) (lf 109961363914776)) (node (lf 130304007577765) (lf 5839069209) (lf 141304224768237) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 3288703017) (lf 16846135515) (lf 3227907)) (node (lf 11879587985) (lf 1126004372998013082) (lf 7181475939) (lf 3227975)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 1117020816129425576) (lf 3383707)) (node (lf 15369281669) (lf 941365585509941392) (lf 1859763) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (lf 1532083) (lf 139103053766869) (lf 3457297)) (node (lf 47832447049751) (lf 34638576148511) (lf 13134568226422339960868) (lf 3227993)) (node (lf 2214846493) (lf 745539) (lf 7315693645) (lf 12482723847)) (node (lf 6715398561535624495238) (lf 120960574963908) (lf 16577781975) (lf 123156577386536))) (node (node (node (lf 95118293082253) (lf 16643981391) (lf 95118293082253) (lf 95118293082253)) (lf 11437512784544503578662) (lf 1826911) (lf 3375401)) (node (lf 2214797321) (lf 1597507) (lf 9076870067985174806694) (lf 3424615)) (node (lf 123705863905425) (lf 7315529805) (lf 1957999) (lf 15436144742)) (node (lf 102815948431523) (lf 1108007568553951382) (lf 8389615675) (lf 126455380754476))) (node (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 12416639129) (lf 6510223393) (lf 3277117)) (node (lf 102815008776339) (lf 112713432342661) (lf 66527500738601) (lf 3252619)) (node (lf 55528088969221) (lf 778319) (lf 974899) (lf 117657945423896)) (node (lf 1062946280693907596) (lf 6510256153) (lf 140754468946156) (lf 12482797626))))) (node (node (node (node (node (lf 286739) (lf 116560715481146) (lf 286739) (lf 286739)) (lf 11879702699) (lf 6510157849) (lf 1720442135784570974)) (node (node (lf 1140957193) (lf 138553766936676) (lf 1140957193) (lf 1140957193)) (lf 12416524441) (lf 141302345490593) (lf 3440961)) (node (lf 2214830107) (lf 117111747289221) (lf 66527500509225) (lf 3473785)) (node (lf 11611185315) (lf 1958095) (lf 811059) (lf 138548666662936))) (node (node (node (lf 11074084997) (lf 15301640259) (lf 11074084997) (lf 11074084997)) (lf 3288670225) (lf 9224371956933029675162) (lf 3350935)) (node (lf 14161240211) (lf 368669) (lf 15772475619) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 128106595147973) (lf 7449960491) (lf 3539327)) (node (lf 56628003282983) (lf 5704933395) (lf 8121147495) (lf 138548935098396))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 12282388627) (lf 123709890928797) (lf 3326231)) (node (lf 100615985504407) (lf 4228309023) (lf 1062975421309026468) (lf 3277151)) (node (lf 6509830173) (lf 1794253) (lf 110016824868412175078228012) (lf 1695751)) (node (lf 10920940892388331929608) (lf 1761367) (lf 206716307161192) (lf 100067101294636))) (node (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015777091735) (lf 6376087583) (lf 3195179)) (node (lf 87971199107208) (lf 1630403) (lf 57731273498665) (lf 3285391)) (node (lf 2885984291) (lf 14832771277) (lf 7449927727) (lf 85772107743256)) (node (lf 1053937981860438178) (lf 5839167561) (lf 16980599003) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 1794139) (lf 1720439936224313406)) (node (lf 5436088337) (lf 1116994424628641944) (lf 1013431976714698912) (lf 3547567)) (node (lf 121506572230797) (lf 8412670172895966150788) (lf 136904835915977) (lf 3375485)) (node (lf 125905692598437) (lf 5436448785) (lf 2023651) (lf 102265050841116))) (node (node (node (lf 13221798021) (lf 16643981379) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 68725987057749) (lf 3227913)) (node (lf 46730922074117) (lf 1564735) (lf 1876069) (lf 3342673)) (node (lf 10671579287) (lf 1044945627757707400) (lf 15906726059) (lf 10470088732)) (node (lf 88859811084653856798556166) (lf 14698602707) (lf 974935) (lf 11274838056))) (node (node (node (lf 92919001325701) (lf 14362992726) (lf 92919001325701) (lf 92919001325701)) (lf 12349489316) (lf 139103053717709) (lf 3359007)) (node (lf 118209782145171) (lf 105015844192430) (lf 108203214755541699262988326) (lf 3490145)) (node (lf 6509830161) (lf 1794243) (lf 139104127590605) (lf 14362001415)) (node (lf 8560118005452542083208) (lf 52232641470487) (lf 140754200477928) (lf 109962706092076))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7010591510958326464662) (lf 123710025162911) (lf 3424567)) (node (lf 1269787) (lf 55530505183301) (lf 66527500755017) (lf 3457393)) (node (lf 11476983971) (lf 13758931085) (lf 1657385143260479568) (lf 102264782405656)) (node (lf 95119232770189) (lf 8120967255) (lf 2072701) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 1695811) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 104576584825608357357961242) (lf 17249009888)) (node (lf 14026940557) (lf 855786745484361882) (lf 1153045214430625952) (lf 3293509)) (node (lf 120956816408716) (lf 127008023060679) (lf 136904835899561) (lf 3473789)) (node (lf 11611185285) (lf 101553310987325458780586000) (lf 2056403) (lf 10469629980))) (node (node (node (lf 581639) (lf 13422420040) (lf 581639) (lf 581639)) (lf 3959840803) (lf 123709890978005) (lf 3260687)) (node (lf 30238650343447) (lf 516151) (lf 13134568226422340206660) (lf 3359063)) (node (lf 14966579351) (lf 745549) (lf 1941613) (lf 11543830572)) (node (lf 127005875314855) (lf 1744981) (lf 16712130791) (lf 13892911144))) (node (node (node (lf 1155085) (lf 15302516836) (lf 1155085) (lf 1155085)) (lf 1507492) (lf 9298167940976811344076) (lf 3227943)) (node (lf 1253401) (lf 516145) (lf 8781695141208057757862) (lf 3424613)) (node (lf 88521223381137) (lf 1679437) (lf 1135037413930598604) (lf 15301640199)) (node (lf 10994736874783114616866) (lf 122609976533143) (lf 140754200363192) (lf 117659287601196))) (node (node (node (lf 1695889) (lf 136353804124246) (lf 1695889) (lf 1695889)) (lf 9076653869361651826838) (lf 6510338129) (lf 3391803)) (node (lf 102814874558611) (lf 97926090784102505085681668) (lf 7047258185) (lf 3391859)) (node (lf 55528088969251) (lf 1695823) (lf 1657384043480219696) (lf 10201194520)) (node (lf 130303739076749) (lf 8120885273) (lf 141304224768221) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703017) (lf 14832853147) (lf 3252619)) (node (lf 14027202705) (lf 1126002723126591642) (lf 6778806307) (lf 3342663)) (node (lf 6375612447) (lf 1646665) (lf 1049465172316979368) (lf 3408255)) (node (lf 8412490009117514285188) (lf 1008921229322190992) (lf 1728691) (lf 123155772080156))) (node (node (node (lf 1630343) (lf 123158724870216) (lf 1630343) (lf 1630343)) (lf 1466531) (lf 121510733455517) (lf 3490065)) (node (lf 84023517438318590189256710) (lf 4228341815) (lf 130307497435301) (lf 3490139)) (node (lf 2214846489) (lf 876635) (lf 7315693613) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 14765695186) (lf 16577781943) (lf 125355600674856))) (node (node (node (lf 95118293049477) (lf 16644694136) (lf 95118293049477) (lf 95118293049477)) (lf 11437512784544503578646) (lf 6510338139) (lf 3408169)) (node (lf 10330320810210796666888) (lf 565315) (lf 1908841) (lf 3457383)) (node (lf 725166411895472272) (lf 6241755205) (lf 909419) (lf 16643981319)) (node (lf 129205167038635) (lf 1108003719927611542) (lf 1007723) (lf 136350985551916))) (node (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (lf 16711622839) (lf 12986944728738600452128) (lf 3326269)) (node (lf 120409073868947) (lf 125908377215173) (lf 57731139051561) (lf 3375481)) (node (lf 55528357404677) (lf 909391) (lf 1007715) (lf 123155503644696)) (node (lf 1062944631225090188) (lf 8120868937) (lf 140754468946140) (lf 13087752250))))) (node (node (node (node (node (lf 548883) (lf 117660227125306) (lf 548883) (lf 548883)) (lf 12819243183) (lf 8120967193) (lf 1720442135784570942)) (node (node (lf 2214731785) (lf 136354877866086) (lf 2214731785) (lf 2214731785)) (lf 16711622825) (lf 141302345474209) (lf 3473729)) (node (lf 2214830101) (lf 125908377182341) (lf 136904835916005) (lf 3539321)) (node (lf 15369281699) (lf 1712209) (lf 679987) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 15302418532) (lf 13221568645) (lf 13221568645)) (lf 401425) (lf 1810525) (lf 3449251)) (node (lf 945853788618670227) (lf 1024045) (lf 15504007331) (lf 3178833)) (node (lf 10805829787) (lf 1044949476249747652) (lf 109412288176133265261609002) (lf 10200743943)) (node (lf 56628540153895) (lf 14430150867) (lf 8121147479) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 14227767375) (lf 40134926082057) (lf 40134926082057)) (lf 12550824099) (lf 139103322218701) (lf 3522841)) (node (lf 118208171548823) (lf 105015911309487) (lf 1892455) (lf 3318163)) (node (lf 2214797329) (lf 1925325) (lf 139104127639781) (lf 1695879)) (node (lf 10920940892388331913224) (lf 6376054867) (lf 141303956300009) (lf 102266124582956))) (node (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 135802505339063) (lf 6376054815) (lf 3309867)) (node (lf 101165808427158) (lf 1728707) (lf 8121032807) (lf 3375473)) (node (lf 11208532131) (lf 15906513101) (lf 131407411994799) (lf 92369177608216)) (node (lf 1053944579064422562) (lf 8120885333) (lf 16980598971) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 136351925076026) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 6376104027) (lf 141304224751841)) (node (lf 82209907429036952849055752) (lf 1531963) (lf 1153045214564941984) (lf 3178821)) (node (lf 87971467575436) (lf 1630279) (lf 136904835915945) (lf 3391869)) (node (lf 11342749829) (lf 6510223433) (lf 2023635) (lf 10469531676))) (node (node (node (lf 73735) (lf 16644595832) (lf 73735) (lf 73735)) (lf 3959873587) (lf 68725718556749) (lf 3162383)) (node (lf 46731190509573) (lf 4228341815) (lf 59930162520133) (lf 3391829)) (node (lf 12819095707) (lf 1044949476249747592) (lf 16040943787) (lf 11274616839)) (node (lf 88859811120685952352403462) (lf 14430134419) (lf 974903) (lf 13087604776))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 1507506) (lf 121510330736797) (lf 3178785)) (node (lf 118209782210711) (lf 105015844192414) (lf 128108608413863) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 1925315) (lf 139104127590573) (lf 14362402902)) (node (lf 8560118009301034107016) (lf 52232641372183) (lf 1153058410315186360) (lf 11543371820))) (node (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (lf 9076653869361651925158) (lf 1008928926708908190) (lf 3473719)) (node (lf 10404368998033204142098) (lf 55531042054213) (lf 66527500754985) (lf 3482023)) (node (lf 15235113123) (lf 15906611405) (lf 1657385143260479536) (lf 10201096216)) (node (lf 130303739125925) (lf 6510272537) (lf 8389501021) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 14967087323) (lf 3162371)) (node (lf 10805715081) (lf 1126004372998078634) (lf 1859683) (lf 3162439)) (node (lf 120957017759884) (lf 7896134315035445444742) (lf 128108474212521) (lf 3539325)) (node (lf 15369347237) (lf 123709085556937) (lf 2056371) (lf 13892812828))) (node (node (node (lf 1122439) (lf 13893173320) (lf 1122439) (lf 1122439)) (lf 3959840787) (lf 139103322218715) (lf 3293455)) (node (lf 47832447000599) (lf 516143) (lf 13134568226422340206628) (lf 3424599)) (node (lf 14966841503) (lf 745551) (lf 7315742821) (lf 12214255623)) (node (lf 127005875298467) (lf 6241820741) (lf 16712130775) (lf 116559507521576))) (node (node (node (lf 15944059559941) (lf 15435874383) (lf 15944059559941) (lf 15944059559941)) (lf 1499191) (lf 9298167940976811278492) (lf 3309863)) (node (lf 2214797335) (lf 516129) (lf 9076843046387410583718) (lf 3457381)) (node (lf 123705863938201) (lf 5436448837) (lf 1067481769849749676) (lf 15301927012)) (node (lf 102816082665643) (lf 1108007568553951430) (lf 2056315) (lf 123156845821996))) (node (node (node (lf 1302663) (lf 138552827412566) (lf 1302663) (lf 1302663)) (lf 9076653868811560468630) (lf 6510338081) (lf 3522875)) (node (lf 120407060603027) (lf 117111747322053) (lf 7047258153) (lf 3424627)) (node (lf 55528357404707) (lf 663631) (lf 1007735) (lf 13892780056)) (node (lf 792728653582860428) (lf 6510256201) (lf 141304224653533) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 401453) (lf 14967070931) (lf 3285391)) (node (lf 1204243) (lf 483373) (lf 15504023779) (lf 3195211)) (node (lf 2080595991) (lf 44535120453641) (lf 1117020816129196200) (lf 3441023)) (node (lf 1368103) (lf 1728595) (lf 1126035161941164210) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 139103053766813) (lf 3211543)) (node (lf 87421443301523) (lf 4228341807) (lf 1062977070778040516) (lf 3277149)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 8389501005) (lf 1105987)) (node (lf 1384489) (lf 14295908548) (lf 16577650871) (lf 126455112319016))) (node (node (node (lf 112710479093893) (lf 16912449615) (lf 112710479093893) (lf 112710479093893)) (lf 11437512780695877238806) (lf 6510338135) (lf 3424553)) (node (lf 101715631349911) (lf 581699) (lf 7047274597) (lf 3539303)) (node (lf 1008894837821505680) (lf 7315497029) (lf 909415) (lf 16644104312)) (node (lf 102816082649251) (lf 1108007568553853078) (lf 1007707) (lf 138550008840236))) (node (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 101717107875993) (lf 123710025212113) (lf 3350935)) (node (lf 981871590655615122) (lf 117111478853765) (lf 8121032777) (lf 3408249)) (node (lf 10773348923200854310916) (lf 1712335) (lf 1007699) (lf 125354526933016)) (node (lf 1062946280693858444) (lf 5704851481) (lf 139105000063196) (lf 109963645616186))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 8120770585) (lf 1720442135784439870)) (node (node (lf 3288473609) (lf 138553901154406) (lf 3288473609) (lf 3288473609)) (lf 16711622809) (lf 141302345375905) (lf 3506497)) (node (lf 6241394717) (lf 7822338331541218279556) (lf 128108608659657) (lf 3187075)) (node (lf 11611218085) (lf 5436448841) (lf 13651140118577370775602) (lf 94568469331996))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 68725718605909) (lf 3482023)) (node (lf 46730922074131) (lf 1024029) (lf 15772442787) (lf 3211601)) (node (lf 10805829783) (lf 936859236700815496) (lf 16040960235) (lf 10201653272)) (node (lf 56628540137507) (lf 14698586323) (lf 8121147447) (lf 100066832859176))) (node (node (node (lf 79791760533807327459983364) (lf 14228774996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550824083) (lf 123709890863261) (lf 3244315)) (node (lf 118209782161559) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3342687)) (node (lf 53328528744465) (lf 1794255) (lf 130307900350637) (lf 14227767303)) (node (lf 92919941079177) (lf 5839151175) (lf 141303956299961) (lf 11543273516))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 101717107859607) (lf 105784551419033653416149022) (lf 3359031)) (node (lf 101165338640520) (lf 1859779) (lf 7047274569) (lf 3408241)) (node (lf 11476967587) (lf 14832738501) (lf 131407344681134) (lf 94568200896536)) (node (lf 1417261) (lf 5839167513) (lf 16846250171) (lf 12214460470)))) (node (node (node (node (lf 1597573) (lf 138550948364346) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 6376087635) (lf 17249042680)) (node (lf 9731940489) (lf 94905178124557991190806554) (lf 9445746397716005126304) (lf 3195205)) (node (lf 120957017759898) (lf 56630687899719) (lf 128108608430249) (lf 3416479)) (node (lf 15369314469) (lf 5436416017) (lf 2023603) (lf 13087506460))) (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 3691405347) (lf 51132995575837) (lf 3211535)) (node (lf 1237015) (lf 516155) (lf 55531981545509) (lf 3424597)) (node (lf 14966579355) (lf 1044949476249731208) (lf 15772442795) (lf 11275395112)) (node (lf 127004935774371) (lf 14698569875) (lf 7986798647) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 15034081376) (lf 110512261243017) (lf 110512261243017)) (lf 12349489316) (lf 139103053717661) (lf 3227941)) (node (lf 6715326495144419672198) (lf 105015844126878) (lf 9076870068535266394310) (lf 3375461)) (node (lf 88521357631641) (lf 1925339) (lf 130307497500845) (lf 15033171975)) (node (lf 1400875) (lf 103367511432038389123694614) (lf 140754200477880) (lf 13892943916))) (node (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 9076653869361651925142) (lf 1004422578034032798) (lf 3522871)) (node (lf 87421711769747) (lf 55531042086981) (lf 57731273269289) (lf 3539313)) (node (lf 8338730055520019054755) (lf 14832738445) (lf 1657385143260282928) (lf 13087473688)) (node (lf 97318390243469) (lf 8120885321) (lf 1711436586065690716) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 401455) (lf 14832853203) (lf 3195139)) (node (lf 14026940553) (lf 1126004372998078618) (lf 6913040483) (lf 3211591)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 136904835670185) (lf 3359103)) (node (lf 125905692565637) (lf 123709085524113) (lf 1859795) (lf 116558702215196))) (node (node (node (lf 1237127) (lf 116561655005256) (lf 1237127) (lf 1237127)) (lf 1499315) (lf 123709890977949) (lf 3326223)) (node (lf 47832446984211) (lf 516127) (lf 13134550210374361710628) (lf 3490135)) (node (lf 1318945) (lf 876623) (lf 8389501029) (lf 12214919222)) (node (lf 127005875364007) (lf 12544200348022960848916) (lf 16712130743) (lf 117659019165736))) (node (node (node (lf 42333143965709) (lf 15436734566) (lf 42333143965709) (lf 42333143965709)) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3326247)) (node (lf 1677910025) (lf 175926021586976) (lf 9076870068535266164902) (lf 3359079)) (node (lf 123705863938193) (lf 6241787981) (lf 1135037413930401964) (lf 15435874311)) (node (lf 129204361732267) (lf 999917328870719638) (lf 1024123) (lf 125355869110316))) (node (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (lf 12416639145) (lf 53332689952801) (lf 3195197)) (node (lf 120409073885339) (lf 125907840344261) (lf 66527500738633) (lf 3539315)) (node (lf 55528357437477) (lf 647239) (lf 974947) (lf 116558433779736)) (node (lf 1062946280693907620) (lf 8120967253) (lf 1153060609606910172) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (lf 3288670225) (lf 14967070875) (lf 3293443)) (node (lf 1812127763) (lf 483357) (lf 15772459235) (lf 3244363)) (node (lf 6375596059) (lf 44535120437257) (lf 1925227) (lf 3473791)) (node (lf 30239321546787) (lf 5839167571) (lf 2023543) (lf 126454307012636))) (node (node (node (lf 22541129293829) (lf 126457259802696) (lf 22541129293829) (lf 22541129293829)) (lf 12550856883) (lf 123709890928845) (lf 3227927)) (node (lf 100615582834835) (lf 4228341791) (lf 1062977070778040484) (lf 3211615)) (node (lf 2214830105) (lf 1695949) (lf 8389500973) (lf 1597575)) (node (lf 10920688686960707141640) (lf 120960574963908) (lf 1117028512710705334) (lf 136350717116456))) (node (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 11437512784544503480342) (lf 6510338079) (lf 3457321)) (node (lf 101715094462601) (lf 811075) (lf 66527500755045) (lf 3359083)) (node (lf 1008894837821472912) (lf 7315628109) (lf 909359) (lf 16912449543)) (node (lf 129205167055019) (lf 9076798001593970114710) (lf 1007675) (lf 102266795671606))) (node (node (node (lf 927837191354318982) (lf 126459138850916) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297257) (lf 141302345490653) (lf 3375425)) (node (lf 981886983952621714) (lf 125907571875973) (lf 8121032745) (lf 3424633)) (node (lf 11342749859) (lf 1695943) (lf 1007667) (lf 126454038577176)) (node (lf 7449485359) (lf 8120868889) (lf 140754468831452) (lf 12482895930))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce11f89f18bce076c14a48a18bae25ec45085ee93df119423088f08ad715642b5462d8c5a01aa4f6c49d0b7213624f5c3fb07ee20ea326c55909b118b631687070c9911ae062846b07ad0f761c0837d09210f5e1eb858d07b927a62dc831307b91b8e01e80e28c671b8c31949e7879a132a14cc36307350a4e14c8595052527961fb83ff0ef5278e1fb83e510d9106620c841b052d2786403845d10090c2e170830a81c303041ec40bf817e03824efc5590c0927760d9898d0ef9276e4ed850309d61ef24edc7af09da20fa4ecc4ff0b85275e24e84ce93ab02bc1ec49d38e7601fa4e8c0af08b20f624e7c0f3021d27362eb8606939701640a981148c2b1c1c30a80068d231be434846ff8dfe1c04374462b8df218aa20bc10f021a105c1b7845293930f6c1ee83ab08d9271e1428252938b132c457865880c30dbc03046a38d460cf24e1c2850ba1270611c8250937f18442e749bd892e138c4c18999096926ee29985fc937316341dc49b7889e0eea4dac44307812496138826f041a24924d9c3bd1363166c12849af8b2e13624d6c24f0b360ef24d5c5171353013c19549a7915a19124d2c0b3016222a24cbc2ed132d191605a85b104b518a631486448c5f18bc03549a3861e268624b84c69277142c2e5465f9276197a313c6270cbd267e03586a50e0e18b24cec1b304d922e603888b88cbb1c0432e499b832a0942455c1c505ae22ac32e469f8d3e0cf24ccc91d0cb5265e24b84b2932b0bb427984b89327162435ec5110b951a8602f81148c3b1af419e861d0d41264602f81fc9147164c4be45f78b22127c45185f6931f031c138498d893a16e4189850709a9262e2d9850b12e926262d781a504b1261e2dd85bd10ce0f94438498389c606940e049818872260a359c7190d6525fe24e82fb0a0e130223ec97b08fa13f43c848f583220c14260447d92f625fc3cd898111ea11f43cc498588d20eac1ea447d8b720c4c26d87950f1e1cac27884ff0f3a1e1424e84d5035e06c423e879707fe1d8c027832d06560e5c17f807f003611ac1d683d488fb0e9446082fb077211f419248f59302136c3c7872b07ca1e5c27884ff0f3a1e1424e82fb11ea06442604983874e0ee24c0c4e50f3d25fe4bd84fd0f2213943cf83f7080a0fac3cb87630f320e9426d878f0e560c4c2dc89390182013400d84a509aa06bc0b28785124613e43ce404d809a0bf4195497d85ea0ee24bdc5a10b8525e62ae845d0c1125de11283910ae5082e29385670422082c14a4975862624e42cb84d492e716b4159855d09d22272305c087010a0b5a20fc12f083e11b2304c60b0aea18224b8c5790afe181a357c7010d5d25be2d682bb04b5258e4b1807f12db03c4163829692c707544b1496b85f612f24b4c55d0ad5259e2c885fc92cb128425f491f923e15ca34ec69d0679258e162829492c30a74407495f90fa257615287d492b708dc1264959830e24324abc6130bf525560ec829a92a7113c4a8c3a50775253e1688296929b11743034945852e0a6c094894492970a244a4c5170ba524de2cb83ba91eb145449b46d791ea1b5a4a3c5b70ba12516104807e9287060c1284941832a24fe2a684be8c931c3c324493d831e092a17bc89f06560cb417b839a8dab1b542e1893b8c4e1c0a49cc3130b720f6a49bc2fb1246060400d83a9077924d649686d1121524ce0c3824a926316cc2da8318925f2454196832b05ea0e6a496c49709be12da495c2e105c60caa494c6d50dda1ac2493c58f04e508161028925825201fa44fc37d06fe0cb2368c89f0da1248e17d88bb098124862b984b9123f1b9c48ec70f0da1246e0bf824a923308ec0c1824a922f0e9c1dd4915865a0cac1b0830a9177165c1de468989e21a22312c6250dfe170a344c2d70d1222ec2e149138bca24462a685f88cc71c24331490f8b2a17f2486c2390495242e26f85c29033206400d49098c1a174a483c4e50b8524163a4884700fd240e1d480a48da71c0436947fb8ff61cec00d41cb8a2a0a0c0c781ca920309ec47fc5b70b9d23f62d985050b9523ee14285130ba523e6333865891ef16d42e748f58e321b92479c2bb0c0d23c6035833d0c5e23be384869c91db0d3c22a48eb84da09c409880d091d30e9417483bc91cf110c1dd48e5889e17ea471c44107751b2e36686ca91c30e941ed48df91b61b92462c23d04991c5e462871691bb235c26446d98e021b62337c6290cdd236e38c871691b3088416b48d78db21c0438e48d58bca1672469c7010dfd234624e850909a1233e09580a1019d23362ae856c9197113c2fe48c98e3a19ae380866a8d6b1c0435a48c782920b5a462c7190cfd230e1f9883891830e941ea48bf87520eea0e6c17103991bc63788586917b10942f746378d36188e03586230c6d22ee3148704917307f40fc816703c91c36387870c916f0a042e748b58cce1bea459c27b0b9922c636788af8e321b5a456c67f0ccf1c6433348ab8e021a0a454c00700d6185c384862e8c37001c30cc61b0c31229e37686d4914b18a434446ad8e1e1ab2451c435088a0d42450c70d113f1c3c37e415182ae054403f434d869a006a44ec1a50992160c12c489b87d610143bc489990c20fac431489789ca1fca44ac2fb0771224e3f683eb0fdd224627884e510fd223e27887f0911b2034445c29d0fb5) (ReplayFast.packedGroup 6 0x172448c49ff90c62184433898b080620da4d3c459061a0f5a33ac5fb0bfe164c2c485d50bc2178c2998551134e294433a49a7855a08b41c0837d06fe123c110884f02920b5c33f866708ce191405789fe8ceb0ab411685cb09b628841c0837f0cea0f540a482211096269c16b4a218b5a0ab400b80190442288433686670cd6192c33f871d0ae60b5c303838502921164247801a944308b43228a228a471ccc291880110061dac5108a3114a1148e51b8a4f0c1a287c14f8a28800f148c003866503a5293e3998a4f144229462fd85ff0bc2178c2a8800e949f0a7c3ca4a478b6624ea399c7331421290e14e8766945f005c00c86ba8e67290c5178733053a1cea521c767053a1daa517ca430c1a291c5178802949b165c1ea4a47855a293433f8667148e0ab411689890c8a16b42338259015e067414e87d313161f62526c29d0faa292e0a488d8949301142808221132a26640e24a47853a1f2c20187d4948729042fd85ff0b2616242ea85e1148e290c1fe87fc948f1af42aa83710229290e15985ad04aa290c333866b0cfe1c743038459091a291c524845d053a1f52524c7d310da08644634a478bfe0f641ea88cf062e044447e8a4586e21552521c22d0566191423380af14860a743e94a438bfe0f6c1ec831711fa15541b283710926107c0884a41900628fe14e87d0947b17ec2ff85e10bc6154450d4a27853e203a510ca21144e28ee4068a39853e1e82513ca270ed628de14f8762946b17ec2ff85e10bc61544519c019002e1bd2513ca27101e28b4518c60d145f0fe44034a2d8bf617fc2f085e30aa228ae00c80170ff5289e14f87a3144e1834514c3f90f35289e2fd85ff0bc2178c2a88a258032005c36d4a238bf617fc2c985e10bc615442338019002e02bc37582e307b528864018a1f853e1e5a50ec5fb0bfe17842f185510e1f00643874a198342286250dc019002e1bca50cc19f1349285e10d8572942b15cc32e86e8942708742b94a1194161e1c507c29d0f1528362d985b510e1282e14f82a30f8928260578466940f16b412c4a0590ee13e43dc4a038f621eac45449f18b260eea498c23f04d609bc2c485bb052a07640dd492f83b20b3400c492b848e27c400b48c3909e10143ba4419848e106422680f3002e179c14b481d903a213a418c8350802213a416c6f507e61baa414c01b080a1bd2412c89b10da0fcc3bd48218bd2108a40ec3eb1095206640c88c30ee120661f784070ef1205640a877b080e20ea40ac40508021dc2408c3d707b216e418b47e3893e16723e4c247048a0d2a3d6c369077d1e3e2f4872b052d1dbe29b87ba817b091c1d480bd01f2029239ec41b0bd21cf43a4c24505351cfe2cd83be8e7b17a41a5872b048e0a6a269c4d30b16135a395c0fb06951c6642381d903b6003c387c0170e011c2617083be8e0f07540ec867d00fd0bde17b892a80371d4400d46f78ec21bda37ac7270de91bce3ae86f28ddb1cdc37647018e922062375c74d0dd51b7e3ac86de8db71cac36d46cd8eaa1b32362c72f0d891aee39986ba8d731d0435c43518e8a0d42171c03b05c50b6639e82d88df30dfc498431986fe0c6218ac37f06290c5e1bf83168cfb1d1433e403386ee0b7401943518e7e0d4200cc01906a1003e0078350802f005c1a8401b9042006a37bc83100351bd63b7801a8de720b400d46ed8fc6006a375c81d00351b7e414801a8db71e3c00d46cd904a006a362c7ad00351aee3e4801a8d73204400d467d902a006a1a5c34b00350b8e171801a85b30b6400d42e585ca006a1a0c34100350b86170801a85cf0b9c00d46218cfa188233dc67d0cf5195e33e86568c8719f4321406b8d8a01aa003c6c5000d1a4e36286928d3b1be435c46538df2194a327c6f90c9d18fe37c863e8d331be434c46958e121a7230bc7090c2d1a3e384868e8cef1c2433b468b8e0e1a52330c68b0cc118e638086388c6b1c3c31a46738e1e19ca209c6cd082518c636686308d6f1b3435b408d8dda0232325c6ed0dd518ee37686da8a4b1c6429241238e32048a2c3c6f70b0d18e637a85868c6b1bcc2c345258dbe1492209c6bb0825048e3258122811b18e404646318c760232035c63500d5187e318806a800f187c00346218c42001a495c92b125d269601789a492c708fc4b1420b8706082a48ac92b122917de17385f692eb16e44ba49e38b46241a485c5a3121525be11d894288cf08b44b741cb809e072a0d6c031035906ae01881aa86230de423342f385b60bca023c02d008d00ce019831087270dd41c940bb805e02ea14cc37d053124c61718930860f0b841834051806a01421ccc37d07310e6e1be839a81a300dc06840cf806e033a0ddc039037506e601c81b89133278c44c446d870211b21d8c2e507610c2617083088acf0e0c2b344a985ce12a2237c38108dd0c661718318862b0b8c18a431785c60c5a20fc381083d233e01b88ce8ceb0e041be86749403157424b84c893ff0f7c42549a98b720c4c26748ef862626a2319c63300d51bc61898804867b0cf447786be8c2f185c00346758916213a338c68b0ce9081638c86708133026410246478e321bc230cc1d905290b362f3829481db03b400386190c8d0b2e1668079059527f646d86fa93f70f941ff877893f3031c1eb49d39002274a4fbc4ff12f527d62cb85930a61)) (q (ReplayFast.packedGroup 6 0x2bce11e823b0de52bc6464864495df08b415d8989119229aa576c36b02292bae41d831310d92ba60478050846b016408a42338466126c31a4201846a0e8c31a41ff840207fc0e04ae7893212ca15cc22d01660ae2572c1c1033a09b2571c7290f1a23c234cc69f0d3223c4232803295c316ec25281b509a12b7e11e86f495bb0aec3024adb85760a3a30ec407106d10c630e84308a7b10b429e85ee95b308f43764ac589362b1256bc49d0a0e12fa566c7cd0e621f1c478416388ea2b340b14ad59516178c2a58a4e95a70eac2ce4ad18bc6293a566c7b507fe1d9250cc2591432096a23ac16308ea2b344354acf828a187a566c3ff0f052b2e0208179038905860e2816103852b260218ac7835a070a561c17103890ae615c825a953f2a6454f85390d292afe2e0860e93ff15b42b98201133f267c1c946a190be006400780170ded11d60b189ff10061a8423a4abd88b2181a23ac84708ea28fa350c4ff0d41290e2ac89a8943f178c38746a19006290c4018a3f0bfa17842f18803143e1a843874a438a66290a387c8470e1d290e2d085c30df6236c381864b0bbe170415782210c26181c2b98459070a122a4ffcabf157a1dac3ba89ff148528ce2f185e10eea003c5194abf82c62afc56142c385860b043174ac582e612d2561c3ff0ed52afe0b18abd157d28ce3ba85e10bc628ca560c1710381292e2b98a4b072218ba4c8c1831322006255fc2af0bbe16842e084ff0442184c2e186fb0e06236c3258a390c0e1dfc22c83fb13f6122c3b883130b720e141ea85730b2626ea00fc1c1003e070a55ec3ff02c52aee3ea819510ed2ae623885c10c252ade1288253046e0a2a55ac37506f615c2559c3930ae52ac617282e70b392abe0e084b10ad92ab62dc850714a92aae2a685fc95531afc1884aa7843e051416b422388e2184a0a3c14704450afe2ef8121057d046608c811b0c0d2a961bd83790c05088e0218223072218c2525c5730ada0e2452542bd8bbe0af42af8604953f2a6425c82ef0d29259e4b384c282c7058c3d487b50f821efc54f85ff0bf617842f18a4f0aa22a8e14e87a4954304bc2374a4f8f66293a54fc60d0f720fe43b246398c721c72326c19d0c992a761578606949f003c00c80170d8928e61578a6a82c7058c51c8889147a1fda51cca4f14712a6e2ae85a90c052a6629a849909692a5e2b884770c112a562ad85350ad90afe15f86069527125425a4a39901a222c406867314712a462d58872951f01e40378228951b237c2b6467390b619cc2f085e30d42286a339c6730bf92a2e2f085450bf9293e0b18a4f147a1faa387c00f0e1d2a262ff853311992a1e26c8856944b003c5124a5b94b60f6a542c559099d2a0e33f88db0c1129ee20187fc8c4318843554a4f949e058c53d89010fbd29ee4808a7a9503177c157894c94ff05dc25a4a7d829204fc3cd4a7b8bfe17ec2f085e314ee154453cc29d0f8529de3f48019001e005c3764a758b6a24ea527c163149d296e066846d07a9293e5278a3d14b529ce2ef894c94e3127428284be94df14142e84a6d87f221e2535c5df145929a628885d094cf05c45304a6584f61742133c505093a28bc189898d099e00e413381b7036a24e42b383ad069a149c17f84bc94c70fe441d4a6184f6297e11b824a94bb06541254a5b8c1a29661fc87ee94af133c26a820f0acd2956189849d131a133c10785670372149c0b284be9243086c29d838d1241123e1c2848e94a7247437388cc949f28f43b44a4b8ab61a5251ec237146b09ec126494d8b562532518c171049528be28585d0945b16a42ae8604945716bc0d284e3092e132a510c00f1455287628584d09437003c50d49af90b6294451e499588b6117c4784733808a14040e24675935e0f7a339c5510a92216c4b78115021e016c50d80f50de511d65288a1c84ab003c517416382c6203444581631112203412a828b1472093412981150b2a07cc2fe41d3900211d20b1c1d3101e058c14e87dc8ce314ec4ca416382c621aa332c29f0f45058e0f3878302c60ab41168989110e191443a85ad08ce0964057819d1316148e1fe884282c719ac38e86670cfe19b431386690ce60ab43c1885d0ebe16b42ef86050c0e058c290c3f90f05074e399852303a62004401876b146211d65288a2c83a719d43bb8a370eea27fc11085df0b5a18343bd82ad03a6199c335867f0e3a0b5c23a860683a708842ef85ad0c1a1dec3b98725055a08b40f3898908ce09643bf80af033a06840cf8a210e461c7c45286710c960b5c0a5813d00d618cc332864107c202bc3bc80bb1316027c3b8828f0a020e340e985210ae528862d9860d0ef61814303855908b211743bc83d707b2165c1d684d114420b8a4ffca51146919d633a89ff146f016c08a4a23918a006a4ffc60d03ce27fc15686690cda199c33586730c4e19fc38e8a23055a16b42ef86050c0e292c1bd85df055a1d3c0b1c2210abe156c16b813b028a01ac31986650d86058c1f3831082c708b4208828f03a6067c0b180d9037d288e525886293ff0ab411689890c8a18342d685df08ce0964057819d13fe288c525822d055a16b412c819d08ce02bc4c4864510da21e44c583fd1075288e33f88db0c0a181c2ac845907f2288a514c38911e1288e506860d0ea221b443c83d90b2e0eb417284d11443) (q (ReplayFast.packedGroup 6 0x2a240268287100e23761f6876a8daf0fb423cc2870ed5068e2ed81a2878f0ad410b82d683a32b140e84273874a0ee20e6c55d145a18242ed899483471774478409b815e0f5a026ca8903a6013440385d10136068c0e687df0b5a0f1c405855d04e611e43fe840307ea1dac36b880288f315742d684db0a22145c40487a9092e08840d28b17099211e445786e50ae11b5e54483a511c22c7c06284cc878f2a242e888070a0a142c3fe83f510060e941de83c70056094a301c4a30b390f1e1de83bb08960c220e6ca8903a601342e8809b0346201c39d81cd0a160f1c3fe840307ea1dac40180c7074a204409a84cd88da0bde21c83ba839b136c405855d0b5209cc26682f708b21ff430485170e461c7c3d488a50c9608840e642739016136c39d830d062e237428885170dba20243d488a5092e088416b84790dad068e40382ab05661f7c1e3880b0aba201c15582b30fbe0f1c40585a9056a0adc26d873b0e721fe43ff82730dca068c186831711ba144428b86d910121ea438e849704421b5c54a84730b8a177430141a38b520f0c26d87390ff21ffc266845905ee1ff4288851710121ea424b82210ae22a541c885c50346177436c871d0c050bde20183f50ed62c444014273900e0aac15987df078e202c2d482b5056e136c39c87f90ffe22bc46d88dd099a1164301857b0bb6177426485c5033a0bdc1398221018e1ea43b5851714f5237640584db0e760c3418b84c70a22125c40444cd87ae2c7c0638b0310050f1e28587fd08060fd43b58803018e2c44266827285ef15ec2ba88070dae1324186819d04da09cc2cd82430482031c52d83d50ff61dac20a83f90806200c3fe82fd0771026e26d88070e721fe43ff880513c216ac1f083e910061ff4288850b0a2e202440587a9092e1574110809b0fbe0bdc15582b7056a0f1c38f8b010bb617742e285710dca22bc264819d04da166c12182410ff618e617e83bc8b8b0e4451443c78aba125c2d5863b0c9613242638571152a06741e38391071209b4478822b0bba18e430142f78aba25e4391871f114a192c0e6c2d708f215c204dc55d0b560acc0d288dd12f1013640388010e7616dc2d985b50df217143ef880b100a0acc4bc87230e361c7c337891d0c7625cc3d483ed0ed60f841f488030ffa26ac027804d05d20bec19682f71012026c26e8497039a12da38bc717118d074e4a485cf03a62d0a4a4c1d30f522c343fe828512912c362d9880b1512201c1c684e71512201c2da88050b66202c2db87df056625e438f864b0b1225a429985f88b9b16cc28685cc8daf1b5c2b848b385ae1c5c4bc45d38a7615b20e9c8b30fbe2a2440381d310062c9c59d85330ba620245918a678bc624ee21c85fa8ba71f1411084f502ee2c3440585b3148e1ff41c685730dde19843998b370ed5074e45987df1512201c5338b3d0ffa074c3c581431276153440485d30a16202c59ac497162d174e2e98b0387f21daa2e9c2870ba524ee50881d3967a1ff453388b30fbe2a244038b3510122cfc0e987c5161a0f844058a0d1275074e40081d30aa22c0a59fc8b30fbe15243e28b0d148e202a59eca8907ea201a533c8b30fbe088454488070bf22cf42c4878b0566050c16b867f0cce22bc4b9880b12760fd43fe48b394ce136c4594a678b6e2cfc544880714ce14cc59d8b4587f2200a533c5b70b9616dc59f82211512201c20187fd0a22142c404880b092e2334373891d14ce12d25a0c4030ed522de2db88b6967f22dc3b546d78dae131a59ec8010bfe17e421e845116792cd659a85fb0bfe178c5914b35900210f42288b23144217842fc4b03887a2882544ca890c1a172c2c48b3f169217ea544cb3f0c1a200454485cf0b122d1c2fd4a898c1a2cd45a58b411006202426d8b3f0a66183440081d30bf61f142f185e114420d94249821d026e2d343408685123a192c5a28a8905da2c0a5a6c2d7165f0acc5974b458f8a136c5a24b4b967e2d264008b47888a112421a8a210a9228425a2c4b902ee2d0e14287a896832cfc30684410bf620042c985e30bc20ee41b48a20967f183440085f90bfe178c2f0844514412cf62f08a20964f2cec0e98549164d2cee2fc85ff0bc22c9a59cc60d15f92c9e4008439164d22b64c488ad05ad2c5e27482210aba2c5a59bc2870b9d2cd64008b350bc617845918a21088a17fa59ac5fb0bf210d45914b33888218342fd4b31831a05fc3fd4b2f84f61f7a399c2210e652c8e40085450a9628824d6c24f135a08f411d8b22965b127426a4b2b815e11644084b298b360eea593c44b14412c961df84bb0bf92c8e18282e0960b0a845824b218a2e270a58fc5b511812c7614289589633081c58c4619848a186258dc24701e60a5a58cc16b03c52c5e2d481a505660b5c264863b0d0918de33388af12e5068e26484c7034618dc0194b158afe1812589c23704f209c2588c5bd018e2382587c24104860b82586c177043614ec4de4b0b845e08c430b4b0982ee26f2583c45911b6175c15985ad0c0d2c1615287c504a6064c0c188c50ff52c0e3fe850b10152c062d5845d0c052bfe2d984d5099e083e10781b895fb16d42e548b38b6e22ca574c313064a0cb408a802515d12bee28885d294cb14445324af9832a06640c28af694d316d45344af7918a1aea532c5b714c92bd606583ad1271) (ReplayFast.packedGroup 6 0x27be24b84dd099125ce4b989e193c2218c1f6886093c30fe41f3886c92e71ddc3bd83e10ef104ae09580d0924f09041714191893a06440c082e309a922ee11c829691531e5451247ff8b6614342e8426b924e09aa3fcc3a511c51cee42d85450a96286a39cc5e50bd21a820b7c209041a05ba37cc2fd136516062c084b28d1b2c9c3e246158c2a1a3417946a589e2170a345c2b313990ca634586a4838f071c19446f1821e04341b78062810f021c04485728daf168c27685c28d6f15fc322425d89ba2c5a026c25d0f52013440786b5850a2c122e5c1a1033e22a2140c5b3145d097614087df05660972240c23b047a1fea12ec25d1006120445d87fd150a0a043ef804d101e175c2e586b510160c4c1f388048d6b28b446b89728b970a043ef85ad009a203c2eb825d1006120445d87fd150a1ce43fc87ff0cd2199c335870d0cfe1c7429e8aa70c0a2734516855b0abe202c4f786f084bb172c1408a850e76120437c88bb0ffa09743ef804d101e175c2d686b50d6e201418c89e1016a088436b825f033a2ba433f88db0c0a156415384d10f16165c4734ae985021f7c2d68a850d6e201405a804d101e22ec3fe84810b961ad44f082210dae097c0d0864508ca1ce43fc87ff154e0a9431782a70f8a2c2c3c5831d003a060c3fd83a911cd1b5e333867f05ae0a9c09b878b0886122c19083c08d6f0a043ef85ad009a203c2eb85cb0e76120437c88bb0ffa0c4c1d2880b07b202bc47c46b585021f7c2d6804d101e175c240830d11761ff454286070e461c8433786b70d6a201418986d710151ad605a86450b0a0f3a2e5c28109022a1418687df009a203c22c85cb073a0e9440285b1016a0f3c35a85d70e3a181a2e5c4590e76120437c88bb0ffa09742e586d710160c4c4028a55160d1b5e14087df0b5e013440785d70c0e135e391871f0cde18ec4b9448184ba135c40285b50b961b5c24083a5163e2a3452ac47f07751b5e14087df0b5a013440785d70b6a19a438d8605139a156422c83d507ae165c05784cf04be0694405448190060a043ef85ad009a203c2eb81bd09ae20142da825d150a22ec3fe85cb123a1b5c1ea83db08b202bc30387230cde097c12d83f9034a160c403880b09022954192880905d214dc27a84b28daf200c14087df0b5a013440785d7037a135c40285b504ba2a1406988bb0ffa172c36b84590c0e1c8c38f866f0c760fe4403847f0902120c4b982a710162ba43c546d789ae20142cb804d101e175c14085b504ba1f7c1eb80af0b5a1b5c47c8723101619bc26a819d04bd2c8e585862e89af0a043ef8a85016a16c412e804d101e175c11088f9101616cc591825f033a135426b849d0ab2202429b84f505612c8e1408a85009a203c2eb825d0fbe2c1c2d880b511f2202c2d987390ff21ffc33486670cd61c3433f871d154e18144e686d7054e156c2af85970f1627bc473853d100523e60d288f914592c1e54283ed100d2a361d285b5163e23844e2c133077626c620a846c91f3232412f48bb950a013440783fd07e2100c4018805100e0e9415388e70f1518de17488ba85632a3430240ab838623e412f40a7814e02ac30b425d85021f7c159825d10160884026880f0a0a202429b8a850a161ff426d82b10e6605c431b86850c9615cc1c688071362200c18e82a70f1526c61fe8a848c6f2a1412e880b0a161ff411082b10e6605c4026880f118e0a9c403878b063a0ff4401431d9362239a158c25d10160884026880f0a0a202429b84db150a0a043ef86590cba1a0c37482d7118e15cc5828137100e0e142e48b070921097614087df034a136c542822104ba1ff402281c30c6e196212ec22105021f7c0d285af09b62a14026880f0e721fe43ff831b0a22202429b8497137a05c40bc8173063a0ac4591866d138a09741158250938b06942d780b1016a269430b80430d2e070c01989c4863b14444048497009a203c29b822105021f7c0d285af09b62cbc2bf89890cd219b448e86270c76192c0e184cb063a15ca597c04d101e144440485370442136c58b4b238a22202424b804d101e14dc11082810fbe06942d784db0c4e229c31d864b038612cc2658573007a0ba41868385064d2c5e516855d15192c362da89a29607144c2e84b018b1a0ef2542c76b050e2a12544c53709712a160268b05101d29be2d98a6e94f70ad415b88f083cb157c2ad88f08313062402d81fd03ea14ac0f24a5b89ba12d2514c8db1459280628684d69347145c2e849a1874a22524a4c4dd0b5215744d048dd89ba280236bca2d0c0a2a1440544cd8b5615744d14281809a0a04407447983261fea18ec30d007a136c1c2831d0ffa1444404832705d212ca140c27b1609099e0b8825083a717f42c884be809b2a24403804d03a60a1c5a041d3809a2d0c26687fd03a601342e385c9037a13a427a880b10121b5c140826714a90a06110804d1512201c40288dd0e462294140814908f10a060268a89100e0a0416b48dd951201344f08b2f0c110a0615987df0502237236bc1d3099a13a440584f5101212743fe804d0b8e172454488070ab2133c18986d7100913363fe81d3009a171c544880712920a14143827b0f521dac3ef8221029216b415982d70cfe22bc46d8a29168a0e941ed8b1f02661332514c30d0626202c2ae89ab945a15ec2634949900a)))) (q (q (ReplayFast.packedGroup 6 0xfe442346ef86fe0e044fc45c9830a06640dcc3a905c9056e0dc87cf02b60a9442f415b947a056c4eb88570372170403e807b0fd20b44577880d0bca2eea0adc15b0c1a213c0dc87cf044217040de837f0702214c27a853b147a1fa41598b0910ae2e9c2858835071a22742b988470dca1bbc58f88db114a212c54088c7101a296c3ba41b9947a056c4de885f0c1a213c11085c10fd20acc2d681b910ae13a40d28aef0aba20345dc885313de1b6438e87c88373056c5e281bd06fe01f41c18ba70b9224640dc84d90b3209324dec5c1137a0a845e1cbb9101926f60ad8bc90fd208840de85c110a614dc150880d178617245d38857137a2f360b889c0979309ec5e14bc582b6171c5e4415b8b820d1c03e807b06920cfc5e688a912021fa4168815b0b1e16242d9885715de0a8c153880d0f9e217c14a85f907bb07b4128415b82b6213c5e2884b07da2cdc3ba415b979a01ec0398b3702b60f725e6cbcd109e2f1442583ed0eea2f2e1438bca978b16d41bf83810b9e0f5413d828717892f361bf8381179609ec1438bcd109616d45e7cbc507a92f365e582870eea0df41c0848908860f9c4234bcb8b9e2f262c7824c978f05ac0dc4bc586fe01ec1c08bc493af14144eb4bc587ae0eb40674bc3960e231433e4bc1861e20d25dfc237177b09e41264a5b8bca296a5ddc23900fa0d2414a81e302ce094252dc23900fa01ec1a4824d04a209e41688a5b05292eae5d588c287bf0f7c4254bb9832a27025dbc37f07020e0c1eb80af04ae06740d288570b72293652684d8976b052c3114bb3834a095a543c5890b220dfc1c1819d034a2a1a5d8c37f070616442c484d8940f08b45034baf808a20d233ec183032619f25d2c37f07020fcc1ff8ba497570dfc1c08baa84d309a426c4bad888212225d5c9f910392ea648e8996974f0dfc03e83830b66133c26984a503712e9642588470b7a230244fc04f113d1b5626f86d493af0dfc1c185b313ad2e8e17d832497430f5c42546758b7219d245ac8b50b852e7e228843d0031268e1f489a310692e7630684490bf5247e279838d123d2e6e29d821d11992e6628589a8972f0a1448d4b958aba25ec5c9c6ff0ad92e4629b8a5394a628922bcc13705ad097e27a817905e22a2212bc25f0af2095a5c6c3fd0fc928762af8632865f142c19743b18bce149c2ce84d906260ec20fac7b510ca13e443441f18b662872006c1d9001a07d45c681f113812e3e2c1857704b12e360ec800d030607ea54bc32309b124961fa87708f931a0c3748a9705ad07d60c181f48c2b0f9443a4245848a250a0b7c021063e1852006c013001a1f2402f816f12492e2e0b884b492c7220429b88888dab1b5451247498bca2392253c2210f7108465c284f30f7505be0ec8013001a1f24122805f00b2006425387490bce04b44b182d102de08440f98530916708844594b898aa2152400c4b87970e13d4274887e970f1eec26e87bc970b13d4280883c97070bd422683b88b9b0a142e6436d8bf20db42fd490f921e09425c0c10f022602440314a078576281a5bfc239049923b61a288ec96fb10e42258a7692ab15342f185fc8f9303dc2f487c912a92dee28a830696f3179454585fd0a9629da5bbc4ff0da6234c25a857713b12dd64fe894c913b0bb444e4b73860a1cfa088c0f702212dc60c2825095b308ec56c47498bce1d225b7c44d087629da5b6c5e901ee0a5a166c52b059903861d680e096d705544e748a385660abc3ef85e50fee179c2f48a7708060fe43f287eb1146113415387888c5b0acc3f8414d8c5a05325b4c3f110e92d9e462891b154e1bda5b2c18303261bda5b1c4970b5a069427184cb0dba1b64337871d15c725c44c44a03874a23040998b2f0016033a4ffc0f70225208607b8820924300c4490469985ba1a6244ec17711391e3e008878e89a70dfc1c184d292432ad44ff469986f21a6244ec50112410106016804083cb0dec0f245c586ea17122e5c0310b9516be2d7889c932b0de44ca461585b618520c4c00d03111e4e3c98ae288eb06f423a492f8e5a280a492c245125d09c61388924928f09fc4a341918a120642266c4dd09992d862d385c28f1f17a43c7499789c2265a500c5b314012d7e11e825087bf16f41ef4b5d8b6a1af212ac7cf04a928864008a209437216c50d47398bce1ce2240c23909010c6601d8318862f00ec18b480d809a20325adc5890b1608241088530964705ac0dd40418086010459145878c8a19bc2c34b59809e24525abc18d049d2d5636784b696a7076c14d4b518b1e0a141274b4f8a9217e25a6c19b04a10e66219843f00310d861b08398969721a41d28872883b15242ff43d387a60c9a09ac135083a11b252dc16703c51e3e07d8247002a002c1a7878f14b60a6a5a4c9bb0ad92cb62848b2c95ab17fc56a85fa968f15142fc48eb84e223aa18ac03b06292d162f285fc917b1c3445e4b438b360f525a0c41512a10f7e1d680cb07bd2cfe0798112967b0ea459d859b049d2cee0bf818d05c92cbe1de83bb06ce0c22138c037007209c2095c0a102552c9e2d482b50ac618121cdc365073509762eb853704b92b7e4e3824d02fe063456f4b07921a2c1248dc23b12352ba62f288ba954f06344e34a85843a1f4252dc20903c528be29581e2858716b4161862f08be181a512c49714b5) (q (ReplayFast.packedGroup 6 0x1f61a7843900f9056e43487a1089e222203ec86b0f46113421d86a080f7113c21c844b115101ce039807b10b616a42d6885703ee1fa203dc5a100e701f442d815b108e01cc1ff877480e701f442d815b108e01cc1fd883480e701f442d815b108e01ec039889f0a2a214c14987e907ca0dca0adc07d10b601ec0ad8835038e25ea0adc74510be056c03e885b07de1fe4425415b80fa216c461807d10b601ec1bf815b10962c443f4826d09a60a4c429426d80fa20c442d415b80fa216c1f5884e80fb1d1442f837d070209b4427860d00fa2eb4423407d80fa0a14039407d80fa09b4427815b0e8a242442f415b82b61dd4039851707fa20d20adc74510be18341be838102b6122441a844107c6211a148c50d0b660a242e8426d80fa0fa441a815b07da1dd20adc0730a2e227a03ec74510be01cc1bf838110962c7c2da884700fa0a2458685cf106a18341fa884e80fb1d1442f884b00fa1834427877506fe0e043e4884a80fb16d4039837f070223dc13f8bce80f7056c42d826d10020a4442b81f70e8a0cfc39c807300fa01ec1688b1d17750a460ad885b00e60a140ad885b00e60dfc1c082cf109e0a444258b1f161a211c1fa883485230b3c42782910fd21bec46d82b312f10b3e3a2885f02b6216c30688f710960a443f4855d0df6236c15986050af624240ad885b0aba1bec457807309b6145c5e084c685231d1442f815b10b616dc14886ef10960b3c1a3c60d0b9d0b3e03989a3109d0a460ad885b0b6e1d1442f87750522183442785d100e6145c20188348523056c47f885a84db056c42d86fb11b6199c039837f070628e442b81f714020d1c3f4415b852209b43f4815b10020a743e786fb0cce0ab41168259033a096c05788db00e60dfc1c18a390bbe215c3038675109619141e587750c8e0a0c24a89330b1e13620adc26d0e8a217c039833f0e7217f42f6853304720cfc381864b069215543e7821d0e8a0cfc39c807d00f60d2416882951632056c42b84e51199056e0ad807284db1d1442f807306920cfc13b8237126609b440087390bfa092c0c7855484db01cc13b86fb11b60a3413642918e862004148829d0f9d09b6400807d00f628e416788570b7609b2148c74310021bec46d866706fe0e0c33e85990456163c11b87e9055a09640ce84d9052119f60398743100219f442386fb11b6199c499827705061fa43ba83e7055a08b4425825b04b202bc0ce867505211d0e38288a50e8608743a2885f04720cfc39c807303ce2eec15582d705461e54224884f02921dd4409c283049919f63a2885f089e1e5433e829f100119f63a2885f089e1e5433e82a30f9d1ece30985f8838f13942788857038e214a136c07306fe0e0c0d9826d0b321362269c07306fe0df428a8ba2838f01cc28484d306fe0df417d81c712fd1d1615082a510021d0e33e87ce8e0f0b4458d467d80e617b60c389c080e701cc3d94347833a281a149c4f116c10a4651c885683ef01cc3d981b30a1a134a0adc50909a501ce2f687cf00e606f403e822903ee056c148881d0bd60d1c03d8349067e19f415382a11152288438382d1052517b6152881c8aa7016c08943df871615ca0fbc073037a01f4114822107be056c40e85eb068e0d2419f82a705420a944548a210f9e2efc33e87750e0e154c0fb43df82b60a4440e85eb037a0d1c03e807306920cfc11482a705420a944548a210f9e08e414d867d0e0d0dce377884a82b70dcc11e881d02b6216c1ef89d90dfa1c3448e84ff0bda214c29b85ef0af62e2c12845ed847a20744cd87448aaf0bbc2594373847a20740ad885b07be276437e891d013a002c14884ff10261d0c1b9834706920cfc21285ed0aae22a45c0899b10a62b144988847084e10b412f861b0d3e0ed45734931847a0ea412883bf116b05c417484b88aaf0a9c40e43df86fe0e042d387e90b4a0f7a148c81d137a056c42d85a102b6216c4ec8705052219844984291903a0d241a3833f13de288411c80f30bd60a44128867d0aae20740de807d00e608a415288b4926308844eb8349068e0cfc4f78a21047203cc0ad885b09fe09445df817112621fa40e08a87052927be150881c93af056c42d877506fe0e045d283f3119e2e822a9c15b10b6207427f897b0e06192c38286610b1216442f5837f06920cfc29985530ada157442b8bb114ae06742838baf038526f619f834706920a9c454493180fa0d240b3867d03c51d1615287ce8e0f1d1403d807306920cfc383805b03fa2ee42a948b58f9e19f40fb467586fe0e041c18674903b217c0ad885b103a1fa44de8ba505560d241a3833f055e288445a81bd0eea179411f8295052e0d1c03e807b14b6275c07e80a104f224c24ebc5e50e8a01ec039844902aa2c6c51b8706937b217c40e87e902b6216c4de8ba50ee926f60ad885b0b4222d40ad885b04420df41c086ef10960fbc1f28835108e110424581370d12214c472c2fb078122d60ad8bab10b520760ad885b10be13fc2d389bd0c2622d442782b302b6216c40e83f7108d2076427815b10b6169c110834706920cfc47288a902861a24418881d10a60bec1d283bc91cb056c42d85a711ca1d245438801045a09624dec2b3137a1bec33382210e0a229416b813702b6216c1be83810916110442383e5176e212a4dec15b10b6169c4ec47c9963e) (ReplayFast.packedGroup 6 0x6140cc86f297fb2ff44464c39977e0f0c61582b301a60fdc61d8c3910d630f40fa85c30df6236c62089cc987b100455688369873034c1e18c3b056630e40fa85c30df6199c46d8c3f1006177c2338607015e11644f48c3c987f170c37d82b3187e310622c8c3d1867236c3338c32987f17942e186fb11b6199c4b8825b015e04d461ec401106d30ee5608866987327b45fe8a4093ab08ac2cd89d504b530de44382a1101530d66048239177209440c281990dee0a9435d4c33862627a4618c0af185927b624e85b9181208e45fd8251030a066417182e5007227b2617c7b507ee1efa560cac10dad193622c859712e218243268258985b16e412b825b033a15fc4b8860508b21564526413593d224e420f859b026930ae5df87f507ee1faa614c2511687163c5a148eb887223aa613c21f02820b5a283c507093a2502612c28716fd308e0a188d89843229446c4bb5827a2ed260fc02f0062095a60ec2a11019306e0c986ec9833113c1268c178b2a255a60ac95718272a2c2c985e318230c041df402980520c22607c8c504a6093411d801b03262572606c253118a093411c823b100e006c14e81930fa9302e126823916092c46129886110721bac0cc8193162129e611c8ad9009a064c53c4c09848e03044f74c078542200a602c5e512ae2a1c4934ba58bae14f40f249db848e27ba277c9db110a13bc420435f86be12e23d9c95708a210f43d944cf81ee2e92107c4d5099e059410747b38f66213a601c08b0299279e4578667034a13b45718bb3171e279a600c23917f6094424a8171096d2ffe5fa801a97fb266c2ca8b0897f708e446a401f915e199c15981a513122b8c5d985af045e08c40908563017618f4320801f0c2d2fe62a48017001e1ae25fbc7ed07d21f925fac19304a12fce14e880c97e304542fe837100c525ae12c825b016e172a07ac5b904a2064c0c186f3075a27bc052880d01ea0a844448603124e25aa5f7c2f1096d2fb6150880897d70bc40234ae38cce236c5714be980de0b42560c4ed05662b025f3c199030a1b125f2c2b3055e1f7a560c7050cc21bec46d88af0cce06944c48bb30b5e2e3c265823112e200bc1bd856305ba117c05d863d0c822c2c00fc633043e007a4f7c3ad13dd22b60d282d7115a1a0c115865d158209425f1cb2f00560ef25f0c04f009600d4127817f031e06e459740e781ce093c5ab803702fe2cec17083bc97bf234c4854bdd8c2617ec2fc82cd124d2f6e01a80e6860f003c1834af995f229825ecc29f0f312af62ef8abc97af0a9c3cd409584f208dc04a4bd587d61eda461c50711852f4e20083eb0b8621c441c84db09f2230c4374bd187660e94301807b077504d609a8296979f0fdc3cb4bc987c221ca138c2a70f41031e40682a1111102562de80c701ce039404a8270978b27c42fe4bc1889e2eee4f8895680f701ec3cb4bb7838a04dc371416b847e05aa5d8c17f031a006a5d7c17f031a1c025d6c2a7110d2a6e37d88db15351c2617287089333053c4cc46018af618042644bab8bbe2a72501c47d13fa280a591c20716452e860a7810c810b02140a6416b82d62e825d3c5e512ad05ae13a816b05292e9621e810e9747134c096810c974309d414a820703752e7e0c9801a97170a844034b8990ea1bac15281930fa52e0e09c81410c3d280e3cc8a810f15017602e811493db27b43098a028f6715143d94b4f8bca17e2588c7d3113a21ba586c6130e912bb62c985e70bd2286c2268aed077d25b6586896d00fd2c362dd81b7058a09d2039c073021d2c26309891095cf1784543c5490f65296e0bf818d0de52946127818d165d28de13d89be898f090c1d680cb098e0292301c5e10c05280e2f2820b0bf128062d588609063005441849f98b5620e24f7c0f30149275e22589a1801e00644d049c9894a13624dec3050779065e18281970985269e2ff85511465268e2d687f6927f16ac43a418b831624fa4d0c0170de90bfe17f83ad05c926660a9807e925312cc49483b6932316a42d687f2930316b42d587ec92f316b43b4496b822a017c50d461d87fe18721ccc4330731251600880090dbd24c61b385fe925702bc4d34927887a114450d48ff8a8a130a42bc509093a23d442b859c91d7112c42748578366215c59648cd85d22602461c49d05f625ac4c085450a96214a44fc10f0226049c048815e90bf0e945c1485b875a167242bc243124d0e6621f8399001e005c17188c090a7003c00b80190dd5213e00b800f0032006a425c50309f220f2180c30506020d44423c01700320b8241ac441134120c60da88ea90430bf41e0481d806e00ec1ed4801806e00e413547e98a4e0d423e7c86308921e5a3e4c5fb0a921e5621e870e8eeb0ba421283c08e8b0e9450183da80e701cc5cf474380e62e221ccc07307310036039800c8ddf01cc4c8400f80e6003a00bc073002d19f60398a50883301cc20c467580e624aa00cc07300310266039809884e301cc138464780e627222fbc0730bed1456039894480ff01cc03f415180e60542269c10d022a106c07f44c7883e0f62244c4390896286a1e5c9bb09650e0e2a585fc870317842f18a1a86ff0eac41043738aee0dca1bec4f509690dce29d84f514fd0d264d78445086a286c19fc5e1169d0b3e4cc873284db266425b41f78ff221a20e3c5e51555))) (q (ReplayFast.packedGroup 6 0x50c22e875b10560acc2f288d90cfe1a1c33386cb12ae236c2128489129a25c423d851f0bba096c12c80b90342171222ac47d16ea1e6220ac1690566031401f80d313122f4c38288a508aa2f0420a4455961a308c506441594060a7c1f5880482d303145df88930fe9031601f83a5018a10543df87c1054e1e141dd83bd089a10ec52784550f7605a42a0c2a10f5105a61d28c090472179c128817100561b144a181690f4a16742a085b90daa1ef222ac2a505421e945dc87a8882b031401f8bbf082a222415387a108aa3072277ca0907b11156604835c882b0e9406984ef1312115408082a7110e16e41dd83bd11da0d9c350841507aa0c4c464445581a6262415983a507760ef41b3884b0f46115423e879f0542105437d82a50f1630cc3c38bb913ab2f8c4e0484b909627641d280d313120acc37d866711b627544b08c3715462cbc53c83a5077610ec0c9805b04a203d420f8ba108d9275637d88db0cce0e941de82b3181208e41288be300562754551c939062630c24eac8870dbe0a944a187d890970e941dd843b077a26f418089d50b72207461a896114f206544cd8b5f10952586152896094f31f7415087c493ab034c4c48887054230d440544ef874a1fdc1dd8737054e0a8415287890fbe1f0c5b7800d181208e412881930699031601f80c50f7e0e941dd84390896293c4a9878509de1ef42dc84a317f60a7c3d444ef874a0ef417484ef0f76242c37e891d053e24b45e687a889df0e941de82fb08021eba062c03f177e0314277484b84760d32277c953074a1fd43d082b302860eec24484ef1102212c44285b909462fec456c29f1019212e3d08143166a1fd2323c07105a113be1d283bb091217841de89bd05f62bcc3f185b9110a13bc323899b0fb5191e10c88ac818b2efc01f83a501a629e4159898913aa2a8c32385c3109613e443f85b912720c4c1dd80c5118210e423646478286191a551ca790566034c4c489d5074a26f414f82a309020eec1de899b08721f6418085b90c0527564a9847d0f3e1bec2dc8bd10cce236c11c89d5157a1e2a53cc953074a1e241de82e914f21fc427c85c30dfa247454189c1180205c42dc892d0fe52a0e14f87de94f326f456c82a313361f0a512cbd50f7d28361f5879893130acc56086d713ce1bea464c401108522c63098b4e8d33141424e85b3041e295c2a28a708d2f05c451240df83ca068c302403f807e037c1438c2504a62314126804d04761b140c98aa28c87182430385dd03c918f614f804c825b04b407e45638442157454182d68ac3158c2b0857f131116be150804c8ac315742748a2d0ac6235c2d743e1910e16cc1f044d78bbe281c464860681bf00fc06f856109ae013422e8aef141a18f443882870c0223142e8823b0a162c4231ec45d009a2bbc50682b304421164070863d0cce19fc16b8137050e180412980e904762d0c01182e28c7b11745778a0d08b20acc4ea8601850e09322b1c66b0e3a19b431d81a509d218045164561807e037c26b804d0566177c30387230cde119c05788a504420b5c09b828701c9135e612803e89970acc2ae84d70c1111ce12380f316a6005a06fc03f177e037a1f0c287137d087e1508c250099037e143825314f2093204dc30d013502360d28a06807f00fc6174057962a096201fc4cb10d20f84265803f1102037c61582b310d21d6c41580d310e60fd442080570cfe199c046845908be30cc2b18884811b236c3338ae30c0e25c444285d50bbe096c40680af0269015e1598c22807f132c43483e101be2efc61582b3099621a40a18c230cfe236c33386850eb620ac42c80d310e60fd44208aad110a2b8c4c48bb308b6117c239857f0462181459380bb0ac218f432086430d462c2c3198057043e00fc04644cb81be30ac1598bbf0286034c1fb8899099607d42e1864798421c12265c3c3187a30ea06fc0df179e1e8206fc0df099621841f588688997037c44c8bc8885701bc03140df81be30ba07ac58f13a9037e61582b301a630e443480df1112175c21584cb0c8e273422c80f50b7203841aec2a1054a20343ed89c1001a0d72323c8890e361c344b185ee8997310c60e40df977e30ac1598c3910d2034c5fe80df08b203d42dc80e107ea21041898c3316860f5432c82510b2e164c1d581710992083c3ed84db0432184c44681c10bf20db40ce83b10aa913264b7835d83261bca07ac45f08b6116444088690eb620ac1598885034a138c24b83f50ac619a4336866b123a189c31d871d0c0213242658b270ac20c3407a84b5096e07041ae821f0d31158e24b84e3034a0f0c4c48bb3046202bc05d83d70c7a0c3458584cb11622fba07ac1711851037e44082b310d21d6c41588590786158c44283f510820c4c07a86690cd6247438e86070baa15ec2ef880d0472301409a824d04a21f6c06f814f09b614ec53f414f922a00ac19540f5862616e434b880d08ce02bc49c86470b36053c07a888c8d2f0c4c44082b310d220ac42c85e50472301409a824d0fb602bc06f821904b630b412b858304621c8c38d88a5123a0b5c09e814b0b9600745f784db1229158e2f582b3034a138c24b8ae316c61b3c1fa80330d2e1a6c33b8bef16162624336866b0c761c7426486070ac6177c5da88ad04320aa25f7c17917dd2ff65fe8c43981208e4620c251187f) (q (ReplayFast.packedGroup 6 0x69443e8bb910ee175c4e882d70d021c3429b85ee93a306f4253492593ca21ea1afc3f505661fbc1af8a3d10f518f6309833e87eb0fe417189d107f20b8c560827b0ed20a143b28a750f0627ac1fa8171076618f43b1822115b201341288595047a08ec49286f505ae0a7409b876708ea250c02d843d09a62684547898b8a9207f2492c0dd0efe19fc33388db08ce281c54080af033a1de44c589248c7b18f456ccbcd07e92b061fa817104a52af607b8a4e94631fdc13b87c093d70fd417189eb055e0134518827b05660fe43b44a31847228c253ac3f905c627441fa852182e20a844e0804c87eb0ecc0d283f505c614821fac3b313d60fe41fa8285181525664ac891b15ed0fd61718765034a27ac1718783181609ec3b4861112e60fd43b88a75140529a6152876694470eb406583d88a07011428181c493d70b8c1fc89d0834b29a44f581bf034a09b65cb8285154e288a0dfc2b3147a1fba0d2c9eb14d209b41718abd147a1fbc3dc821912e60ff41f3883b034a0b5c06a80d91582196406e81c510f213d45568876834b20ec33f86830cba2b0405780d7037e06740d2898b10f12b0646d8667176621e45758c2c870711441c14abd8f721f541e884a704f61fbc06e887912e60ff41f3883b15d6141c43b84f5157a0b5c06a80d9038a196433388db18592af633f86830cce236c32e8c2d01ae0712020c1c1038a28640d0804094d327ac1af887a94a30a740264a2589562864509857f0585271e5cb8285138e09340c68187047a1aea06fc4ab01bd284e5858a18941b08dc504c277049928162f28bdc924f08dc13b8932867f26bc19f892693df08e44f78a5b04a119ee2ef85db0bba0aa433d86a286ff10f41bf49eb87f209b2263c8cf113d0e6e2de84c6853315ec303426d93d60b8c3bd897307ea16d43b88b21140a09b417485b516421d9451e876901ba1dfc285831306560c9404b839b05320144011890e84db16d459087650efa13d41108a3d0ed203743bf850b062609b4128859904762bfa136c14f041e00f424a826d038928163b28a6904f61da45568a0381ba1dfa4f6c28515bd27ae17189d18ef60fdc3c049bf8bca17ea4d5c40310c5251e28b8946822310f408849898bca250c07b89a092871144498c5510bf923462dd81b311a1247e1fc887a86bf0b8c4f2435b86b60d7a48ac40513ca1dda481c2ab05a62b9247fc1710971172617d85c912fd23b617d89b30b9317241de42e385c6232401f48d98aba22bc46d89aa91930a0c4628bb104a522c60ce898c9133127c47f4893853e1e6a17bc3a705ed0b8e01f82e30506212e6058253118a246c0c686f681cf2f8407383a91095214e1418be101cd212e127818f14a10b8e01f82e3103b0a0c129824d030e166c11c89b714211ece2a488b08e7b0b3453b40a38512028a375c289172e2a9c46286ea8c170a0c26bc18704a50b8e01f82e30b891176279853b071a284a171c4d7007e0a244628b97154e0b8c22e89c7009e145c0c7891488bb0a244628b97154e271c35c8171030e063c35d845d0d99135e01f85c5007e0a0c1fb84d68b8b0a0c2b0c8c5175e094a28fc28309af231452d825289970a0c49e44ab86f60de4304445d8a76087448f867088a70a0c5bf40a384a623140bf818d0dd900fe5df803f0fde1ee4051887d08a621ec143845d01ba21e2229c7b90bae0acc3a7884d01a6088427f89d90df61c1446d88a50cc2273430282d70236157c15382a1029a201c30581eb95862702051c03f03d6028c01f84530faa2eec57388ea88a700fc05184178c260a8c14e879b0e92201a051c03f03d6028a06ec2b301b90f4648c88c5173e094a0f5c287181903762b084ca814700fc1e880a310fa0a9c3cd82a50faa1d4460782a1100e08e400689c10326006c07980a501ba054e086810f00be07ac39e8452814721f4153879b054a1f543a8859b0b2609440c981830036028c1508417100e054c28a43d1807e034c426881f0e9e2efc3f787b910f6218c00f887907a212ac502889910f6170c37d88db0cce0acc55189ea895721ec44c849d0956135c28f87d51576178c2f0854d0986213c30989308a3f135c58487d487a300fc2c9859b01a6213440f874f177e1fbc3dc887b003e21e428f8877140a170c37d8705114a198444c859b05660eb41e885c50faa25bc5ff45c5843205dc5db82d687a3236c33380af07a230b228fc99b0faa0a8c3d9879a89af0a8c14e879b13da201a00fc2b309da1b5c37d870513ce198400f44558b6a25441de82fb062e2c7c1ed813313610f865f18252818b2cac303403f87c200fc3e0821f01890f86062803f177e147c1598455043e0f8222ec5b3137d0f8643a83e108ba30940d284d70099147e10f87f6807f031401f8c25009a147c2e2829f050e1b2e4b78253118a064c36d45c5853e0a743c3451f936e166c300412d852a04b414d4455818a00fc20ac5b5074a207414383bd04a62314126802b04760b820b4c66715c627445d940c5807e2efc0628169082a2224122c271054a1f6c60e82391382091412681930de60ea407983bb1206113421d80dd15da11ca20ac89305660fac43a84150bae0a9c22a441590ea0a9415087d3100a27040c18b8907520eec226843b10a6179c2394169818a28940b480c5007e10544398bc10f420a7c4068bc10f42) (ReplayFast.packedGroup 6 0xbc3e084f50d2e0dec25e842d0fee034c110885d105e1d7c1d98137027e04ec0a280410cd219b433586ad0c4e1c7456580d902e62f3402681630bbe0af4212862f014e185c1d18201095e0eda06cc4f5044203640e240418082013406ac0d508cd010627a885d105e1d7c1468bcd0082196432d88db123a1a9c29c853b0cf60aa43028a1d0cf11a9e27a837d0972160c1788a1880832b2c02045238d0a192c11084f5152a1a0c32e8acb0cfe199c42e882f0ebe0ff442185230a7218042bf85dd04b6096434f80b1033e186a300c67f11b6181c22c8c3307ce21d2291c4f50d0a192c33f88db0cce15b42ac83e710ea2a8c2cb8b98897b0acc3fb842d84f60a04291437b805e1e0c0a9802f050e3094026829f118a1e8c3008a8f04a608ec01186f6805f00bc0a982a70f0a0a9415087a5009a08e44e08aef04d9087e0b8826d096a12e404e849b05e224ba017c5d70d2e0884017837506f62a9446f871f09b613d43258851054a15bc24e87cd0a66065425f402f843e0a9c1108697098a10b415282a1009a28f40178505093a08e43538533097a29c44b28171032a00ac35d87870f1e03cc38982d7026e0434087836f04aa018c2f3807100de253a389c6830e26197439946a78a0a16cc3538bb90a021f2c55683e70fa51c4e24e85050bae16cc33f866711b618142ac84d1033a2ee43e187cb04ae2ab405a87d28d4f12742eb822102a611c415885590ab6157c268819d0d4e0b5c09d81450e2614f42f7842717722b32389c7150cc22baa353c5d70562157c2ad867f0d021a0c342866711b61c3432e864b139a14f42f781c30ae6109c0168043008a267c1c981210d4e095c3f086948cc70ac416b855f027605143898ba5084e17ba017c2a702a60b6429b802e85b308e43ce87d7001a27040c98aef0d9900be2eb82a7044213d4158855b0abe198c389853d0bde1094213873105ae04dc09d81450f260b645d2802f005a00c4055873485b300344e0810f032603cc16c473189ea19fc3408667123a0b7c12f8c1f0e69097e11084f50d0a192c2b98681123a2b14341865d0bae0ac42af87130bde109c29e855b02a611c41fe86a30d2a1a7c32b86a704be2b241c9471389ea088438a8711114a198436982d7158a04ec0a280d9038600c40358655035a1abe31482df85b60b7c259466389ea08843e187c70e6218a429e85ef084e1a7c351825f05ae04ec0a2862284bf13d433f86810cce247412f8ac50c3602c4118825a8c531c2c38a8667114a198416b8acb02760514509862e885b0a9c0a982ab055e0acc02682a5085a1e243e1823916da00344e081930dda2bb433a805f167d10b615786630099036e27a87150e2210b431486d3033a2b1413a81ad015e194432a80a700d6010c06d442d89ea1c5438887130cc21abc369864b1596070c56285730086267c317842d05de029c30b83a3076d198e11f8a34843f054c10f84988a4b03cc576810e8117175c2f782210562157c38587150e26236c45286610c960b5c2b981190116053401680310385126615282a1054e1d9c3b1804d047200344e0819315de1bd20e8c2b5056e18bc33182af044229ec0f28a9509321b943738525123a074234bcae70d2e1f0444380dd04f61fda575c0d903851a5e5738aeb0f7a175c13d87a7056628b438d891d054a1e94150804d0472266c4e0876f0d2e1eea577c01115dd2bae5758ae6956b07f40fd81d50451267e0218045133d0ed62b686e7123a1c3425983b50bdd237e55288df15692bae0a9827b15d60a9c3cf82a505421f640268239128b00344a289c103261b7c577c0f315da2cfc087805f00b214542f4847295db10dc223847388e6179c00b4aeb8442037427482a50f860a8402689c102e206545c887f095cf28f460587c1110e2b9606e87f695c730945824adf854a1f6256cc447022927964f287dc9583302c3c140c9819203bc0524a8f82aa03a20a7c04f0a1e0c4c0a782528b0316041db4a75918a09b2530cb030b1e132a528ca610b1e2d5c1d9831914a2145c5ac4a61868e2c844214a538ba614ec5d486e68ba708742e944218bca2fec09684210535134e48688c509a52946462891b0d7128a60bf86f693d728a437d45af89c616ba4f2ca61118a2d924cec99d0f0527460a9899d8b6e0d1a4c5c7c10d8a17940b38294924b2dfc3b545af82ee14ec529459594b61efa290c785031a1b6a269c18f17cd0fd62dd899c86bf0e5c03f426d84da061c0bf818d0d7509b63d2819303061b120a9c3f505c6054c3dc826d12490836151879a834b0514317415385c60fd449283f502a606940bb887702e229843f781bd054a21f406e88790b6629c4282849d0a8a152c4278a510bc608e45fd820b08421344574829b041a2f1a0d2c3f5034a21f43ea83b302a605c453087ef06be0b8c3bd81bd12de2704128804d0456165411e85df1126250c00d84a700b6134c09b82d70cfe199c46d86450c0e21b407ac45901e9134e43e81bd08ea134c21e8a8f1316213a0d2c52102a70ecc1fa81a510fa16bc1fa83b3034a21f4152815292cb06144b2415387660fd411c82e3034a21f45eb87d5001a09440c9801b0ea210940a9475181e6227c59f80a500be164c1d7847282a70ecc1fa8751034a21f45eb87d5001a08e41288193003603cc0a9813707ea1f541fa835f0766))))) (q (q (q (ReplayFast.packedGroup 6 0x286c212805f167e0d72045c04d005e054c04587bf0eca1ef40e8825d87ca0fec3db87af012a2ab20e8c7bb0ede13c445082a505420a9c21287a50f521e145b58155001a045402d86c48117175c026802f0c1e054c2388221011607444ec84ff0df61c1438188df11b62294330864b054e0a9412e86050c0e0b5c2af8459026e046404283b5038a05c429982a104fe2b5c128823907c70fec3fe427f81b2202a12ec2a5054e0abc159825d08590216016808483a300bc15282a10999022e026808b0542175c4ec86fd0e1a14f415282a70e06192c48e87050cc2229437d88db044213fc46f802f0c1e054c0e8860705ae116409b83b50a6e09fa1dac8a10ae6109424741d184420ed454a81d0876b21fc3be862d05bf08dc2dd827914be05c448141d1856a0acc11085d70a6e228416f8ac50ae6109c3518657035a070c016808903a1022e017815308e2216444089630f0213d415282a1054e1f6c40687a1177e055400687f50566022c2128b6b022a016c379404d805e01341f183b509c300bc15282a107fe13365e187da87c700bc1f187c111121e0c06e86d70fee1bec13c88db14722dfc40743e3809a175c01783e3099a1efc3d384d789ca0acc4f58b60899b00bc0a980dd09d21fd415285c30df6236c51c82a7085b1f7c1b7c36f0f110f8e152825d846e302c13c899b0ecd0136026825d005e0ed61ff888884bb13145c38153054a0a84153827f005e0974187c3ff0f7d09fe16c880884bb14dc24b855d0bae08841da404d809a097457287c084bb13145c3802f04fe175c2ae825d05a6088430287bf0c4a1c7212ec5370aba09742b682b30dd218943fa427f91021eec3a9882310a2007c3f8404d898a2e1c017804d1112220c3c185c3046e09e437d88af11ba06741f288750b7a263a026c02f098a2e1c2ae827f0eca0884026427f84f2302a026c7810efa170c29b8b92805f00bc026815304fe183447d427f805e0134289827f051316d44e1427f805e013414483e704fd0a261428a61158109fe43a80a3850a063c583404d809a054c26b860d005e0a1447b828910de0f8c41e404d82a6135c017804d0146183414285cd051220fa051c153005e0ff430685cd17961dfa026c4d70146054c306802f009a0a1447b404d805e054c13f83fd061e0e7c24b828505121f94159855d09ba13342bf85df0c8a01343368b1d0859133615985870c0a08ac38f8933085b192c2e987ca861f19f441c42898a2e242213fc02f04fe2742051c15309ae1834017828511ee054c01784d70cfa17ac328828902a600bc216860d09c20c3c05182b3099a23642ea86cf0bf214cc4cb467d8a2e0a144844289898a1dc41448a508147028c3b446518dd61de2216c60d128e22dc3b8855d124e10b43b3409b8cce236404d825a8b171a5432881aa834b04ec0d244d7805e0a142c584d7160a220a26bc02f050a135c33e87ff110d19f635a802e89af0134142855d1472137438f864b0ba62c1426b87dc8b170a145b382a5154e2562273c28516fd12f615387dc885b139c529402f885a054c01784bd076618342c587650cfa01341578307148e2d7453287bd0f6e1e9c51c822d15e119f62f28ad50bf20db421a8545149d162e306828715f60c1a25ec42d02a600bc30684bd009a0a7c14e87850f4a11245ce8617083a2b42266ca2d11ae133225ec5e5097a162c2fc85fb06da10d4335458b8bca2d3c30b85490bf610d4527442d82a600bc306842d0cfa1af44c985110b16250428d8b9d142119f601781530c1a10b45238b8707ba01342ef82af053e0a7421b8449173a17fc2f085e30a66088458b87d90c2e19f43a180170dbd19e62db827b068d0f7630685e5097a17ec2fc836d086a08e43358549002e0f74096466b8aaa14ac11c812d001600545a6462187660c1e30683070a360134508829d08922e7454585ff0bc617de2a582548a37179425e851a860f15340ca8617122217dc26185e10bc60c1a216c153005e18342168621009a0a7c14e87910f9611245ce86170cfa17fc20e85e30e86005c35c46218bca12f42fd85f906da1e4421a82a30f961d0c5fc44379422185c31085fb086e17e2310c5e10bc622a230bc4450aa217fa20dc2ab17ca179411c8ae9052a17ec2fc836d083614ac53b460189361882216c3fd0859148e21a89a0886f152421a88a8885b054c017860d085a10dc47e84af0c1a2cdc2c48b9d1222146e2fc85fb06da151421a88a905460952257ca030ed110de0a9802f0c1a10dc25785b3166d12f622489be895f146c1438908886f054c30684370ed60a7c14e87630ece11244d38b9c886f18342f285f90bf60db45ce84350ec6268415185490ecd10b60a9802f0c1a17ac45b827b133908063c287a513820804136436f8e6e08e41b785e901ee10dc08781570a290e8e0c989c086f719bc0578bb286df1e243e1800d1382064c376820195da05ce59f805f08e5036611c879f128a1f62053c13b159d01060b08ac6805f0ecc0a98697005e0dec25e842d0082029c33f866711061fdc1fe8843155a180435b8874814f220c06987c104420b5c09b813f0f46029c4b081630fba10dc22381950d42151c53840a78f46220c4e081950332061437b80f3021a043c1b780630e7201c40378706808300bc34b87c106f612f421687f70442010429182d68083) (q (ReplayFast.packedGroup 6 0x192c55783b684bf00bc0a987811772220427a813901161fd406e888510b220ac3ad847103662e0c31181790d3a1b1c33486ad123a097c28482ed874211841db82ed0811142606f839f86220bbc1cf83b682f320ac3ad81790c0e190c2bd857d05de14e4494417990b220ac3ad847108b205e423088730b720384270c4c9138105e631186c70c5e037c18882ef0a720e7c1db86b1114e2a7c25981790b0613821e6c7a517721eea10fc453043d0d7611c8283084e256210fc4ab043a088410b82250f4e1cb43d587a50c5e2ee43dd829309e21bf448e89c102e2087c54f85690bba181216ac6670aba0f3451641d1856a1d920c8c7bf0a3e1e020c5c5090315022e5df81530366013401783b30f02064416a8763089207442e184e509e2022c16941d18ed617ac38288a506ba0a740e8435d8eca058c110857885ab06440f4c29f0ed506460178781009a054c0f4876308920b5426d84e509e20b4c0c8835d0efa0b14545856685ab01340f481b306a60b5216fc4f505bd0ec625183b0805b0dd4016451b8a6e2dda06ec5a901b909062dd82408a2f143c47742df8bae0b7a04dc5a9013513862d8896a87630d3c1d844d38b5a30ca266c5ab13cd12462d488f8805b00b44cf442184721082247c23f12d911e61ba8c0288d7244c28d44578b522362073c28301cd10b62dd88568483090441842438b461b52064c2430191109e1418b5687eb10f44aa43b58b7a288a1b5c47112290d7e22088ea80fb0ecc03e421186360842014c36b0051081e1038bc686a709dc5bf42d5847e1794017815308e21e043b18765089208842e186fb0e0a1bf438188db114a247432582d70ec61dcc3b687250bd617f4299856d0ae615742af8c030efe04642dd82df07ca1df43bc83831516127456989a083d308fc01781e905460b545de81d085ab08fc5de82d2831712740c542d38f020ade27f876483d301340d981e9052f08fc5de425f8c0e190c2bd85390aad07a60f48765054607420f4c02f0f02170c381864b0e0a2294080823f0bca054c11082a305ae1d9c09b83e50ef216f40f4843504be15240ed8b4f025a11fc51141e98bfa14cc2a885490ae626841c281df88d2122a0d9c04d02a60aac15782b305aa06cc3ef81c384721e243b48b6d02aa11242f281c30bfa2de408a82cd148906ce0d982af056d06ce14b81e903bd064611f85e50ec61dfc1ae877d08922c6c0d985bb041606440e94297855e0a5c15bcbbf0ed50a5e16a81df055601340a9823f06be170c38286fd0e06198448e864b05a60aac11f82b7177e179414b84710ec61d942248b6d0bfa14cc1668573131226843b383530a961df40bb81c1038a19c4044892086bf179427f84f10f0a1eec224829707062a2c55e42d5809a0b541af41b18e6e054c2e183e509b613f444788970fda06c43f2435f85660abc3ef82ab02a6070c15187c28387179411c829515d2186412881db0bca1cdc0c981ed0dda1cac2fe8445002d00c601680310e5a088427f81c285ab04040ef82d503d2249c50841e9855e0aac0f4835e84fb15b42b88359072507a611f827d07ea06f4269890d16ae246c0f488c50d9a05c436f853b0da90d7e13b892485ab0abc16a876b046e09e415187c51232092c462847885ab01345df823f0bca0aac0178153052a0a8c3b389f304be17f40f68ab684bf111429141df805e1e0415981dd977e1fd202ec1dd03be1bcc02e8a1a809b00bc16a888907fe01320d8c04f131a0c4c19681b108d60d7a026c04d05aa1e0c017888902a60a0c1da87a307f6097c42143b585460ed21e6c60911b215fc2ee825b079a0c421dac60b0fb90d8e141825286bb1dfc468877c85ab0b541ff835c828b051411282d686bb3074152802f0fb617b4026430f801a1d745b68295163607540ed86f302a2286c02d8ad885ab013416a828318150b5616a82a10ed50b5602682a5056b17b43b3425f809e2a3a0f4ca7514bd0746493876681170fec3bf89fb13ba1dc2026c02f011622241ff804c81b707a40e2404d805e022c44487c109fe170c3828661114a1bec3338221009a221c42e860f02a611c43c180db05ae097c44181d10afe177c4078239056a2efc12887f702e2096412d81c50342045c04242b584720a8c3ee83e507f6297443a884304f22ab20e8c02f111213fc2e18705114a088416b87030c96198437d88db10ba1d7c0a984710c0a181c08c855f03a2300c0428573038a14cc0b88ad70569097e017888909fe170c11087030c961bf448e885d105e1d7c12f857d0bba0b5416fc2df0a7214ec33d42df8af629fc2b984b306aa19ea16ac4ff0b861c0c3258221152a1c1445282d70dfa1ab437d88db02a611c40828107184e04e41db83e505de1a54554864284bf00bc44484ff0b861c14452822105ae1e0c33086fb11b621740a984710c0a181c08c855f08b2074404281c502e2094c13c87f704be0ad61fd884284bf30cc30a41d188b204dc42e875f08e20ecc0808c2707ca188c3638311091a1244205836308ad036e017888909fe170c3828661110e0acc16f87f68117022c06d802f061d036e045804d09c20ffc11085d7005e054c238882b0eb62164440896309ea036c12f866281b7175c15387a1110a21643ad882b04420aac15782b3056a0adc40687f5054a0b5411c85bb16da1f6c06d89f30bde) (ReplayFast.packedGroup 6 0xb5c04485330bfa16442c480a0813f0a743b587a905062314598825281071d8c3c58785053a182c3c34005809a027c0a9808301160184229844902aa17ac11c800516d6045412880271315027e00080610f0a020c11c8283084e231448d86da8107020c0a9802f009a000403081910ec6112404f868311a6170c14983fb13f6136c272877d0ee21dfc5458313093a16e452b409f80c21d9404f82b48007236c27887730e4a01ac31186330caa1b1c32082d50356000c1f280ba81431c9423c85710ab2134428783fb0ee1027e02680010ec6054c22480610e4a020c01781b303221794238821d05ae08e42fe85330416027c4bd86fb0e06192c2b688db0abe022204fc4db09ca13c427e877f0efa1dc424e89a905d902264bd86fb0e06199c32580a908f215ca030c00102a611c40d9804d037a088404480ad01ba038427f897b0df61c143818667040a236c08e88a50cc2192c60f84ab05ae02a423c814d010a02842b88573010207140b085590a6605c40308449121d018660f878d0f3e1e1c3c58437045a177c2338607121e11142f984351152128c29881cf03ae0a3c1148411013e07f4076801d00c103860448001009a00bc0a987810f42055422480da81bf07bc109807e81b719cc44640ad81120884000808b02a611c40d9804d005e1e243fa87350fce00c43ef844909fe1bec38287030bbe236c45286610c96181c15e82d7023611e40428573038a14cc0b8890e81130884000808b02a611c40d9804d005e020c04484ff12f61bec382866711b60474452866109560b5c054808503d502a608b81190afe096a050c479010a036c2b940898f021e8402ec44902aa179411c8b6b000a0a542fe84cf04a20c3c02e8167145d020e02680010116054c3c4876902aa11240e180058bca08e42fe811504a2043c01381f301e2191c5f840018002001402040478ed61ea440288090ffa202c0e58aa30a2e00e40414041853e0a8c3b587a90c161f12002c04700820004045804d02a611c40d9822109fe03744bd86fb0e0a199c46d811d114a307c2558c2705ae0a7c5058105020e04e45c1880b0c5618fc32980051012141c1f140478002022c5414041915a0006026802f00021a0c469804107ca011c2e14083835e0bfa023c4f109ca13fc26d83fb0bca08e402389fb05a61dc43bf877d031e127456b820b1351011e1fd83b3008e020c265825c81071eec437883d0506053a023c7bd09962242018c5c309fe022c0184041805e1e0404587f500021a1432586830cba1a04324867f11b6199c0d9804d02a608e40c8822101ba221415187db17720d2444084f5023a010409c804701be21cc2dc80e0808300bc0a9804d1772220427a8349044208e441584ab0bca010405480ad04a205c426481c1038a172c01e8089010215cc08f8533014217f424280e2808300bc0a9804d1772220427a80dd110a08842f280410102050408f80eb0106042421285fd0aa2152450d80fb09c1020e04181ea823f08e43ae85e515d20a6c28a81d500fe094409881710dc6071208ec8db0cce157c0d0805681c309440b884c9038a0304070803d0906038a020c4f510561d6c0208178820716e424e885b187d037e23280b90245011e46d8667023e04744b8825a808310a421780de80631da40d887a68003013401782a30206000438e88d30b8613fc27284f102fa1dfc3be876703160b4a000c103011606cc0e8803105ae050400040318546085c110821f02fa25ec37d86fd0cce247402382390062094429c82ef11fd00c61ae87a70f5600c430386090af615a45e684b4806312ac231812104b6095c2bf822f0c0a28b42ad858a8003074408182a30116054c23881b305ae04140838139000205f44bd83e500821bf4381855f0d5a192c018417d89e2011a020c041008f0d741e6404192f61c0c32586fd07ca114c48e86ad073e12ac3d3872d0f5618bc31186430d8e1aac0d14001827206cc0a9847109fe25ec1f286fd0e061ab432580310abe0002018c4ab0c1218142b685710afa176c2ee8359076e0c4416d833c800306f427f897b0e0a198401887030c961bec33383e5027206cc255808b009a17ac0a98471170601ac311862b0c7e193c32986e10d8e1aac204800500820bc44b8825904b6067c05d83fb0002011c0be81c485e30c44199833b07f6150c55940418472266c3f840058956188c35586c70c5e13fc4bd87030c961bf448e86ad0df6199c1f2839f0082068c4b8864304b6001405d41a3923a1ab41cf831106720e842ee83fb076e0e4c1788573161612b431a404189fe25ec37e891d0d5a0e7c25587050cc21f840d180df145a0e841fd804117d60eda204c1bd09fe25ec382866100621bf448e86ad0df60f940d984ab01161f1c3e987c3003e1f642048643073e0fec3eb8aad0f9510263e9845909a60fec3e542ed87ca1de20e8c2a303a2022c01781bd04bf0a2c5bf41038546022c0a98471036600bc3fa875b105621643ed81910442309c16b8103020a041c5dc888109ea097c391871b0e421c7c33786610d5a24743258a95073e0bb40d0855f04b207042b6858509620eda176c13917061a7417681a311e20e84209439f85de14e42c042ed85da188c363839f11e1097e0178bb9110213d4110808b0fea06cc12f81a10abe18142bf857d04b219a433686ad0c4e))) (q (ReplayFast.packedGroup 6 0x27ba04fc4491382273c52d409b915a000409f80330112011c03087f50b5a0acc02487bf01760b5c33f866711b60ff4420850f00ab134c55184590b2e290c304403381120f0c02380610fea16b40a982b3000201243df885910561d6c018888500aa1e84224809f07fa026c4068a390e461c7c452866f0c76051444684670572281c0c38b5f034e06a44d28623003a1a6c379803301662524440409b8f4211242ae82b30bca02b42fe821d1376026c391871f114a192c16b856d0ade04dc26e83850162220204dc55d056628b4304857f08b20dfc39d888109ba174c04d86e48167061c545854d07ea074c0e486ee8163077c39d4055915a000409f804700c222143fa82b300921efc02a8723114a032a02ac001027e157404483c3008e01843fa85ad02a611c415980490f7e2164415875b145a18242bf85db0bba033412d8259016602c406b81a703520c4436086bf0d86186c34a863300aa0e2c11281450c621a1a066c6670cfe032e16b80bb843a02b62f687da8113011c0308088813f23142ca8252810716b433388db162a1912030c049005e167c2d689910f4e14344e14047808e08dc0248a090f7d012600083ff009101365bf8be480930124000804d02a616b452c404d80920004018804d0b5a26444c087f51672142c5c6404d8092000411081bd006217ac06983b3005e1fd414582b301ba221404188730b7201343d0844916fe203423a85df026e0b5c33f866711b6281c3038605033a02ea026c02f01ba22142dc82b30002088409f82d70cfe199c46d83fd10820c4c269864d154501260008047009a168448f8047009a16842d488851522000401885eb01a60ecc024880d00c2112423a888b046e0d2424183b50115018602685a1000200c40238a910b52221451d80498eba08dc1d985e50091013600083ff009a054c0238001044200c42f580d307661d7403085bb013e20342ef8089015a1e842248475026e054416b81b70cfe236c3038605017711642ac80bb07fa210205dc313149902b6456809f80c2011c3ae8153046e00c400083b30bca02b4024c0cb058e0b1403f809f0f4211240a885fd017614cc10580cd0092210407080df110103860bb8a48809316ec3ae839706262bd4245898509b20ec42cb84a505ce286c49c82f900920f4a066c26116fd027e16285e50b7604041fe884106262bd44c2812d013e17e42fe844508fe286c4f484a30a5a09a204fc5e5041614ac50d8551163227240f14061809a054c0238001044200c42f580d307662214030880d14721c8c14f88a50f420b5c224813708e9018602388850eba01340a980310002179405683c300c20b1c162807f013e03343d084490bfa037e39d846906fd033611b813f0ac611641da8c40813f0204018875d08e2088444085af0fb6027c3d0844902a208d204fc4e90aba0004110813f07fa0b5c33f868508ae192c019832904f901860188047046e0884030809e81771e8411a87da809b0004157804d07fe2032026c04d0556054c0238001006202ec1ff80cb8bca08dc065810304a1032e3ae82370bca0a5457485bb037a034c44080cb0f422c6c2248b6d0bfa14cc166820b1436250c1b283690fb62c640bb8a4910820c4c26c8327094a0b9c0118ab6819716ec08083fd10820c4c57a898501fa033409789e8817700041ff80ad808e0226439808387ce0002026c2af009a020c406404d8556054c02382370002022402640a1801e0064558404d80620aac0268047000208841ff809f8bca06f42de816b019608dc44288810b5e1f6c045c4c904a10136155823702a6011c000804d01130ffc030408387fe0002030c0310bca01843d080830bfa111421a82a3143627cc3ed40838a9a0a8c3ed40618bca11245b683831516286a026c2ab037a00c411b85e5052a2c8c00080d315d204ac13a8047076601344c38884809b00c41558153008e000411083ff046e179414a8ae9110216bc3ed89f3138213240f680fb0bfa111450d4047800200c401785a90b6e09ec023834705020ff453140478b6e0d1c5364031806201342d685a10fee3074000804d0b5a00c43fb82a707f20a941b787ee806301342d08a3d1112307451e804d0b42222415387a115220a943ed84e1000b032c4ed4001808e001400085a10b5a167c01889910fea0a1c1a387ff14de0a043f787a70fe21f9444e87c304a624644628c1a808f001400085a10b5a077400280010b5a0a1c0188ae30fed00c65df8005800216b43b485a1147a1e02001c2a313c900060d9808b00c20014000867f0d06199c46d88d300060f942e1803105260fec2728089013e011c14e8082813f0fec3b589fb0efa1dc43bf88b1140d022605087b6800700bc0c84001800a018404f80030002020e4098283047a09b41294001805e01340d981530116000403080050322020c001815508920b2c3d380890df60f942e1829307f61edc27280a18f761ebc55687bc81131ea42ef822d013e1e943978667040a236c5038605033a156408a810f12de272c02d80eb0d8a0a3c5af80ef039e037a001c04d00c20014017809f0f021d943b3800309ca13c43bf818b0ef9000e002876b01161da40178781009a06cc030815308e20004041809f0ece1d94392844912f61bec381866711b6192c5038467057a28e40ce82bf0efe062c3be8003044a) (q (ReplayFast.packedGroup 6 0x1ebc1f887b6819b040c306846a818f031c02e802501f62034066812f0f5e20e4110818b10761c5c540418b820a05f614f8790825f04bc081416d845a19120a8c44f16520942097c0cd01de04165ce859311cd03be1f88bd8819b03bc066810281df27e40178836819b183423880fb0bd6034c077802f0f6a21945c28221053e1e5c3e78b9d08ea17fc2f085e3026e1c3c16b8551019a1f4207dc5e501f62ccc08140fb947a2604017886107e220da063c02500ba0abc40680d3018e0acc1558a3d15d203ec39b88cf0c1a107c0198811074a1faa07dc2b3147a106a063c2b3147a106c3068bf7037d028e2f387e280bb017401280a310f6100c42040a380ba031c02e80a311120a9405640a380ba009405180d304bd028e02e806191120a943ed823f0eba0a9c05187a1058a09440a88060814708fc15282a70fb61e844f98b6d14362704223805f167e132202ec0250146041407d805d0a260a24051812e80bb028c019886b01f600943e08a3d0fee05b41d285b501ba221c24e88fd00ba239c332880c80bb08e402e416d96d2210a051c0a302da03ec0128c1d02060e942da8a8d062e127411c859d0bce17a418083bc8207040c41d810307da20e20bac3a5163e295457e405d874a16742f3805d08fe0e62051c0fb014630740b680fb02ea0a94153836f02fa036406e817882fb16cc282849d17721e1c473831d074a0c54107417997721e920bac0fb054a09ec57c416d81f605ae60e816180660a945dc87d082830a943e8410980661ed2082c16d108503ee07d802501a604140a0816102120c5c0b587c1050a1ffa0b5c02501f6050408281610fee268c421816b02db100c43e416b9086009415983a50ec2239c3d18221027e0b5c33f86830cba1ccc0b880c513822032062c8db0cce177c062846682c30e9408b88e700071e8c13d8002829f2d943ee4141820a04be4218b6900490416150880d01f600940828123874a2752082c2a7054a034c08281218242048c1f6812b847209444af800d0326035c00d412387da1e6a090c2390fa61e64006825101ae2e22082c2a7054a047c1f882390e821f2c3c8800d04a20414473411f84721f4c3cc800d04a2239c1d48b8882372d0423641178b6e28da084c5b50e8904161d4819305c9040e20183f110d903ee07d8109020a03ee07d8025006620dc43588650f6a040c431838d042214dc1108a150e6503ee07d8105021316a414287ff020f00cc4334105805e21ac14282a50fa2061c58340fb804a03ec019810382e221ac15080fd9382200a07dc47101f615dc019883710d621943da8537059e0df207dc02f108a205c41b886b10ca1ed410885d70a6e1ccc32c865b11b624743868a99151217bc17582a70862103451e89cd05661faa077c033140103ae18283c081cf00ac17040db806621a204dc0dd0fed01762c985e70bd23042025c58d077500960198025009621a43c082790fea16b417182451112110445f83bb0b36022c3ed82a30f42055402e80da80970a1c3bb804b050e026c3c182850eca09ec4bc84af0b661a6424e88fd0076172418a83a512a217cc2fa859d049229c2025c2870efa026c3c182850eca09ec4bc84af05ee012c3b1844f077627c41e089370b360ea42fe825106d200ac4d086f50612032e293816503e1012e143809b0f06032c3bd82f704f625e41428765095e16cc11087690566050c16b80e70ece25bc02583bb08962684301823903d1012e2cd83a900960942073c681123a13d40bb853b01ce18dc25c40e78d0a192c341865d09ea08840bb80cd0ba607043b8855901c306740f840cb850e026c3c1860d088217ec2ff85930f5a28ca04dc27b050e0a143b2809b019602cc3be40df854e1d8a065c2a5054e1d9c065876281af1d4422680d5887611ca065c96f0ef6175c2f58979044213d429b84af0c220a84523876b0ee208e44e0838d032615cc37a86e7117a1d42059c2a1054a1dac5dc876681370a1c24c404b83261bd2012c033004a21a46058889013e2dfc51d40258136256c05980251816012c17185ad13220a443d3404b81961d843e08b3d00962c0c0c78b5080970eec02580e9090a2cdc4a5858f01cd012e027804b165d009604d80b312b606f46058025007e10544c0402581961fdc06e88870b6629bc14085cf004a0932066c53b02ee1a043418685123a197432584b9038a0c7c2b940cb868e163447140258b360eec1de8b2f090a009407440b38066026c4ad80b3017717143da40b38fd616b41718c0b10d60d1c2d980dd10cd02c606e87ea8137256c01987770f02026c4f687648137302c3c1809b0efe16cc53785d1068e142c3bd877107d21de41d283e0813f113c1dd859b0499026e4bc84c5095d02260c68a2880c31494264404982ea126c25a403380020ffc01940478a5e05b42544033809200c400080d3008e01843fa87bf0b5a054c04480330b72026c3d08449013e08743ed8349016217c42a48551143611a4059409f8002034c018804700c201243df87f50b5a054c044809b013e203415980bb0e46229433780d505ad02ee00080d30062011c03080490f7e1fd42d68153011200cc04d87a1013e20342ef84490b720acc303845917e61f6c1a480b10be215242a88a1b01670eac21188cf07b102c60c3890e813f1e843ae82390bca027c0ab8515119e) (ReplayFast.packedGroup 6 0x114017802d0006009451e898100a2008c02a805f01060fb446183ed0442231c342864b0d06197433f811d11b6199c343886f0e96206c110814909ea2b2c51280810086051c4bb81231156014c29987d302e207ec0fe82030451020e01283ed0fd9017e0128045005e28f4016805100460154001898110da129c3f7805f05ae04dc53e844f02a224dc1dd811505ee0f044f883a9004e0bd42fe801b0196213a02fc0b5109a207c3a7867f0156199c041887704ae156424e80e080ab00bc0168003008a009415582b3037e2f944518239052a081c02a8b7d094614b40f84055847224dc5a2820b03e101463dc83ed0f6d008e01280d3008a00bc18c8023147a2604016800300aa113c04f815105ee0f044f8824905ea17f4026814900a2025a02ac02501a601140178319004628f44c0802d14fa015402f8097812e088406e88c710aa21c44138757015621fa04bc7ed11661fca02fc045005e000c01282ab05662f9445180470e6e1e2411c829507520a8c3e1861903b60b945be882080ab2604436874f103e21340df84a710ee1fbc05582d680a30aac159873d17c9008e2888022809b21e406e87ee808f00b4001802505560acc02681bf17ca228c20d8239052a171c0238bfa805f28f40168045005e00940848033025e218c3f5850b056616b411088c70cfe199c46d8054805f00944f0802d800601143068a47005a0424480812e805b11044f88b32800701443e08045005a16d400181170fee268c159802f10d60e94546830d0626033c44380fb1105000e0288045005a00cc43583a500be239c001809a80a30144022802d004a034c08b8097019e0a8415282a7101a047c056878513821e9442f826d01aa2542056c045151a0c4c18683a50b6a02b442f8639138225441de817108760ba40588105025604843eb800d08e61b32095c7d9001a11cc36f412189c6125c0b48b54820b1f0c00684730dd902b63ce87890f3e02b407dcb631456116436e837b07b1033e3088b5c8163009415582af05662f94451848114ee16742978294815b009415582b317ca1fbc11c8105114618642ce829503b612a204bc045005a014408b85b5004a034c15082a7101a08e404b850b062602b405885970b260eb426a8135019e081c098829481630c4c49c83d5119e04cc4d8889e815b1e5c07d8788812f014408b8991005e02c43da4051808a00b415082a5054e203402883a511ce1e1451e836f01ba036402fc50b062605d2028c0330542203451e87eb02c216b402f402385f60cac192809700a2008c491402d815a00b4012812110fa0fb443a4121804a034c15082a5054e0484406411f82561e6a016c045015a28f40be85b30a1600b44bf849d041e00ec2e4402d815a00b43e082a1054a0a9c0b5880c805b01140be850b0b66009451e8981015a00b442e882f0ebe21d444187f704420acc05582d7026e04fc3d1831d0886239c0878937136a0e9c10783211542122a055c4f5031500b64c08025008a11c42eb82a1054a0a9c406836f05b2088408f82b309ea14dc46f80b5056215642af802d0bde1c2c38886670da6307c357402d8442109449b81f1033a095c055866d0cce192c33f857305ae0d5c09d802c831719fc34186850cce236c041811d0cba192c322855b159608bc4b882310c361184232861f0d3e14e41ef417d947a02b404d85d7004a0a8415282a7101a0dbc13f811f056602d4248816b8f0a08042218916815b009406980ad147a25cc4c0802f0fd605ac02fc045005e1ed406e8867148e088415988170e8e21142eb802501a62194152853709ea1f4415082b1054e20342af87970c5200342f784251382064c3808525167e121c0ab805f00a20c2c197412f806602c2082c2a5018f0a9c3c340ad90d624fc017409b8f82026c44340a380661f4202ec0330f2d01160638045020a0ecc0c5805d0bd6028c40680ad0fb6061c14f815b182e0942056cbf301470414022818b00ba04bc06385eb004a034c05182a30159028e50683b30f42056c26389ee808b031c0c58025025e01740698105008a028c406829f01930ecc2f5817c81470e942f2823912ae122405185bd0516231461f824a808b04bc08283a50766031c42080250f7e01140c5887b029201742f580d3110213ec0c887db0346203415781a70f42056c19f895707822adc60c85e10be200a40b884c90516045445580c902be085445c41a7804a0174063818b020a21ec0a487bf1082011427d81910fb622b40d1c5e512ae1ecc244419182460a7415182ab101a1e8411c8a048317031c097805d006607da0bec15b182904be0638841004a0fc44394123843205dc455410581b6031e063810389ce203414e89c681df0a8c3cb40cd8a560a6a063c0c701de017406680330f6a254c08288ad0f09033606380ef00ba03344a98103020a2a3418b8505093a2504508410582060e942da8bfb151a127418b40cd804a017406380ef019a16d4306834711fa188413d80b18162219a07dc5ad005d03be01280c700ba03bc07d880d019a254c0be89530806224a07dc123019b033401989aa81df031c02e83dd101a1fe4019860d08e20a7c14e87970f9e1f445ce841d0c2e287a066c033106d031e02e8025018e033440680ef01f5040e2208c13166503be0818315060e19e4082869901de1f9406e883e81f7)))) (q (q (ReplayFast.packedGroup 6 0x4be17e82f5108d04ae3eb89350fb1049e1a88019001e005c3844125835a0bcc349865482430aec06240df8bbe2b72067c129174502ae34886a8813f179c2ce4051804a048c05585a101be170c37e891d019e110404f87270ff20f0440c82fd161e0bec09a824104a205c402840df824602ac0678441013e009415b80df0ee2049427b81210ef9037e22082b709b6037a067c0cf0f0504963b8881909ee0e94216877c81bf1c9c0988124819f009409180ab054e1d8c22180cd103204d44b78a68813f009409180ab013e20640678783019a037a067c025013e206409187f90155027e3b480250246049c37d85a10566033c3bc85c1013e1e0c09782a50456014c3b3409f824600940558441026a048c01285c1047609440c1817f0ece0a2c151809f0ec5049e3b480250b42170c093812a826b0eec1e083a507520bf4416412782461c9c2e48127004904c624e897f112a23d40c081b8825f0acc01285a10cce236c12d83c9139904ae149877c824f13f43b840ab824e00942e08123015616e41d28313127227144604127902a0092092c4f10ef9048e019877682430fec6098776823f10e44eb40038b82000a07fc23704ee24f2028c0250efa0ba4496877f0b76007c13b876509f212e425b8533092a01440c186f50752238c07f4051803e1d9c0cd829d002a059c3b580510841045e2788a88815b2fd402d8553032608e408a80ad156d044e22785fe821313d436988d306e6170a082c5e70259040e22083b881ff0e6c41240fb806e2f6a07cc19901f1035e087811501ae009c21540b384a20e0c54580b3164903e60c282e481c3049407f40db880a1dfa068c12701a102ae412887301561e0206bc3a9074e03fa06ac15905c5033e46d8667074a2a8a066c3a511cd032e11682ad0c8903264a187c90bf102ee12380d6816b10ec4ff40b3874e020a058c53710c902b6092815f00e2089c0c440ab87da21ea054cbdf0d910286153809b85421e2a04bc1130122043a045c53b15261672042c17b0969020e1a880170141017e424805e81030664128405f90361d2c4784055954a175c42e404d8bce0332022c5e716a5010602080450a821f02022c18f06c5010611c84cb0f820a940bc402d81661e0a00fc0330eee02ec019804d0fa2007c3cb802d0082112401288650b4213e42e187030c961bf448e87050cc2229437d88db0eee055440b8845008a11c45df87eb12de045408e805b04420b7c38082d702322d7c0428ac2809b009401988650b4213e42e187050cc2229437d88db0cce007c3bb8045005a11c40268bbf0fd50106019802d0eee007c3cb815510d60a943e882a11006003429283a30e01007e0198777003e1ed4151835d0081007e0808025006621943a388450eee011401684710b4213e42e186fb0e0a1bf438188af11b6229448e864b0546309c3e882a710d6088416b829f026e04e44018239049a09e43f5801f023a219c31186ab00be14cc2a8854900aa15cc3878385072610d41aa848b0966116414c405f8bca17f422284350e321c3c09682950536128c29880f90aca0b4202ac8170e8e14cc2a885490ada15cc387838708160792026c025095613e42d081770432070416b81c5034202a4042401f804a168400f82dd1455011e00880090de9011615782b300661ddc40182970fd500b601285a105c6054c3bb4025800600bc0168025089612242208381008a2a1c3ed4045805a000c0178025076617ac151815a804b00bc0168003008a0094023887b07da21cc13982f50702255a023c02f005a000c026802501a601543d082a3053e1f6c023880c80ab027c18e88e705160ea452d404d805a00bc0018045009a0bec02a87db0a9a065444c848912cd01560018045005e00b402680550546032202ac2fb08820f02026c02f000601543d0804d00be18f43ed405f800601543d0804d005e00b45868bf2809b0114001802f005a01342f583b300aa056c3d08881046e239c50682510bfa26d449b858d07521efc0b8853305d20bd417e808b0de613d425c85550fb6059436985270dd22e6c4428a9715c1015602a805e80c316f446a405f805e00b4001861305461f6c4d7829f091220342a48b4e80ab000c022802f005a013422082a30fb617f42a48551122e286a026c4410b2625f41c0402f80062224012804d10f600b41d9804501a600bc15283ed0fb62d2c31c8af300a709441268187051500be0168003009a222415387a1004a034c11b802f0fb6094426482a101ae2032026c003111200b401787db009a014c3df8187063a09c2029c003005e1f6c444802501a606f41458c1d04722314264824a809b000c4448c1d00060182023c3bb07521382017c003054a2222016c0db0007040c001402387da0092001c045004a00b40178023074a28f4546830d0626000c3dc87a7056611540a487bd0f561cb43d887bb170e252422b86d90cfe1b9438e8145078e07341c4853912d1000e0228023005a00bc5468313074a1154012802d000600bc022802312a629f451e8a8d062601344c8830d074a16d45c380470442014c463880d0cfe177c33388db08ae181c3f9845909dd014e5c389910442231c33f86830d0a1a1c33388db08ae197432588270eae1fcc43f8acb023a28940408043028e25dc09188ab00a614cc3ec8171156901462278b448047) (q (ReplayFast.packedGroup 6 0xf3c01f84ab015e1f9c155827904dd06e6019884501c60e941ed88c102660bdc1dd81b302d106de0b485fa818b16b406240b5887602d208ec5ad0239037e2d680de827716b409d41b582d21f3a0aec47102b906ce238846c8037122c00d41b1891a006a0d7c493003506b621a801a835310cc00d41a7887e006a0d1c44500350646221801a82ab055400d415782ae006a0c5c449003505a6220801a8177164c2f08190815b00cc422403f856612aa00dc0ad171602b405d818b02d2056c01f82a70f360e8c00d4097812e041c08740bb82d2061c0d1401b82d2003405d801a834702b44e08b8a81570d5417980ab072505a64ae80ac82a712840b440eb806e1672056c025015a03ac40a40ad81d606a4403887d015a062c0d181a70dfa24740a987d50b820f4455b81ad051605c41248abb075206bc1df82e9125a12dc03b849502a216742f1812e835f21f42278892835303ac0d481ad82a61f5405685c112de2e7c55b41a981d608e443e80ad0316068c0d386fd123a054c3ea85c113820ea4462805315760ef40c882e913e6099460040eb977e03aa060c0e30181069e056897b034713fc3dc41538b8221f42d08153082e218a056c8c9015903ae07587ee815b170443e803310c6068c3ea8187034e25bc2278b5f015a006a0d3c79b03461f540c3829f1382201a0d1c20d03ce00cc431887d089e0a7440389c1168a06345d8811301e62e020c8c35f0775062e0198862831327f448340f9802a0764006812c8013002407c412f801204ba0c0c00913310486004812081cf002407340c580120312059c009016505f600488ec82b300240ac417b80122cea0bcc009135905d6004872a82d70024170416980120b9a093c00905c902660048098820f002428a407f801201fa066c00902061bd41a0834b069a056c17181270199040e004834106960d3406981070dee000c0818a1a820f009400480330e02034c172882911ce041a093c47106be049a0b0c471174d057e00482e105ca0ef2081c0090dea0b8417283ff1052040c380415b8b420092095c4c5025502ce2e480b282b3123c05941518c0602ca0a3c5cd016504e64d480b2826b291c059413192fe02ca08dc939016503ee0da80b281c70c4c05940db894a02ca06cc5b9016501de2dd80b280eb13140dd406d89b202ca023c4d1016500ee26a80b28073128c0594037893a02ca01ac4c50631004e26285188023131428e4009804a01d401d8013001200dc008806d006a006c1f5874d02360f5a01ac06d00721d8406d85a70076004c0048037002200d4023882d080e0e941eb87411272116405985d7026a2a6c2e1403580721d840048011002600d401b80e302aa041a036c0390ec2036c2d3803b0026002401b80110e020f94098874d0b860f5c37d845911b61a2a01cc0d9027200e43a083ef0ff21d3201cc13900da1d5409a803880db110401d803505f6225419383a7072a2a2c1a8403981f604e422087030c961bf448e86fb11b6199c06d85a70026002400881470e9a01b43ac8039168a1fec09d83c908cd00e6220853300ee0ba417a84b3092a0eec01d80390b1a0e9c3f484d880ef00ec01c803513720ee41938597070a15ac26c406d8dfa24740a3874d08821c0c32580db00ee01d4036803b006a125c0a889d3168a14cc25982e9064e0e144b441518df6236c37e822d0bbe04ec1e28634828f110401d8037074a238413989390b120ba40598497079504e606d85a70026002400882e3105103ee036807700ea036c2d385c30262241401d803901f604d43a084eb09ee0fbc3ac87550e9a16e4596413589b600ec01a832b05f613c43aa413189b600e401b83e507f61d343a0897509ca02ca06dc73700ee01d4036803b006e036c098803311c22412098c01300220024012882d006e00e458940fb93ee1cba06dc7370b6e16f406d826501f5041e15386da81f71d740098009002203ec41640db8e6e16f43a685b70eba0fcc40082790e4d036600980090022033601987008167036c06c8887026a1fcc00188850b4e08e40598107019a113c3cf82a30fb20b8c029411386d20f0205ac343016a03dc0138b80819b036444380db016617940018956816702cc3cf82a30fb2041c06c888701b6270422088bf027102ce06d80d9110e179409a8003110a08e42248b450a6600cc43380cd10e216fc059814710fd0366089887901b60a9c15280d882270a943ec80db08e204d4001823900a604d43f98003110a03ae2d382e281b7009440580db01d614cc09888670542221c2e0829f0f3e184c0894131826a1fcc2d3815281d7036c299880b020e0a8444384411789036e40580db10f2041c15088870b82054443f80eb02621dfa075c441117e03ac1dd83c105ee1b7c2cd82fb0602214c28e854512c9054615088870ff221c40a3c14707e61dfa0a3c441026a1fcc2d388bf07760f042cd82e910a61ef427c85c30dfa247413384b881b704d43f984710b4e036a08ec2c1023904ee2ef88f2826b04ec0198867075204d443c803310ce0eec473879f08822eb209dc10702762efc3bf413b8006221409a88790276221c3fc83f310e104ee11b813b15bd04d62388003026a221209dc2510273064c0c186de826b168443c80db85c6036a098c40507e6101c43c8871106a20fa060c3ad01820f6a028c0510efd) (ReplayFast.packedGroup 6 0x1aec1d483bb08020642061c0b516fe05c45f1859307520e940bd87d3004a170406180e9078200a41f5811502aa055c0688159051502d60b88025016a167c0be8b0105d204ac06c80e70fa502d605a817102fa030e3eb80250b46030c1e082e91269030e01285a301d21f4c474812a816b02d407387d3074a038c08d88c1018604cc0d9819081cf03a4061c0250b4202d40b880b30fae0eec1e083a905d2039c097826d02ce030c2e180250b421bec37e88db123a12e425b85330af6277c4fa40e9804a0fac0c840e5877627c41e083a9029a0a5206fc133036503562a285f6819f1dd42f740c389f213b405987d6817300e42984079814205a407383c080d3030c03c8279046e02e4034824a817304a4061827901c901a6135826f00d201da05bc0d502b900c6237801a80570ea4093400787520bf4093400180020fcc3b1400187d6034c01880010f0a0a0c48d8253031e1484050801e800311f437d88db040a199c01880d307d6169c00380b70f0e0a743c582390bca00ac000801502ce061409682f7003d00ae06981990056007c0b483c08003034c06680a1000102de069896f032a064c00f80cd014305a445f400785661ca43c680a104a208ac11c823d04b609643c580cd017202dc0d0819f0bbe0a7409d80df003a1184076800715b5028611d825080631e8c05082a504721e1c5bf82830f0a00c44e083a312de266c0b886db0f3a22fc2128058806300c43cb400180021e5a027c04f01d1032611185fa80bb00940ad84fd071e089402e87a301420a943c381b90ae614dc5dc879c80bb0e3c01284fd00ba1004012847d076606d411287030c9615cc2998bc48163244c0e380ad844605a204cc18f05f600dc260409183c20412043c45f08b6265429c80ac809b017c2fd400d801a1f440488099001a1f44026805f06da021a04cc04d013221ac052c05f168d0266006814081230a9443540878e1e03bc21e85fa80ff05dc10c890b0cbe260a026c02510ca00343e8804d100601fc3f585a7150a0acc00f82a50d1221ac15181490bca0692010c21b02ee13c429d807312f6042437d87050dfa1ba438e811d0cc224742b981c514fe12e41c68389072200842bd82f30d1e04d203fc865001a1f4403f87b5003e1014039407f809a0d4c401407189e201c42e1407389e225ec038c1090e0a1bf43748661123a14ec0bb821b038a12e42b9808700420c7c055404d947e0036006804d10d5003603885f90bfe17842f1870f08a20032038c04d10d615442a4870f0bc60324006c797001a0a7c401404d980e0036012800d10d601342f189110bf6007c0d680d306d500365dc8865004a13c401280b111421094153800d0f2d016e0ad89d90049013643585e50099016629b851b0e2217bc2ba857b0d4a1b441be404d90d617e41b685490e1d001607b8b6d0bd20014026810702210136002810d00e206043bb840502ad001602c87d1053a200c11c82a510d617940028091020d001602c87d1053a200c152886b0bca08e414d820900b60d141a781e1009a17f41288005004e1bc40cd806f141a0b4202dc0590fa20a7440182a510d6179411c829b041201cc0f1405980b2016c11c8bb900fe034c00f407f8b82014a02cc05b058e0b1403f80591772007c08680d306d6055a02dc803054221ac4b780a50e02154c02d8bf5087a1144067810d046e1c3c16480990a9208240fc40a5900617041558101047a23145af899b030e07d41658263014a164c1d783ad12861c3c43085490b4a170c2fe86fb036a236c539400d801a08e404b817317ea1c020c4c189145906fe1f98860834b06d42fd40978bd203dc04b4151835a068c017414d82ce039a0a3c23700ee1672085c459007f03641d2803e80cf088c2fc40058e1e08e42f38081133609440c2870101e62c6c14d8209000a2efc0c08be90de1001611c808104a20614380818f049a000c43487770f6a0a2c002886100ce21ac1f6818a80cf06f40a085c104721c3c212800d08e61c64022810302162ee40c981fb03ea14cc450405f80ce017c2f2819500662902011c0230349029e01180a68287008c0a6413580460b0a056c023149502a6011862280eb008c317406b804601aa034c16500e9019e2c880670a96130c1b3890e80cf178c2f0802e80bf017c2258c1280bf17842f1830100be005c00c80cc80bf178c2f08593001e015622583be805f005c00c800f0199008e056802300aa2afc017405580be00bc2d0802300aa01964fe897a80bf017c42884f109e6137442c81351065017e02f84e509d2216447d87b080bf02cc419850109fa1ec40a38858807f038c1ea402f805e008e01f8023006606ec422403f8046017c19b8335066201a4033806506f20dd4012840107ee20cc42283a512a61e4c4a883bd0286109417d847b01522142011c151007e008c4244151807e0fac424403f9092009401f83e5108900fe0b483ef07e620cc3b983bb11ca163401f885080bf05444198025066e0cd4198806900ce01941fd83ef108a100402f81bb874a05a41dd41b98c4a1ba20a8c151004a163406c884907ca21141dd83eb02d105460dc8849004a00cc42280b310a20fcc3b982f7066e0cd4198806900ce019401f89b7077a18e43c9812f053e12040a8403f8b420de41bb859b073a0ea442987b109f2170c37d86b311b6))) (q (ReplayFast.packedGroup 6 0x6c2d18171030a06640e286db007a00742028762803b02fc03480b68037006c15287a28037000401980030f42017c0da84e5043a157423e87030c962d2200ac033169e04cc4df400180061e84094847d0dfa2474019879700360a743c582a50f461794000823904a205c400a8277013206340c7878900561e740ac808a802b00cc3cb8785002a03b4015803701d6051c0ac8788802b087400187a109fe11f4382866102e20704381864b0dfa24740198729003a06643ce85d30a760dcc0328071004211740ff8ac5018612e2000c01b054a08ec00a801b053a1e2c01987970f46000403d807d01210006094801b053a1e2c001803f168a26fc11185e50f3208ec06d80330f2e000c3d0820b00021e2403b827701f601b43c2831500e602cc3ce403f8476036c019879701b20e9446a810c8037000c3d0812908fa1bec33380330f2e006c3c2828304ee1d8c3c485a7025a1e2c156822d0196096c3cc80af074a046c20387908037000c3d0847d0e06192c37e891d0e0a1984019872909fe088400d81251382041c0b886db038a027401f811d0f3a13fc29b8573158a2a2402c835b02dd00fe00d828d0442000c3d084ff00661e8c1548677007e06d403d80f7009900fe3d185e5024a08e400187a108fa1c0c3258705114a2d14095853301ee22a42b6855f007e0b5c1558ae9022605d201fc0330f2e1ca403a805480371e2c15087a3007e006c3ce403f80661e5c01b814d01ca049c08386da80371e2c15087a30442000c3d084ff08fa1c0c3258705114a1bec46d8033055e0b5c09b805d007e15cc1c285a10bbe181c22c8477036a006a02ec78b00061e8423e86fb11b6168415e403f8a6a14cc11080030f4211f438288a505ae1e2c15087a309fe1c0c32586fb11b61e3439485a10bbe181c08c803f0f2201740438407028500fe00187a10b42181c22c80330f2e00fc3cc894d01760382094c12916fe283a04cc0330f2e000c3d084db09e213f43ce80990f21056600187a101b200043cc40bf84f202fa09ac1350779055e0938599022d053611e8116829700cc435414180a20394261413d8066219209dc73f00f20efa09cc0b10df104d605880e3005503e62c9812501f200aa03cc10700f20942081c1030de904ce07b807a80f302c4015405580f20152073c0e700a9031e0638054825b17b402a412b92620152094c6cb00a9049e0cb8054824b0e8c02a40f981f20152091c1e7150904860f38b8080a7014c02a4045808a015208fc92700a904765dc8054822f266c02a41138c320152088c67500a904360f38a10821327cc02a410792de0152080c1db00a903de2a4805481df151c02a40ed83ce066a031c1e700c503a62a7805481cb153402a40e383060152058c19300a9025e21e8096814b063c0bc407992de01e412840a3979a24b202bc23b16e100ee07180d9007604e40ce855900ad019629d8a1680a3065402a404d84462d3a016c051004a1574272804d0f0600b43be8537014a00943b28221172627da016c02d009b009402884e5009a1dac157806514d501865558054809b013402880250b82048c2f280e50ed201840268051004a03943b48123014608741108055124e1d92051c5e501c214cc2728b94809b009402884e50aba170409185d50bae177c3c1876b12f61c0c32580a30efa01340588055043a15b429980e08147028c3b4802500a213944bd87030c961bf448e85d70f06177c3b5857b0baa15742e081230ba601540738061844601845a785fb0a52047a073c16901c224c42998549005e233425940a3804a0144272897b0df6236c333857f0aba056c15980a304b618241e4877881cb135c01240a5854a0a8402a85ed0ed5013601285c10446048c016804d014a047a070c1690bf9037e0d3801681af13fc01240d58a7e15b2067c3a50241018611f836b11360e940304075827a052c03a40c780be062c55540c38712049205ac05f009a0e0c0528794815b179402f88088147139446d86670aba169c0c4857f08ae096c4958608813f036404f405581861f0c15980330fa2028c02a80df0f89028e3c384bd00661f4405180550f8a08e40128251030a01e4200817d0f95028e3e880a3015a17d405a81130aa902d605680550f8a17941a2834f016a19ac056852b00aa1f142f280c70556037a063c239052902d605680a300aa1f142fa823907760ea40bd8250815b009405180550f8a17040568b44814701543e285e50bf201543e287490bca009405a80d5036e0db4335835d014502d602a87c50bca24ea027c283009d028e202876680ab0a3450880a30766031c3e5805501ce094202ac7d1016a033c3ee844f05ee01542fe83c107760da417e83a91702038406b40cf8fa205f43eb8171016a1f1401280c30f86169c2ec85370d4a1bf448e870d019e045a05ac025047227040b880b502fa0aac3eb80e5084a113c20c87dd00b209b2073c9b3047608f417e86ba81a3002412840c7818e00941f780d0818f009420081690322031c3ee409f874a027a06fc0b5138101562c985e10bc604bc02a8254800f05a41dd80070781030e01987d1177e1d9c0618025080a0fcc0b480d192a21f4a061c7dd018e009401987d1177e1d9c11b825114f202d415584050322039204fc0e30236037c46040398072027a05ac0c3016a1f2c01281850332) (q (ReplayFast.packedGroup 6 0x2efc151829d000205843ef40178026003417b802502d20f040258b29126e0ba40978bbf04a2006c3f881710075004e00a800d05ee00640b483c1009625444108b29126e0bd409780170026006e00380bb01c20944293816500da0c8c0234013843a0acc01285c1002600d400d82d7026e0a8c0488063011e024c196401b8566009433f8683099a234c14987ba80330054006802507d6005c4a882a30001005e00683b3004a21bc3db874b0041005600682f7004a170408381390136001c066844b002e178407b8066801f00942d0800d110601a400a87c10b861bec37e8667123a0064421802b001e006c01c801b004a0fac14f88750046203a01cc02500c22efc3fb83eb10ea008c04f808d101d006e01282a300c22efc3fb83eb00fe027c43a400f876600942d080710cce236c00d887501320094027829f101e08e44e08031177e026c0b8814f026a1fdc0d3800f017a044417482b3099a0b4425c80390a662d6a00dc025012a014c3fb82a30046203c00d808d0215008e1d283bd05d227040518023029d00ae00c8843004a168403480150b861c1445287c1110600343c180430055014e01f895080570ecc01280730442013c09f829f05ae203c15582b300561fda027c03f013500ae02781251176044c08486f7005605d406f404f8b261ce40d3897c8033009400c84070f05006618d802500320fbc43a4019809e0094006801904f21fdc2d080690b861bec4a883a500a600fc597880f05460492027c00d004a168403485c30df6013c13c87f707d621d41d2807517c62704407404f801a00942d080690b861bec5df87f707d621d41d2807517c6093c11c880e802b005442580250506007c3c14015804a168403485c30e0a229437d88db0cce06f4006884b050628c4159804f05ae087400a404f8f06013c0a4806b00c9005608f87f7004a16840968049101e005407a801a80d7166c1d4808904a101a601284f11105013e09b813f009e1e0a00cc00d049a166c11c8a2700c9003e0d4800f0032005c0af4065807e0eea030c07d122d015601f83c0808b01540224001889e000202cc44d00010156079800080a716b406740498006014a01ec59b01a100ee2d189348037006c012402b80560eea01bc49f011500c611c803c80470364060401f880e015200ec1a90d41006e2d08baa801b00cc002c0250b8200142f5860f0019001600f87b5003a200c02c85c5005a008c432818f121a09dc3f580050cfe1a0c33388db11a600942d085c313c6136c30e8065006e00ea002c86b003a200c0118865003e1ed4034803115162d142a5802f0b8a00b402c823900c2048c16b80050035008e00f87b50b8a00b402c8061024600942d088170e8e13c429d86890b861bec37e87030cce247432585610ada2e6c13b855f0fd6008c053865300d601240d5406b84b22e3c0428b0a80c3007c3da801d025a200a002c01d100621ac002802480b30074401801f0f6a0acc1a987ea808710140124031831e00340a881a30bea016424f8899097e002c5bd401f90d6007440185e5004a168406b803110ca170c381864b044201a4039801f0ae615c429985590aba17f40a881010171007e435801d1006009406b803110ca007c2d085c30e0a1bf448e87030c960884034807300c2198456588170e8e01ac0b880b101c6140c0e280cd0086027405583930c0212da035c01d01f9018611c85390ae6099c0304069801a2ae4012406186aa0d6425c403190d6009400e88030b82003411c8223006201645a28a8b0a961c3c002801d100601ec08e4059847205440d6818b020a0784040870080630074401811d10d60074401800d004a1704111807b0016179408e838301e6062c090401d90d600942e0829f053a000400e801f00be0164030401d804a0a7414f8001051a170400682af0bbe21ac2d0874700621ed408f87eb003a2194111818905261bec38286fd0cce236c45282b90196281c54e82bd028a02a403586c70caa0c440d5840f046500c60de80d310d6200c15785a10b82003414f829d000208841118069018e058c43281370d11009e01882a3000200cc0134031854a220a013c865089e0a7440480ad1382232c4df8239012e00942e080af022a043c013837101e2018c0498953044600c2057c02512a621bc1f983eb02aa1df203cc59b00f1026e1dd8b2900f102661d381a90775024608a8000811703bc0934087874e178c0a3407d8876000202ac4050c3a01f4421808703220152043c0d31032254430e407d81a6206430e8405037501ee151800080eb0aec0624069831606440a5406587fe06fa02ec80910de032c3f840598316113c11180b5003d01561538000809b0554000403f8322000200ec223018d006e09f8000802b1e0c43a816d101d000600d879d002a000c3d0801d0002137c381864b17350076001847d0f41005600a87a300361e7429b801c807b0e9c07c401d80061e8400a87a300361e74000824302e200f200ac0030f4211f437d88db0002005400e403d9382026a00ac0150bca00cc3cb86fd123a000c3d0801b0f3a000424b84df0446039a00eca390f15006e00d80330f2e04743c582a10f46041c08b80e5029a1b6c2cc81268037006c3c48001003a03743c2401d831e094411c8a0e803708dc07f82510f0a086400080030f4213b423e87050cc2) (ReplayFast.packedGroup 5 0xcc00280250036001c0018099001a00040508169006e012c1dd8b29126e00440048029003d000600d800f0dae006c00086fb11b6002c00780dd14721fdc14b880e801f0034003804900760eec01881690d8a1f041528044801b004c0004007801a001c151800e80270a0c020400f802a0036006803500010036005800f001a1fda007cbbf0001003606e801a800300041518018800300b40128019001a004c10e8001001e005c00e8022800300e400082510bfa00ec01383be801f006c01284e50aba003c4bd4019804a1704016802100260062003c03f007a01140238006803b007402a401b801a000c00d40298072010a00dc01b005600e4017802901c100be17b801a8057006c01c822314ce17e4014c029005600ba021c0290056020a01ec03f007a010c022810702d5006e001801a80770ea401d400782a6001a024c057000d011e0ab8006808b053400340438282001a020c0a5000d00fe0728006807b049c003403b807a001a01cc05f000d00de47280068013002400340358082001a018c9bd000d00ae2a280068053152c00340278976001a00fc4bf000d007617d80068037006c00588890f06009c421860f0802007c151801c804f02cc003400b854a002a00fc099007e013402a8951035e06c41b0806f08dd002e15382a10015006e00d8007111202cc00f4023880e210a00ec007029a041c08b86f7006e055c5b980e90039006e01282a5003500860038051156d006e00380510262007a005c007022e04740a680570ff600dc5b9801b00fa2882003c00d0042002c00380250a6e13c4450842501350086152800680370164181813a8033047c024400f8dfe0352005c027000e0a9c00385eb020e002c3668125001e2022005c13d00f2001c11e8bed0016011403083bd025e2cba009c0d3047608f40818025006600142cd8639003d003e1508882800f003c0068025000e004c000801f078200b40148019009a024200cc00d002b000401285c10776164c0644013801e004c15180250b82003400a8223053e1a3200ac0150019004e151800d024a001c0188b2e800f003c0038012802f005c0124007800e0034021881d0059001e0068169000e2ca40bf8250802b05a404d4013801e00942d0801500321a9400680bb01c214cc0b48025002a004c37e891d0b822adc1e084f111690066012800f0026005e202802c802b004c0168043002a1c0c32586fb0cce1eec009800d004a05a405d80e109fe14cc110856d0aba254449b8017046e01dc0438169126e0f0400d812e802f00b401285c105162dfc02e401580b61eea009c0170026005400680250b82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h63 h74 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1148 7),(R u44 Z2240 44),(R u63 Z3225 63)⟩,⟨⟨Z334,Z4155,Z334,Z334⟩,Z1430,Z2469,Z3615⟩,⟨Z652,Z1755,(R u56 Z2666 56),Z3861⟩,⟨Z894,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),Z3957⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2320 101),Z3327⟩,⟨(R u65 Z424 65),(R u32 (R u30 Z1504 30) 32),(R u121 Z2523 121),Z3666⟩,⟨(R u7 Z723 7),Z1845,(R u37 Z2710 37),Z3885⟩,⟨Z922,(R u57 Z2070 57),(R u63 (R u57 Z3000 57) 63),Z3977⟩⟩,⟨⟨⟨Z155,Z4111,Z155,Z155⟩,(R u121 Z1276 121),Z2367,Z3427⟩,⟨Z523,(R u63 Z1571 63),(R Z2591 u122 122),Z3753⟩,⟨(R u32 Z772 32),(R u101 Z1890 101),Z2771,Z3916⟩,⟨(R Z992 u28 28),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3052,Z3997⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4132,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1372,(R u63 Z2394 63),Z3515⟩,⟨(R Z593 u74 74),(R u101 (R u65 Z1692 65) 101),Z2650,Z3816⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),(R u63 Z2817 63),Z3936⟩,⟨Z1067,(R u44 Z2224 44),(R u121 Z3136 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1169 71),(R u44 Z2248 44),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4165,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1440,(R Z2482 u108 108),Z3619⟩,⟨Z674,Z1761,Z2677,Z3868⟩,⟨Z902,(R u56 Z2025 56),(R u121 Z2935 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1233 u96 96) u120 120),Z2336,Z3339⟩,⟨Z447,(R u30 (R Z1525 u26 26) 30),Z2537,Z3691⟩,⟨(R u71 Z739 71),Z1867,(R u101 Z2732 101),Z3897⟩,⟨Z935,(R u121 Z2100 121),(R u63 (R u57 Z3010 57) 63),Z3983⟩⟩,⟨⟨⟨Z180,Z4116,Z180,Z180⟩,(R u90 Z1316 90),Z2371,Z3452⟩,⟨Z531,(R Z1600 u96 96),Z2616,Z3760⟩,⟨(R u32 Z777 32),(R u101 Z1896 101),Z2788,Z3922⟩,⟨Z1014,(R u44 Z2177 44),Z3096,Z4004⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4137,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1384,Z2409,Z3574⟩,⟨(R (R Z598 u74 74) u108 108),Z1712,(R u56 Z2654 56),Z3828⟩,⟨(R u65 Z847 65),(R u101 Z1937 101),(R u56 Z2863 56),Z3943⟩,⟨(R u30 Z1094 30),(R u44 Z2228 44),(R u121 Z3150 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1175 71),(R u37 Z2291 37),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u71 Z362 71),Z1487,(R Z2486 u108 108),Z3635⟩,⟨(R Z702 u94 94),Z1787,Z2687,Z3876⟩,⟨Z906,(R u56 Z2031 56),(R u121 Z2939 121),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1251 57),Z2351,Z3385⟩,⟨Z496,(R u32 Z1558 32),Z2560,Z3712⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),Z2748,Z3901⟩,⟨Z950,Z2112,(R u57 Z3015 57),Z3988⟩⟩,⟨⟨⟨Z188,Z4120,Z188,Z188⟩,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2375,Z3500⟩,⟨Z541,(R (R Z1604 u96 96) u127 127),Z2642,Z3776⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),Z2799,Z3926⟩,⟨(R Z1044 u5 5),Z2211,(R (R Z3102 u108 108) u122 122),Z4008⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1391,Z2435,Z3589⟩,⟨Z628,Z1732,(R u56 Z2658 56),Z3833⟩,⟨Z864,(R u101 Z1941 101),(R (R u56 Z2884 56) u64 64),Z3948⟩,⟨Z1115,(R u44 Z2232 44),Z3186,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1193 32),(R u101 Z2310 101),Z3321⟩,⟨(R u71 Z368 71),(R Z1497 u94 94),(R u57 Z2493 57),Z3645⟩,⟨(R u7 Z713 7),Z1817,(R Z2695 u120 120),Z3881⟩,⟨(R u90 Z910 90),(R Z2060 u120 120),(R u121 Z2943 121),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4106,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2361,Z3395⟩,⟨Z512,Z1565,(R Z2567 u58 58),Z3727⟩,⟨(R u32 Z761 32),(R u37 Z1882 37),(R u56 Z2765 56),Z3907⟩,⟨Z964,(R (R Z2164 u108 108) u122 122),(R u121 Z3039 121),Z3992⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,(R Z1363 u28 28),Z2382,Z3508⟩,⟨(R u44 Z564 44),Z1659,Z2646,Z3787⟩,⟨Z802,(R u37 Z1908 37),Z2806,Z3930⟩,⟨Z1054,(R Z2219 u108 108),(R u57 Z3112 57),Z4012⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1423 90),(R u44 Z2453 44),Z3602⟩,⟨Z637,Z1751,Z2662,Z3854⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57),Z3952⟩,⟨(R Z1126 u94 94),(R u44 Z2236 44),(R (R Z3206 u94 94) u122 122),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1158 71),(R u44 Z2241 44),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4156,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u90 Z1434 90),Z2471,Z3616⟩,⟨(R u30 Z655 30),Z1756,Z2667,Z3862⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),Z3958⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 Z1201 56),Z2325,Z3328⟩,⟨(R u65 Z431 65),(R u32 (R u30 Z1514 30) 32),(R u121 Z2525 121),Z3670⟩,⟨Z728,Z1847,(R u37 Z2716 37),Z3886⟩,⟨Z924,(R u57 Z2074 57),(R u57 Z3001 57),Z3978⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,(R u121 Z1277 121),Z2368,Z3430⟩,⟨Z525,(R u63 Z1572 63),(R Z2592 u122 122),Z3754⟩,⟨(R u32 Z774 32),(R u101 Z1891 101),Z2778,Z3918⟩,⟨(R Z995 u28 28),Z2170,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1373,(R u63 Z2398 63),Z3519⟩,⟨(R (R Z594 u74 74) u108 108),(R u101 (R u65 Z1698 65) 101),Z2651,Z3823⟩,⟨(R u1 Z817 1),(R u101 Z1933 101),(R u63 Z2824 63),Z3939⟩,⟨(R Z1072 u69 69),(R u44 Z2225 44),(R u121 Z3137 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1171 71),Z2276,(R (R u63 Z3236 63) u64 64)⟩,⟨(R u7 Z343 7),(R Z1445 u96 96),(R Z2483 u108 108),Z3620⟩,⟨Z687,Z1763,Z2681,Z3873⟩,⟨Z903,(R u56 Z2027 56),(R u121 Z2936 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4097,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2341,Z3353⟩,⟨Z455,Z1553,Z2541,Z3696⟩,⟨(R u71 Z742 71),(R Z1868 u108 108),(R u101 Z2736 101),Z3898⟩,⟨Z940,(R u121 Z2102 121),(R u63 (R u57 Z3011 57) 63),Z3985⟩⟩,⟨⟨⟨Z181,Z4117,Z181,Z181⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2372,Z3460⟩,⟨Z535,(R (R Z1601 u96 96) u127 127),Z2618,Z3762⟩,⟨(R u32 Z778 32),(R u101 Z1898 101),Z2796,Z3923⟩,⟨Z1020,Z2183,(R (R Z3099 u108 108) u122 122),Z4005⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4138,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1388,Z2415,Z3575⟩,⟨Z599,Z1724,Z2655,Z3829⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R (R u56 Z2880 56) u64 64),Z3944⟩,⟨Z1108,(R u44 Z2229 44),Z3158,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1177,Z2299,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R u71 Z364 71),(R Z1494 u94 94),(R Z2487 u108 108),Z3639⟩,⟨(R (R Z703 u74 74) u94 94),Z1799,Z2688,Z3877⟩,⟨(R u90 Z907 90),Z2033,(R u121 Z2940 121),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1253 57),Z2356,Z3386⟩,⟨Z499,(R u63 (R u32 Z1560 32) 63),(R Z2562 u58 58),Z3716⟩,⟨(R u71 Z749 71),(R u37 Z1875 37),Z2753,Z3902⟩,⟨Z952,Z2117,(R u121 Z3027 121),Z3989⟩⟩,⟨⟨⟨Z247,Z4121,Z247,Z247⟩,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z2376,Z3501⟩,⟨Z546,(R u32 (R u30 Z1608 30) 32),Z2643,Z3778⟩,⟨Z795,Z1905,(R Z2800 u120 120),Z3927⟩,⟨(R Z1046 u5 5),Z2214,(R (R Z3104 u108 108) u122 122),Z4009⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4144,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1392,(R u44 Z2440 44),Z3591⟩,⟨Z631,Z1734,(R u56 Z2659 56),Z3835⟩,⟨Z868,Z1958,(R (R u56 Z2885 56) u64 64),Z3949⟩,⟨Z1121,(R u44 Z2233 44),Z3187,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u56 Z1195 56),(R u101 Z2311 101),Z3322⟩,⟨(R u71 Z370 71),(R Z1498 u94 94),(R u57 Z2497 57),Z3651⟩,⟨(R u7 Z714 7),Z1818,(R Z2696 u120 120),Z3882⟩,⟨Z913,(R Z2061 u120 120),(R u121 Z2944 121),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2362,Z3397⟩,⟨Z515,(R u63 Z1566 63),Z2586,Z3739⟩,⟨(R u32 Z764 32),(R u37 Z1885 37),(R u56 Z2766 56),Z3908⟩,⟨Z966,(R (R (R Z2166 u74 74) u108 108) u122 122),(R u121 Z3040 121),Z3993⟩⟩,⟨⟨⟨Z290,Z4127,Z290,Z290⟩,(R Z1364 u28 28),(R u63 Z2385 63),Z3509⟩,⟨(R Z567 u28 28),(R u37 (R u1 Z1666 1) 37),Z2647,Z3789⟩,⟨(R Z805 u96 96),(R u37 Z1910 37),(R u63 (R u56 Z2808 56) 63),Z3933⟩,⟨Z1058,(R Z2220 u108 108),(R u63 (R u57 Z3116 57) 63),Z4014⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4150,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1424 90),(R Z2459 u64 64),Z3604⟩,⟨Z644,Z1752,Z2663,Z3858⟩,⟨Z883,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),Z3953⟩,⟨(R Z1127 u94 94),(R u44 Z2237 44),(R (R Z3207 u94 94) u122 122),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4057,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1163 71),(R u44 Z2242 44),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4159,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u90 Z1435 90),Z2477,Z3617⟩,⟨(R u30 Z664 30),Z1758,Z2675,Z3864⟩,⟨(R u90 Z899 90),Z2011,(R u57 Z2928 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2329,Z3333⟩,⟨(R Z436 u74 74),(R u32 (R u30 Z1515 30) 32),(R u121 Z2529 121),Z3689⟩,⟨(R u71 Z733 71),(R Z1865 u108 108),Z2722,Z3895⟩,⟨Z926,(R u121 Z2093 121),(R u57 Z3002 57),Z3980⟩⟩,⟨⟨⟨Z161,Z4114,Z161,Z161⟩,(R u121 Z1279 121),Z2369,Z3439⟩,⟨Z526,Z1590,Z2594,Z3756⟩,⟨(R u32 Z775 32),(R u101 Z1892 101),Z2784,Z3920⟩,⟨(R Z996 u28 28),(R u44 Z2171 44),Z3083,Z4001⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1374,(R u63 Z2401 63),Z3524⟩,⟨(R (R Z595 u74 74) u108 108),(R u101 (R u65 Z1703 65) 101),(R u56 Z2652 56),Z3826⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z2845,Z3940⟩,⟨(R Z1075 u69 69),(R u44 Z2226 44),(R u121 Z3138 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3302⟩,⟨Z360,Z1447,(R Z2484 u108 108),Z3632⟩,⟨(R (R Z699 u74 74) u94 94),Z1765,Z2682,Z3874⟩,⟨(R u90 Z904 90),(R u56 Z2028 56),(R u121 Z2937 121),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1248 57),Z2346,Z3382⟩,⟨Z458,(R u32 Z1554 32),Z2547,Z3708⟩,⟨(R u71 Z745 71),(R Z1869 u108 108),(R u101 Z2742 101),Z3899⟩,⟨Z943,(R u121 Z2106 121),(R u63 (R u57 Z3012 57) 63),Z3986⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z2373,Z3469⟩,⟨Z538,(R (R Z1602 u96 96) u127 127),Z2630,Z3763⟩,⟨Z780,(R u101 Z1899 101),Z2797,Z3924⟩,⟨Z1022,Z2188,(R Z3100 u122 122),Z4006⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4140,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1389,(R Z2432 u127 127),Z3577⟩,⟨(R Z621 u5 5),Z1726,Z2656,Z3830⟩,⟨(R u65 Z856 65),(R u101 Z1939 101),(R (R u56 Z2881 56) u64 64),Z3946⟩,⟨Z1109,(R u44 Z2230 44),(R u30 Z3178 30),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R u101 Z2304 101),Z3317⟩,⟨(R u71 Z365 71),(R Z1495 u94 94),Z2488,Z3642⟩,⟨(R (R Z704 u74 74) u94 94),Z1813,Z2689,Z3879⟩,⟨(R u90 Z908 90),Z2048,(R u121 Z2941 121),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1254 57),Z2358,Z3388⟩,⟨Z503,(R u63 (R u32 Z1562 32) 63),(R Z2563 u58 58),Z3719⟩,⟨(R u71 Z751 71),(R u37 Z1879 37),(R u56 Z2754 56),Z3905⟩,⟨Z958,(R u44 Z2128 44),(R u121 Z3028 121),Z3990⟩⟩,⟨⟨⟨Z258,Z4122,Z258,Z258⟩,Z1341,Z2379,Z3505⟩,⟨(R u44 Z553 44),(R u32 (R u30 Z1609 30) 32),Z2644,Z3780⟩,⟨Z797,(R u37 Z1906 37),(R Z2802 u120 120),Z3928⟩,⟨Z1051,(R Z2217 u108 108),Z3105,Z4010⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4145,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1393,(R u44 Z2442 44),Z3596⟩,⟨Z632,Z1749,(R u56 Z2660 56),Z3837⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57),Z3950⟩,⟨(R Z1123 u94 94),(R u44 Z2234 44),Z3198,Z4047⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2313 101),Z3324⟩,⟨Z387,(R u32 (R u30 Z1502 30) 32),(R u121 Z2516 121),Z3663⟩,⟨(R u7 Z716 7),Z1825,(R Z2698 u120 120),Z3883⟩,⟨Z917,Z2064,(R (R u121 Z2945 121) u122 122),Z3974⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,(R u121 (R u90 Z1271 90) 121),Z2365,Z3424⟩,⟨Z520,(R u63 Z1568 63),(R Z2588 u122 122),Z3746⟩,⟨(R u32 Z768 32),(R u37 (R Z1888 u5 5) 37),(R u56 Z2767 56),Z3913⟩,⟨Z970,(R (R (R Z2167 u74 74) u108 108) u122 122),(R u121 Z3041 121),Z3994⟩⟩,⟨⟨⟨Z291,Z4128,Z291,Z291⟩,(R Z1365 u28 28),(R u63 Z2388 63),Z3510⟩,⟨Z578,(R u37 (R u1 Z1672 1) 37),(R u56 Z2648 56),Z3792⟩,⟨(R Z808 u96 96),(R u37 Z1911 37),(R u63 (R u56 Z2811 56) 63),Z3934⟩,⟨Z1060,(R Z2221 u108 108),(R u63 (R u57 Z3117 57) 63),Z4015⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4151,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1428,Z2463,Z3613⟩,⟨(R Z647 u69 69),Z1753,(R u56 Z2664 56),Z3859⟩,⟨(R Z889 u26 26),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),Z3954⟩,⟨(R Z1128 u94 94),(R u44 Z2238 44),(R (R Z3209 u94 94) u122 122),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1167 71),(R u44 Z2243 44),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4160,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1436 90),Z2481,Z3618⟩,⟨(R u30 Z668 30),Z1760,Z2676,Z3866⟩,⟨(R u90 Z901 90),(R u56 Z2023 56),(R (R u57 Z2929 57) u58 58),Z3961⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,Z2335,Z3335⟩,⟨Z444,(R u32 (R u30 Z1516 30) 32),(R u121 Z2532 121),Z3690⟩,⟨(R u71 Z736 71),(R Z1866 u108 108),(R u101 Z2729 101),Z3896⟩,⟨Z932,(R u121 Z2096 121),(R u57 Z3003 57),Z3982⟩⟩,⟨⟨⟨Z163,Z4115,Z163,Z163⟩,(R u121 Z1280 121),Z2370,Z3445⟩,⟨Z529,Z1591,Z2615,Z3757⟩,⟨Z776,(R u101 Z1895 101),Z2786,Z3921⟩,⟨Z999,(R u44 Z2172 44),Z3085,Z4003⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1375,Z2404,Z3572⟩,⟨(R (R Z596 u74 74) u108 108),(R u101 (R u65 Z1704 65) 101),(R u56 Z2653 56),Z3827⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),(R (R Z2856 u120 120) u127 127),Z3941⟩,⟨Z1076,(R u44 Z2227 44),(R u121 Z3149 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1174 71),(R u37 Z2287 37),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u71 Z361 71),Z1473,Z2485,Z3633⟩,⟨(R (R Z701 u74 74) u94 94),Z1773,Z2683,Z3875⟩,⟨(R u90 Z905 90),(R u56 Z2030 56),(R u121 Z2938 121),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1250 57),Z2347,Z3384⟩,⟨Z493,(R u63 (R u32 Z1557 32) 63),Z2551,Z3710⟩,⟨(R u71 Z746 71),(R Z1870 u108 108),(R u101 Z2745 101),Z3900⟩,⟨Z947,(R u121 Z2109 121),(R u57 Z3014 57),Z3987⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R (R u90 (R Z1338 u74 74) 90) u122 122),Z2374,Z3491⟩,⟨Z540,(R (R Z1603 u96 96) u127 127),Z2641,Z3775⟩,⟨Z785,(R u101 Z1901 101),Z2798,Z3925⟩,⟨Z1023,Z2196,(R (R Z3101 u108 108) u122 122),Z4007⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4141,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1390,(R Z2434 u127 127),Z3579⟩,⟨Z626,Z1729,Z2657,Z3832⟩,⟨Z859,(R u101 Z1940 101),(R (R u56 Z2883 56) u64 64),Z3947⟩,⟨Z1114,(R u44 Z2231 44),(R (R Z3179 u58 58) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2307 101),Z3319⟩,⟨(R u71 Z367 71),(R Z1496 u94 94),(R u57 Z2490 57),Z3644⟩,⟨(R u7 Z710 7),Z1814,Z2693,Z3880⟩,⟨Z909,Z2055,(R u121 Z2942 121),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4105,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2359,Z3390⟩,⟨Z509,(R u63 (R u32 Z1563 32) 63),(R Z2565 u58 58),Z3722⟩,⟨Z758,(R u37 Z1880 37),(R u56 Z2764 56),Z3906⟩,⟨Z961,(R Z2142 u58 58),(R u121 Z3029 121),Z3991⟩⟩,⟨⟨⟨Z262,Z4123,Z262,Z262⟩,(R Z1362 u28 28),Z2380,Z3506⟩,⟨(R u44 Z555 44),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2645,Z3784⟩,⟨Z799,(R u37 Z1907 37),(R Z2803 u120 120),Z3929⟩,⟨Z1053,(R Z2218 u108 108),(R u63 (R u57 Z3106 57) 63),Z4011⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4147,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 Z1422 90),Z2444,Z3599⟩,⟨Z635,Z1750,Z2661,Z3841⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57),Z3951⟩,⟨(R Z1124 u94 94),(R u44 Z2235 44),(R Z3205 u122 122),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1199 32),(R u101 Z2317 101),Z3325⟩,⟨(R u1 Z398 1),(R u32 (R u30 Z1503 30) 32),(R u121 Z2519 121),Z3665⟩,⟨(R u7 Z720 7),Z1831,Z2700,Z3884⟩,⟨Z919,(R u57 Z2067 57),Z2999,Z3975⟩⟩,⟨⟨⟨Z153,Z4109,Z153,Z153⟩,(R u121 Z1274 121),Z2366,Z3425⟩,⟨Z522,(R u63 Z1569 63),(R Z2589 u122 122),Z3752⟩,⟨(R u32 Z770 32),(R u101 Z1889 101),(R u56 Z2768 56),Z3914⟩,⟨(R Z991 u28 28),(R (R Z2168 u74 74) u122 122),(R Z3050 u127 127),Z3996⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,(R Z1366 u28 28),(R u63 Z2392 63),Z3512⟩,⟨Z580,(R u37 (R u1 Z1678 1) 37),Z2649,Z3801⟩,⟨(R Z809 u96 96),(R u37 Z1913 37),(R u63 (R u56 Z2815 56) 63),Z3935⟩,⟨Z1064,Z2222,(R u63 (R u57 Z3118 57) 63),Z4034⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4153,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1429,Z2464,Z3614⟩,⟨(R Z651 u69 69),Z1754,(R u56 Z2665 56),Z3860⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57),Z3955⟩,⟨(R u7 Z1139 7),(R u44 Z2239 44),(R (R Z3210 u94 94) u122 122),Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
