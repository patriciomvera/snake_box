import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2051531 : Store4 := (node (node (node (node (node (lf 286739) (lf 12752044182) (lf 141303419363565) (lf 286739)) (node (lf 1252017190694215698) (lf 17114325167) (lf 3293455) (lf 1252017190694215698)) (node (lf 53330676293657) (lf 12396644407632368042000) (lf 123155772080156) (lf 53330676293657)) (node (lf 59926403964965) (lf 53332488618016) (lf 59926403964965) (lf 59926403964965))) (node (node (lf 13490069641) (lf 1531963) (lf 8523800663) (lf 13490069641)) (node (lf 119307817394327) (lf 141300197744817) (lf 3227943) (lf 119307817394327)) (node (lf 106113677861009) (lf 531476438915366982) (lf 131952938975276) (lf 106113677861009)) (node (lf 4228243495) (lf 531485236082032678) (lf 4228243495) (lf 4228243495))) (node (node (lf 385041) (lf 4094009373) (lf 69826438225983) (lf 385041)) (node (lf 51131384602653) (lf 127008023060679) (lf 3342663) (lf 51131384602653)) (node (lf 1384613) (lf 14967070875) (lf 1753174) (lf 1384613)) (node (lf 26941055115281) (lf 1941613) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 11879456905) (lf 69823350956063) (lf 3162371) (lf 11879456905)) (node (lf 10805829783) (lf 1925339) (lf 3309933) (lf 10805829783)) (node (lf 252227970163589128) (lf 53332690034775) (lf 252227970163589128) (lf 252227970163589128)) (node (lf 106114751766673) (lf 69826438291503) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1351817) (lf 4362543129) (lf 974931) (lf 1351817)) (node (lf 14429708439) (lf 35738356260921) (lf 3227927) (lf 14429708439)) (node (lf 87046201075363972919820304) (lf 132506252353737) (lf 94569274638376) (lf 87046201075363972919820304)) (node (lf 3984766962290204688396) (lf 9445746397716005191840) (lf 3984766962290204688396) (lf 3984766962290204688396))) (node (node (lf 110511187435657) (lf 4501284810151336165402) (lf 1007707) (lf 110511187435657)) (node (lf 7969822190145161576596) (lf 9445602264933595545760) (lf 3178801) (lf 7969822190145161576596)) (node (lf 2617548835) (lf 122060287959190) (lf 1523770) (lf 2617548835)) (node (lf 12819243183) (lf 132506789404873) (lf 12819243183) (lf 12819243183))) (node (node (lf 1433745) (lf 12685107373) (lf 140754603065566) (lf 1433745)) (node (lf 8117414157133615939732) (lf 1646665) (lf 3260747) (lf 8117414157133615939732)) (node (lf 1324114368627269666) (lf 53332555816989) (lf 139653010145376) (lf 1324114368627269666)) (node (lf 35737416572945) (lf 7584194605) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1812127763) (lf 11732696719070832476190) (lf 3252619) (lf 1812127763)) (node (lf 14966579355) (lf 6241755205) (lf 3252619) (lf 14966579355)) (node (lf 8560118005452542083208) (lf 69825498701855) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 132504104607913) (lf 140203907735787) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 1613989) (lf 1515673) (lf 1007667) (lf 1613989)) (node (lf 18143619751945) (lf 292768064666533936) (lf 3277083) (lf 18143619751945)) (node (lf 106113677910169) (lf 679955) (lf 1376296) (lf 106113677910169)) (node (lf 130303739125925) (lf 7181492323) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 10537279629) (lf 104466222637210) (lf 8523833403) (lf 10537279629)) (node (lf 1269787) (lf 1613893) (lf 3350935) (lf 1269787)) (node (lf 6644097059) (lf 119311441666201) (lf 123158187999296) (lf 6644097059)) (node (lf 16040452263) (lf 131957033582792) (lf 16040452263) (lf 16040452263))) (node (node (lf 3288473609) (lf 12953559197) (lf 140203706269886) (lf 3288473609)) (node (lf 2214846487) (lf 43985364631560) (lf 3211601) (lf 2214846487)) (node (lf 126455515512999) (lf 6510321741) (lf 139654083887216) (lf 126455515512999)) (node (lf 91882494582086001678942224) (lf 132507057627309) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 1946361877) (lf 12953575599) (lf 3178761) (lf 1946361877)) (node (lf 35736342749209) (lf 14832738501) (lf 94568200896536) (lf 35736342749209)) (node (lf 32438613270563) (lf 12913288357932669026334) (lf 32438613270563) (lf 32438613270563)) (node (lf 3959840787) (lf 1974385) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 40134926082057) (lf 12953526441) (lf 1040503) (lf 40134926082057)) (node (lf 252219172996694024) (lf 292766964886405152) (lf 3178789) (lf 252219172996694024)) (node (lf 123705863938201) (lf 6174687252) (lf 109962706092076) (lf 123705863938201)) (node (lf 3288719399) (lf 1892455) (lf 3288719399) (lf 3288719399))) (node (node (lf 11611119757) (lf 4094124061) (lf 8188166204) (lf 11611119757)) (node (lf 120409073901723) (lf 56630687899719) (lf 3293509) (lf 120409073901723)) (node (lf 24741763391523) (lf 1794139) (lf 123158724870216) (lf 24741763391523)) (node (lf 35737416622121) (lf 7315742763) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 5436219409) (lf 35738356244527) (lf 141303419248833) (lf 5436219409)) (node (lf 4228112411) (lf 876621) (lf 3277151) (lf 4228112411)) (node (lf 2066251531580122365960) (lf 123709890977949) (lf 2066251531580122365960) (lf 2066251531580122365960)) (node (lf 106114751783081) (lf 69826572574823) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1253525) (lf 140200686117023) (lf 3162383) (lf 1253525)) (node (lf 53328528777241) (lf 62128917192781) (lf 94568469331996) (lf 53328528777241)) (node (lf 129205167038635) (lf 1008928926708973726) (lf 129205167038635) (lf 129205167038635)) (node (lf 12752191654) (lf 62129789829200) (lf 12752191654) (lf 12752191654))))) (node (node (node (node (lf 17314365458) (lf 1515577) (lf 141303419363505) (lf 17314365458)) (node (lf 1252047977422446610) (lf 17114325151) (lf 3326223) (lf 1252047977422446610)) (node (lf 53330676293649) (lf 12396716465226405969936) (lf 1277980) (lf 53330676293649)) (node (lf 59926672416805) (lf 141302345490653) (lf 59926672416805) (lf 59926672416805))) (node (node (lf 11342651529) (lf 34638710399003) (lf 7986798679) (lf 11342651529)) (node (lf 119307280507017) (lf 141300197728433) (lf 3260711) (lf 119307280507017)) (node (lf 123705863905425) (lf 531476438915366934) (lf 139649520484396) (lf 123705863905425)) (node (lf 7449468967) (lf 130857454854342) (lf 7449468967) (lf 7449468967))) (node (node (lf 385055) (lf 12953559227) (lf 572024230805094494) (lf 385055)) (node (lf 121506840682651) (lf 14362935495) (lf 3162443) (lf 121506840682651)) (node (lf 1417381) (lf 1810525) (lf 131955757547606) (lf 1417381)) (node (lf 62125695672361) (lf 7584194667) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 11879587985) (lf 69823216705583) (lf 3187075) (lf 11879587985)) (node (lf 12819112095) (lf 15705260236) (lf 3211631) (lf 12819112095)) (node (lf 252227970163572744) (lf 69825498701915) (lf 252227970163572744) (lf 252227970163572744)) (node (lf 132504104607917) (lf 13503521126143666995246) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1220749) (lf 3825541145) (lf 974899) (lf 1220749)) (node (lf 117658348617879) (lf 35738356260913) (lf 3277079) (lf 117658348617879)) (node (lf 88521357631641) (lf 132506252353681) (lf 102265856147496) (lf 88521357631641)) (node (lf 3984766960640735870988) (lf 9445746397716005126304) (lf 3984766960640735870988) (lf 3984766960640735870988))) (node (node (lf 110512261177481) (lf 4501275802401721630746) (lf 1007675) (lf 110512261177481)) (node (lf 7969822186296669536392) (lf 9445602264933595480224) (lf 3309873) (lf 7969822186296669536392)) (node (lf 2885984291) (lf 122060220711062) (lf 131953878499386) (lf 2885984291)) (node (lf 11745452199) (lf 132506789404841) (lf 11745452199) (lf 11745452199))) (node (node (lf 11678236816) (lf 12685107357) (lf 140754603065534) (lf 11678236816)) (node (lf 8117414155484147122316) (lf 40136939708425) (lf 3293515) (lf 8117414155484147122316)) (node (lf 11745435815) (lf 761947) (lf 1884262) (lf 11745435815)) (node (lf 62126769446953) (lf 7315497005) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 3025491222364862709779) (lf 12953575611) (lf 3285391) (lf 3025491222364862709779)) (node (lf 12819095703) (lf 7315497029) (lf 3187075) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 69825364451415) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 140203907735783) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 882795696851353736) (lf 12953526441) (lf 811091) (lf 882795696851353736)) (node (lf 144128933447761928) (lf 292768064666533920) (lf 3178785) (lf 144128933447761928)) (node (lf 123708011454623) (lf 6241804357) (lf 131952670539816) (lf 123708011454623)) (node (lf 97318390243469) (lf 6913024035) (lf 97318390243469) (lf 97318390243469))) (node (node (lf 11611021453) (lf 1548349) (lf 8255283293) (lf 11611021453)) (node (lf 10404368998033204142098) (lf 178125984563269) (lf 3178821) (lf 10404368998033204142098)) (node (lf 6644129827) (lf 123709622395033) (lf 1572928) (lf 6644129827)) (node (lf 1450033) (lf 131957033337000) (lf 1450033) (lf 1450033))) (node (node (lf 5435957257) (lf 106115557073053) (lf 141304358904033) (lf 5435957257)) (node (lf 4228128799) (lf 43985364615176) (lf 3244369) (lf 4228128799)) (node (lf 1384489) (lf 6510321693) (lf 1384489) (lf 1384489)) (node (lf 91882494649641645491191824) (lf 1957999) (lf 91882494649641645491191824) (lf 91882494649641645491191824))) (node (node (lf 1243008891927830546) (lf 12953575583) (lf 3326217) (lf 1243008891927830546)) (node (lf 53328528793625) (lf 15906611405) (lf 102264782405656) (lf 53328528793625)) (node (lf 58827831861283) (lf 140202833862875) (lf 58827831861283) (lf 58827831861283)) (node (lf 103366442385556) (lf 62129856946257) (lf 103366442385556) (lf 103366442385556)))) (node (node (node (lf 1188989885655154697) (lf 12953526425) (lf 974951) (lf 1188989885655154697)) (node (lf 252219172996677640) (lf 106115691421873) (lf 3309861) (lf 252219172996677640)) (node (lf 106113677893777) (lf 5503483924) (lf 117659287601196) (lf 106113677893777)) (node (lf 4228259887) (lf 531485236082262086) (lf 4228259887) (lf 4228259887))) (node (node (lf 13758734477) (lf 35738221912093) (lf 8188035132) (lf 13758734477)) (node (lf 119857371906203) (lf 179226167279687) (lf 3211591) (lf 119857371906203)) (node (lf 160531650748450) (lf 6376104027) (lf 1638472) (lf 160531650748450)) (node (lf 62125695688745) (lf 7449960491) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 9731940489) (lf 35738356244511) (lf 141304291786976) (lf 9731940489)) (node (lf 4228112407) (lf 181426532859980) (lf 3318163) (lf 4228112407)) (node (lf 252227970163589156) (lf 123709890863261) (lf 252227970163589156) (lf 252227970163589156)) (node (lf 132503030849705) (lf 69826572574767) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1286293) (lf 12819325103) (lf 3211535) (lf 1286293)) (node (lf 53330676293661) (lf 62128917192777) (lf 102265050841116) (lf 53330676293661)) (node (lf 128654538801323) (lf 1843297) (lf 128654538801323) (lf 128654538801323)) (node (lf 12752191638) (lf 62129789829168) (lf 12752191638) (lf 12752191638))))) (node (node (node (node (lf 1155209) (lf 35737953443865) (lf 141303419314385) (lf 1155209)) (node (lf 10671562903) (lf 9371810785588751483038) (lf 3195157) (lf 10671562903)) (node (lf 87045020344130017658339344) (lf 12396716473473078755344) (lf 131951865233436) (lf 87045020344130017658339344)) (node (lf 2213825486369090469900) (lf 141302345474265) (lf 2213825486369090469900) (lf 2213825486369090469900))) (node (node (lf 13490135177) (lf 4501284810151336230954) (lf 1040507) (lf 13490135177)) (node (lf 119309428072601) (lf 7121298999747529801888) (lf 3309863) (lf 119309428072601)) (node (lf 123708011454617) (lf 531472590289027094) (lf 117660227125306) (lf 123708011454617)) (node (lf 7449600047) (lf 130857454854310) (lf 7449600047) (lf 7449600047))) (node (node (lf 148437157003280) (lf 106115557187757) (lf 572024230805094462) (lf 148437157003280)) (node (lf 6936696433977169445004) (lf 15436677319) (lf 3195211) (lf 6936696433977169445004)) (node (lf 1368103) (lf 6510321755) (lf 139652339056726) (lf 1368103)) (node (lf 35737416605713) (lf 7315742765) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 7674638256168252833928) (lf 69823216705567) (lf 3195139) (lf 7674638256168252833928)) (node (lf 10671579287) (lf 5436448837) (lf 3285391) (lf 10671579287)) (node (lf 97318121824393) (lf 69825498701911) (lf 97318121824393) (lf 97318121824393)) (node (lf 132503030833297) (lf 13503584177088541573166) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 1351821) (lf 1581241) (lf 1007715) (lf 1351821)) (node (lf 1253401) (lf 35738356260897) (lf 3326231) (lf 1253401)) (node (lf 106113677910173) (lf 712787) (lf 117659019165736) (lf 106113677910173)) (node (lf 97318390292645) (lf 9445746397715736690848) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 110512261243017) (lf 4501284809600976371738) (lf 8523833451) (lf 110512261243017)) (node (lf 7969822190145161576584) (lf 9445602264933327044768) (lf 3277119) (lf 7969822190145161576584)) (node (lf 6644080675) (lf 123709622509769) (lf 139650460008506) (lf 6644080675)) (node (lf 16040452267) (lf 128108608430249) (lf 16040452267) (lf 16040452267))) (node (node (lf 1187857) (lf 103916399599773) (lf 140754602934462) (lf 1187857)) (node (lf 8117414157133615890572) (lf 44535120453641) (lf 3342667) (lf 8117414157133615890572)) (node (lf 15503532199) (lf 794717) (lf 1966192) (lf 15503532199)) (node (lf 62125695639569) (lf 13429734148749316948012) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 1220629) (lf 106115691405487) (lf 3326211) (lf 1220629)) (node (lf 1318945) (lf 7315628109) (lf 3219847) (lf 1318945)) (node (lf 8560118009301034107016) (lf 69825364418591) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 132504104607889) (lf 140203907735727) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 1122313) (lf 12953526425) (lf 679987) (lf 1122313)) (node (lf 252219172996694036) (lf 292768064666468384) (lf 3211553) (lf 252219172996694036)) (node (lf 88521223381137) (lf 6241804309) (lf 139649252048936) (lf 88521223381137)) (node (lf 8707709976289488437388) (lf 7181459491) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 95118293082253) (lf 4362575931) (lf 7315628093) (lf 95118293082253)) (node (lf 102815008792731) (lf 13758963909) (lf 3195205) (lf 102815008792731)) (node (lf 3615787041520735256611) (lf 123159866687688) (lf 139650862661696) (lf 3615787041520735256611)) (node (lf 26941189365801) (lf 7449976939) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 3288604689) (lf 12684992669) (lf 141304358904001) (lf 3288604689)) (node (lf 6375612447) (lf 128107132035271) (lf 3342673) (lf 6375612447)) (node (lf 26940786663433) (lf 761933) (lf 26940786663433) (lf 26940786663433)) (node (lf 106114751783085) (lf 69826572574827) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10537345173) (lf 17114341567) (lf 3178765) (lf 10537345173)) (node (lf 53330676293663) (lf 8707854109071898083468) (lf 1245208) (lf 53330676293663)) (node (lf 10994736874783114616866) (lf 140202833862871) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12819161239) (lf 62129856946225) (lf 12819161239) (lf 12819161239)))) (node (node (node (lf 1188989886728896521) (lf 12416524441) (lf 974935) (lf 1188989886728896521)) (node (lf 119307280507029) (lf 141300197744829) (lf 3326245) (lf 119307280507029)) (node (lf 123705863938193) (lf 6174572564) (lf 123156845821996) (lf 123705863938193)) (node (lf 7449485359) (lf 531485236082262054) (lf 7449485359) (lf 7449485359))) (node (node (lf 112711552966797) (lf 4362575917) (lf 7248511036) (lf 112711552966797)) (node (lf 119859250970779) (lf 179227241021511) (lf 3227975) (lf 119859250970779)) (node (lf 11611218085) (lf 4501428942933745877018) (lf 131954818023496) (lf 11611218085)) (node (lf 62126769446959) (lf 4501501009324950700074) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11879456909) (lf 69823350956091) (lf 141304291786944) (lf 11879456909)) (node (lf 6375596055) (lf 1794253) (lf 3342687) (lf 6375596055)) (node (lf 216195324652584968) (lf 123160135155916) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 132504104607919) (lf 69826438324327) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1237015) (lf 12819325087) (lf 3244303) (lf 1237015)) (node (lf 35736342700049) (lf 53331750363153) (lf 109961632350236) (lf 35736342700049)) (node (lf 1417261) (lf 53332622934096) (lf 1417261) (lf 1417261)) (node (lf 12349390998) (lf 62129789599792) (lf 12349390998) (lf 12349390998))))) (node (node (node (node (lf 1220745) (lf 4362543145) (lf 1007735) (lf 1220745)) (node (lf 14429659287) (lf 1581121) (lf 3211543) (lf 14429659287)) (node (lf 87046200935750735069642768) (lf 132506252353741) (lf 139648446742556) (lf 87046200935750735069642768)) (node (lf 3984766962290204688420) (lf 141302345474257) (lf 3984766962290204688420) (lf 3984766962290204688420))) (node (node (lf 92919001391241) (lf 4501284810151336230938) (lf 1007723) (lf 92919001391241)) (node (lf 6789122479188201341064) (lf 9445602264933595545776) (lf 3244331) (lf 6789122479188201341064)) (node (lf 123708011454609) (lf 999917878962077846) (lf 123157785346106) (lf 123708011454609)) (node (lf 11879702695) (lf 130857387475110) (lf 11879702695) (lf 11879702695))) (node (node (lf 1302673) (lf 106115557187741) (lf 572024230804963390) (lf 1302673)) (node (lf 8117288054694580748428) (lf 15436792007) (lf 3244363) (lf 8117288054694580748428)) (node (lf 1324114368627277863) (lf 6510321755) (lf 1835104) (lf 1324114368627277863)) (node (lf 62126769446957) (lf 7584194637) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1543675923) (lf 11732696719620923834398) (lf 3227907) (lf 1543675923)) (node (lf 12819095707) (lf 7315529805) (lf 3309935) (lf 12819095707)) (node (lf 6789194545579406164104) (lf 53332690001951) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106114751733905) (lf 13503584176538450182190) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 1351829) (lf 1515689) (lf 1007699) (lf 1351829)) (node (lf 18143619768341) (lf 35738356162593) (lf 3195163) (lf 18143619768341)) (node (lf 123705863954589) (lf 745555) (lf 123156577386536) (lf 123705863954589)) (node (lf 103915460059301) (lf 9445746396616225063072) (lf 103915460059301) (lf 103915460059301))) (node (node (lf 1207006483456327693) (lf 104466222637226) (lf 8523833435) (lf 1207006483456327693)) (node (lf 7969822190145161560200) (lf 9445602263833815416992) (lf 3309887) (lf 7969822190145161560200)) (node (lf 2886000675) (lf 123709622509721) (lf 117660629778496) (lf 2886000675)) (node (lf 12819226791) (lf 132506789159081) (lf 12819226791) (lf 12819226791))) (node (node (lf 2214731785) (lf 12953559213) (lf 1153061708313116862) (lf 2214731785)) (node (lf 2214846491) (lf 44535120437257) (lf 3178833) (lf 2214846491)) (node (lf 15503581351) (lf 6510321693) (lf 2080894) (lf 15503581351)) (node (lf 62126769446929) (lf 132507057873069) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1677893651) (lf 140200686117051) (lf 3350935) (lf 1677893651)) (node (lf 35736342749213) (lf 7315496973) (lf 85772107743256) (lf 35736342749213)) (node (lf 1400875) (lf 12913153249393756520478) (lf 1400875) (lf 1400875)) (node (lf 3959840803) (lf 1080995317913796782) (lf 3959840803) (lf 3959840803)))) (node (node (node (lf 22541666230281) (lf 12416524441) (lf 549504032302579762) (lf 22541666230281)) (node (lf 252215324504653832) (lf 292768064398032928) (lf 3326241) (lf 252215324504653832)) (node (lf 106113677893785) (lf 6174687300) (lf 102266124582956) (lf 106113677893785)) (node (lf 1433647) (lf 1594332549051342882) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 4094124077) (lf 8188166236) (lf 112710479126669)) (node (lf 120409073885339) (lf 1630279) (lf 3227973) (lf 120409073885339)) (node (lf 1351717) (lf 119311374549144) (lf 117661166649416) (lf 1351717)) (node (lf 35737416622125) (lf 7315742819) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 5436088337) (lf 1564735) (lf 141304358772929) (lf 5436088337)) (node (lf 2080595991) (lf 128107668906183) (lf 3211615) (lf 2080595991)) (node (lf 26940786647049) (lf 761885) (lf 26940786647049) (lf 26940786647049)) (node (lf 132503030849709) (lf 62129856929839) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10537345173) (lf 140200686117039) (lf 3326221) (lf 10537345173)) (node (lf 35736342732825) (lf 1712209) (lf 92369446043676) (lf 35736342732825)) (node (lf 102816082665643) (lf 140202833862815) (lf 102816082665643) (lf 102816082665643)) (node (lf 104465954029718) (lf 62129856716849) (lf 104465954029718) (lf 104465954029718)))) (node (node (node (lf 10268844169) (lf 106115288604825) (lf 8523800679) (lf 10268844169)) (node (lf 88520954929289) (lf 141300197744825) (lf 3162407) (lf 88520954929289)) (node (lf 123708011454621) (lf 1761367) (lf 1409068) (lf 123708011454621)) (node (lf 4228243499) (lf 531481387455791142) (lf 4228243499) (lf 4228243499))) (node (node (lf 253969) (lf 4362575901) (lf 2089087) (lf 253969)) (node (lf 33537319477269) (lf 179227241136199) (lf 3260743) (lf 33537319477269)) (node (lf 11611218085) (lf 14832853147) (lf 139651399532616) (lf 11611218085)) (node (lf 35737416605737) (lf 16040943787) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 10805715081) (lf 69823350956079) (lf 141303352131776) (lf 10805715081)) (node (lf 6375858207) (lf 1925325) (lf 3309923) (lf 6375858207)) (node (lf 252224121671548936) (lf 1826911) (lf 252224121671548936) (lf 252224121671548936)) (node (lf 106114751766697) (lf 69826438324271) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 17044108140563) (lf 17114325179) (lf 3260687) (lf 17044108140563)) (node (lf 53328528744465) (lf 62128917192721) (lf 117658213859356) (lf 53328528744465)) (node (lf 59926672416811) (lf 53332622934048) (lf 59926672416811) (lf 59926672416811)) (node (lf 104465954029718) (lf 62129655382064) (lf 104465954029718) (lf 104465954029718))))))
set_option maxRecDepth 524288 in
private def p2051531 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fc0f7839502e60ef41eb863508f2133c18083ff02ae055409a463581b6035c116407f8416026c00b8095099201fc0dd82e90c7e036c06b84610966133c159830106360fe420a86348cb7005c0e6812982c2058c094813a8bfb10ac21b834d06960d542a384570a9e106430e86230c42015c2fe465989920acc18e44d38416106430e84c90136099400b85990bf901ae1ff83fb00ae195c06880cf0b560c04269846703e20c4403546578212188424a83d7093d01fe1ff83fb0602134c26884cf08ce127c03f83d708f104be11a81cb041610ac097829901fa10c421c843b078e0f0c32ac34b0ae1194e2ba80828ca3095c2f3844706be156a2dec1ef0b79193e1068619855e1864154464d893204ea325c275041a0aa2320c0fd08d90bbe3208098830f002c0ca4185827205c40c3818505de00ba324c4670c8f058c094816084cb10641324645807a0bd2321c13702c519063078160831300bc0c4406980d208aa31fc06f00fe025231ec27503f516f60f884668b3316f4180438b883a1662184c309071518ee10682a48c73036c04a4637802e03f404d4635877608b21a2c34506fd18ce28384ed0a4504be105825b01e218ba095c12b025e056a318c4b7056518be0e5829685f706ec00c82fb02c2068c1fe40c181820c62316c33b06dd18ae078825b052518a623c862789660aca218c1b904b20a42132c4310c46099404a462581e2037404a433b861e0cec18c433d861e0d141b1833c8b3f0c34188859f0105099621880dd04c90ba623c847b09661194188831906360ba4159462381a6035422346218926042230fc43106d2099230ec43104c60f6c222461b828607ca30cc27303b9185e12b84448c2b0c3c1a283188c2707f414f820084cb099422344e9807a13a2308c2af055209cc2e1460f828a01f4100460d84be0984236460b886209742c44609820203dc28041af83f606bc0a8460784ba0a4217bc2f7071518161cc81508b1310842c44603883e0f642224601828a057a2cac36306d215c22c8c01701fe026a2b0c01902c513b601c80cc89d70c4418c44e980f6033226fc2f90ae1120e0e183fe857f120c15f438f8616114c1c744dd837a136e1e18570849b09342b044cb884a174414982910876035419d836f00aa11bc26e44bd84d6091410a82a50b8602140fd44b1849a1652001c4b100051276258849c892f12c424b448d8962123223bc4b108ed11ce258847285b7136c16d404589b6011225cc4db0971128627484a0891313a424444b589d212f224fc4ed0b2111962768464890b13b425a448189da121223cc4eb08f111f6275849e872f137c1cb42db89960b6a022c481008911e623c804488db11f4022400388da000a2cbc24d0b2d161610b85848b57082c2d545d384fe11420d6c1ad0ba517fe2e2843a88ff11fc022459f8006167c243446588ca000a2fec3f907fe0f540e685708bf70d3421b41d783ca075c02544c5816608aa1f1c2db07c6131427684e28bf302240fd4327810e0c9a2fbc0bd015117d601680ae8be709342f8c179045d17be1f4844a8bdb109421b45eb817608c22f4c36d06d615c2249c493008904160228105092711e427584928987130c16d44e588c612ca23fc4e508fd0bce179835c8a4f149c29683650a4915962b284fa8b0b07ec0fc80850b09179e1398271009515e60f385788ab30a042ac45e5810e02b22f1c02700c9178621d840f062d177e18683248bbb0f242a645db8012029a2ecc2e106b9175e17d83fe8bab109421d45d3877e05ea2e8c425088d165e2ca8597022a0332230c4eb08c2000a25bc4e9096d0e8e1f583a28af7084c2bd45cf885617361a9843a8b9708640f944cd899a0b6a2bec1fd03f606bc2be45c984a207ca1c9c3910726155a2e3c34d0631171620783188b8707840ea804a895312a4022447b88f601122e0c1430a4516fe0a281f88b7b011426784eb08f116ee0a681f88b730c3418c45b7840e0a622dac2fb0701131e26382da8b670c3418b45b1820202522d7c1cb053116b604381fa8993006404d409f813e059a235c2db08d6132205ec0e5017916ae00c80968b53021c0fe45a784d608c22d2c12103ce087c15645a3808a09a423f84e509591686042804a83b7076c02541dd83da077402544c38566130c27584b288c7118c26182da8b3f13b423242c3858e0eb4161459d884a10e22cdc051009e0a5a2ccc30d0645165e01a85948823104421d45958b1e164e025827d816a09f4118458f82ee163a2c8c4c505b5163e13d822e8b1b08f428e458b86ea11322c4c365088d09e613f81fa84ef09dc13c804a8b0f09ac0fd45858296012a0b4c14d02d1160e1f6804a897f139425f4581885610ea2bfc40f087515ee0a5857a8afb038c025457b84e207da2bcc1d9009515de13782308aeb0c3418d448f89da123a2b9c1df027a08640b344a389ca128a2b8c04505b611ec27684c48adf03ec1bf456d840a0a5a2b5c07d03f515a61b2837e8acf03dc14c456586b60d64171456386ae10ea00ec045003a11e427584708ac300d40ca4483898211be022846f0905157e1a9837e8abb0404149455b86160e2a234c14102d9119e001846908cd1566141804a8aaf000c16d846709d2131a2aac42b087112a623c84eb0951154e08e810f00950d861d5814d02d50d261a4836106fd) (ReplayFast.packedGroup 6 0xaa201fc12900020a1c2158435069a0d2c1aa803f078a082c26380d700fe015400b864702c6025c0c0806908cd00fe105827701a204241e683b7077204c401f8041002e025c04d805700aa04ea01fc277050e00fc059847b091e1162084c27704160422098c1f10622105a096c22300d504a621582390ac50426132806a8087010c1e4807104ee05c2067c2770c96064a021c3c707920f0c143820b0856033c21d81bb06320c7411c8415061e0c442318043096605d2021c31d0416127c23184950966010c32c40cf84160f1c1e483c3050e10ac21a8357069a0d2c16d807f0936196a03fc49f01ae01fc24a831b0212105406980cf044d01fe24f846301ae12542598043821201fc1594001841610ac21c8437046608dc11c834d06960d540218001025201bc18a80d1098e119c0f78417072604c4096815b029206cc155861700d505260ce83e28253082c0a4801705b6026c24d812882930a1c131806a800308cc0b88000807f0ba403540018466082c0008041007e005c04b809b00ae0154068813b841605840b1864702aa0b4c189813b093211f4230814903e20e4420b41558276167c24d831b09720aca068c41900d50006143800100d501fe10585ab01a21322035c20d0c960abc29181e30aa1010e2158439047208dc119828700d605c4105842b086e0d541a5834d087208e403f81a3093e118c17d84bb092a134427184b30212010c06a80d1071616ac04b82bb06020fe41ff82b307ce055418d841b036b104c1cf406b885610e411c8237046601ac0b8c06d02e105ce323816308c219320b8c51f09da140a059c47b008a123c23284af016607bc1ca8173082e08b420c826680d710ac21b835506960d3421c823904660a1c03f82fb00d606cc10682ae825f10ac097836f087503661f484488007131c001806f08ce07bc0b8822b01b20892001c4cd01ae034c0678229044e05c40f88002830b133424b8477098e11bc08481b501ae01bc0c2846681af082c04a84c901ad0c162df815a825f0f7c2998435025e082c20584310c560d541a5834d06ae10d4215857108da11fc1db83b909220c140378467016607bc1154305860a11b423f849108b216f420b448d869a151a22cc41506221312097c12f0a650f7e215843906df08d4299436b869a175216cc1b904be0a4205ec529017a13d20e9c47b008a119425581d30c8d068e215843706960d340e6826305f601fa05ec0bd08560dac0d1836f0875068e2468233046e08e421a82d909a6068c1ef429f88b2151a0d1c42b091a08cc11b8239086a0b64269806d04160a1c261849d08aa18cc0c9861f04460f34173838101fe0244253829f03e604dc0af81630346011425581d2844710ac1b1833d044617420c9c4190a0e064c29144d386320c7418782eb079b0b6c27083cc85b3123421a8239046e08cc21583b5098601b416c854d08b204ca261c49d08aa18cc20c844504ae129e28f81e30c75127628284ed0a410b6616c820b06320c742dc859108120c442a684550a9e187c174846d0c52122404185aa891b10ac21b836f869a0dba1efc06d07be116428281930a410f7e280851d0327064c066436f8a8e11642a6436b86d614ca034c1f100d104a602a812884c7127c26b84cd092e082c13284190ae2042413184c9088e0dbc26185748003082c132841900020ba613183df08890006105862108f611b42648095090a122417482b30002194a1b5c20b085608d4218843908760d34176834b06d618ac2b8840b83920f5e07e829886d710ac1da836b07750ef628282550a410c1610586370816102420e841b044a0c6c12d84790c520afc2678019060a0b421ddc54d0a8e114c2a7436b8832097422240bd825e02f20c9c035041a179c0c9433987aa1112095c2a50bf2170a064c25703f502f621581cd017a10e421d83c907860d5c1a6834b025601b403785330a06147c13b84cd019a032400180b103de0eec113427784a2093c27c40d7899a118c24684b305660c6c2ba84150622020c06d80d7044d04ce03d85008257082c2998547099a115c24e854f08321874132865b0ae102f62158233046e08e413b83bd00da01bc1eb83c30a66140c28f8547019a032422b80b10a9e10641dd8447088a0fcc1fa812b06be0ce41b580bd0a820ca4195832d056e14ec00c82d0825710ac10581cd099a04cc0018415025608b21ebc06f00da10ac21b834b062a04ce13b842b039a14cc281851f0a8e033406484570162153c20c83bb088a0f54266800303de105c099822c8777095c1dd43bd847210ac10581cd0a660ef41e184350a8e0f5c2dc831908ae102418783110a9e133430e8623091a11bc0418017012d0ef629985fd00ff10ac21b834b039a01fa13bc42b041607341f8837b069a116c22f84370786140c28f81bb00da033401a8277077708340c9c5c903260a920ddc591077a03cc0dd41cd86aa0f1c21b4175802e073404b864702ea0aca17dc1cd00ae0ffa035c3fb00d6195c1dd81ef01a6033c11641bb863a18542b8846305f6189a0bac46708c211942538499027615840dd81cd08f605d431a43d78632196418784e4877b1854272865880ff082c04d80170992134c03f82db093e118c27384bb09a212cc18082b307f20ffc18d857503760554204841305760e7c1f3407f8416026c00b80950992)) (q (ReplayFast.packedGroup 6 0x6c28380fb01ad006e28a820704220234082843b087a10ac213842905d614b4231824b003e11c40f9849d04ae166c00d4105842208cc11e85c103e5031e0638531011a10941a680b3087614bc1b2830d017f0dfc05f8104818f031c2a340c980ee165a059c0050165031e063836504220e2c03e80c9082d031e1b5823304220014059823f09fe01dc06381f28167084404381af0165099e1b5834d02a1075e0eb8194803f08bc00f81f8820b10241bf837d0c46015c082420185220a4c0e4810682a31744146837e809f013c08340bd857213f2051c201045e007e0d58150800b028c2998005003e14040218548803f007c00280bd0a2a151428380fb040e035e1a4823f06a6157c14c843b087a0e041b381c90372109c06b40bd803e001405e807d06d608fc07384fe817b001400f821103f6095c1cc833506d60b2411f84ff069a02f20afc207037e0a6200fc0050422021c0fd8257003e152428a8507040e03ec11f8292803f021c059814f000a007c2808043847e010a00fc211010e07ec00f828500f20dac071823303e5007e108808703f6095c059814500f2007c0f981370a22081c0af8015014e03b414981fd847e140a00fc233003e099c27b401f840e08cc1248291052606fc07d84f8800b14cc2a3827b028a001428a84b9040e01dc108824b03e604dc0a181fd0a4500160028211003e0aac12b825d03f6149c292807d07150aae21285d10a4e08d401f401f80ee084412581f3003e01f407380c706d5039e1b2838a818f08f40a1851a818315043058528800b09ec0a78211094e01dc04381fb014e007c06082850466039c00280c70686175200fc211094e01dc053824b003e12ba13dc211016607e4043825704f60aac2a4427b8166021c03e839905ca14542a28207066a177c16482bd098211cc13d84b98a5a10be11a83ad885600fa13dc211072607e403b808d049609ec0f9804b009a006c24e42e5842207e412b80b3010e0aae19a819107a60aaa0c8c425088902f61b28589032216cc1be842d085e0af417280bc83fb06fc0ad40c183fa07ec053814f018105a607a837e81830a1407380c0814705340598087014605040b483ad066912d6212823f007d038e07185da86c3085c0a681fd0726028c1b044a78142129a257c593029e09ec10040a5814a129e08a857c893b04dc0b181bf0b8108b60a6822c85e30bc41ae449b824204440254361819e0d8224cc5590b090b0e1d382c30749125e05b82e2892b09fc10043a987d608921d1c3a90745124e03e814503ef095c0fb4491828203ca247c06d03e50b2e165839a88fb04f403d846d841e07ca233c2b9064111961e3843c819701ec01c80ca88c3072c1484459879210e2008c23f0021030600280c4817f02fc060444986a609042ea4187828207ca09fc13f030d110e09e85ca884307142b842d587260f8402542c785aa0e941634417884a1622209c2df0bb1102e03784ea8813111c0d2844281ff03fc00b809887f302dc11843ab806203321cac47f0916020a1a8c35108790cf600c809885eb08540fd41078926041a102c027014d064e0e78192834708140d1416b875605aa0c8c421072904be211812e831f081c317418d8472173a03fc42900fd030e102840a817710bc19e406b82ee08ba008c20500d5002601980110012063c0c681910462019417a80c301750fde15c812f825e0c921f3c26b03f10f8e2f385f900950f860a5827b03f10f7e16981fa873f08cc21d42fd85fa040c1c0439586ca16242078320872707f407581f886e701ec281436f89fe094c28d431d82960a040fc41b5836a0c9218dc3c90b390c5620f825f07c21112189c4250c050c460d68450848f01c41ab83188453091c11482a485f709540f942ed805a05b2174c02b02d90b4e072808a85570e9416b83a6815b0dcc22640078152001c056427786ae16e2133c4250b9909962e2843684c7115413a82a6845b087c0f381d90bce012c0ffc08503fd05a610b81688457085c04280ac82d7085c0a6816b015e02ac07080ce833306740cc839c8453046c086804a844f01ec0f9422586ea114c2244223884e0f1421c41f1869a15fc2e341ef89ae0dc20edc10103a70d341bf41c180de11920dec43b08720bb41a384c68377072408182988347058420582990522068407885a2830b0f0c0c24193837a13742b88185884e10e20c0c14507410206033808082eb08f414841738c0610341cd417187ee04b4216844482ab05340fe4149861a0c8209dc25f037a0a5a097c413073504b617f84de821304042b640f380f207ca06bc2e70ae103460d5817a819f07ac0ed40bd896a131a059c21103f9025e229827f0bdd01fe1a5843a80d7072c2b34069869a0c3421083650b8e0c8c047837e80870d5c2ea404188de0f2c1e2834b099900fe1a6843a800701c41ab85fe800314a427a820b085602f40978001008604a401f806d000610ec11b80cf00da04a4215843b046608dc020849d00d6129c3288546808310ac21d8233046e01a4020812d0799010603782e7070203cc07f8091050e074c0b9819d0081000e0378129050e10ac21a834d06960d5403f83c50416131c001801703821922001c003030901fe13b80d100fd00fe000842b007e10ec18c831d046608dc204830f05d601fe1e68069876a0106106806b0c2e) (ReplayFast.packedGroup 6 0x8cc2e881cd07aa0f6c05f80c300da020c00880f301ce040e09e846c81e7007401e8425012217440e6844507aa0f6c05f80c300da020c0088153041e006c0f980c98492147a061c625067615c205fc0fd039e0a5a048c011007a0074041825701220a341198153041e07ec03e80950036123a048c425003a0734130825f0baa0d2c04840ab849204f4107837303e502460c2857103260f5a01ec011007a0242051c4250146111204ec2350139024600e84250086111405180830121028e0818438807b004412f82610086020c01e80918466024204ec4fb01ce083c04e409182a6024410b801b01e50246277847d09e100f62ea834b030a10940e6803d039e15c201ec01d01450046008854c802f02fc22340118a2202ac00b843f050e11740028011084a00740e681cb000a063c2228447052203b407880fd07aa0f6c1af80c9086a0fcc2b881090bd20c3c19d84b7057e0c5c04882d105650046041801104ae097406182330a06147c29485f306e60fe4171835b007a163c2a980cc8187098412f8425039a030c2ea81850ca902ae28881cb084a005c00e806f0146109400e806f039610fc143845d000a0dec0558445088e0a5c1e983db06be03b4311854b020e166c0b08145074e0e941d982d705820b1c1c640c98bda0ffc1a182f6815713d4119821101e604dc0d740a381061754148834304ba13d4281851f019214a200bc0ab0a9a10941cc801d000a0dec1ec8151046608d428885290396180c12b825f04c20a3405181cd07fa01f400b809882a3109400e8511087211842ea85af07860f1c12f8261069604b607e8570815702ac2a684f50422109411a8233073214a400f82570c0502ae2a6801d09ea020c28f8511015614a409680430baa140c1a18596825b01dc212843b06ae140a085c0d5020d0426078864082070fd414840c1828a056200bc0170032166205fc2d90526035410040bb85c60d6c06640b38792146202bc3af019e0ba4025401d84120072016c027015d007627a801d005a080c07f800500ae10942a5814d05860f4c22240b1865e030202bc32f016500b627a801d04060c4c07f8057000a14ec199802d017e1532033c333005a02fa02bc39905920b1407f842509ea007410180050ba2111418a806f06be0f7405d8503023201dc2a0830d05720c94033807d06aa029c00a82d10bd202c40e28057047a0a5207fc2070a2102ee19783268163140c28f809d827a05ca041c23d063501be11f856280d30c34233405985c217aa00ec207003a0504288401d840613d400e80f280a70f24282401d84ba14a41258503084a0a242b1401b8282050c28440058a8e007410180050202006c13d826704060d342128101088e17b4222810900b20e041da81b905ce165200dc01d00360116107851080370074002836b046608fc12e82030a52054c130825f04ae04041a68231016217b402280bb00de006c1c0812d05ce0a1402680ff00fa028c2578502808b098412f834d003616442d8840b072900761a68425003a04dc03480050202014c2ae827b046607cc036809b008a055c0844053826e0d3412b85d50466014a034c209000b0a1c21f8004803b10fc143801d0412001600284f4803b001403481030216097400e822680a707cc03681fb00fa16c200ec34d084a054c1b585fb02a2006c00e844102020e04173809d0816097c13083cd076e0ee415e805305fa026c04c8083090e122c24281c1094612fc15982bb05550af6205810104be0984306847908f6122425084cf01060c0c04c85b1059e0b340e082ab862e0e6c20a81470269089e27884f3008604f41078249044e13ba081c10b02a613d4080826680d3001408184f50a220d34212810104be098412b836b0bf60a2c034840b013a0e04173812d050a005c07f860f02b10a1612f82610c1a11bc24484d501060cf4181412d878604b2081c00509ea040c13dc23d0ab9040e080810304cf10941a68045888e0d8c0224103884a0d342238445021206e40e481010bf60ed42ca82e707010116081804484570e4c06781668277083c2b5401d84c20404104813b06fe0e0420585b506ca0bfc30684890106007404c41eb844610820f2c4b103ca09320e8c4a903a101160228444835f095c145830482eb050c0b9c07705f505c615a801282d30f640b9410b847a0daa081c36902d1011614b8381033a011202cc103052e01641c04105843a1242073c2350a2d035e03c861a808b0164022817109560742040c1bf02e901ce01c80cd018a004c19f82f0800b00142a74067861a0ae4192832106320374033808100e6120424340bf875e02fa063c217016502fe2348217019e07ac042857d045502ae0e58606800b151c00280ab018214bc1b2808d061a10941a680bf06d5030610880b380f20292055c079000a0844052801b0a810296043805f815602a402f857c813b0d8c1a24005800a153a00dc36504cd00162a385330036001403e8087013a085c05280e7028213fc0f9834f04661752052c217028207cc12580c0800b02cc00d800504ce0d940168217014a12d427f40a580ee029405340b3866a001600d8217000a0cc40fd82c501660d7c19540b384ae174203ac02300ea02cc053810b009502ce0138115014d006e00280c70a2a14d42a482070166151419a830d05920d342e385b300da))) (q (q (ReplayFast.packedGroup 6 0x3040008521077a11f42894021846a082414c801f085608d403f843b08720d542a681cf09b5007e215823504120234229802b0b16113422580ad06be0fa4094843b06860d54020829901da00041c78337003e13fc27b813b0715007e076807f0616007c1c5807d011e07ec2ba8021041e0ac428480b105c5007e02382e30a1a00dc00f404180fe010408e8502808301341f8800101ce074201dc0090a5100ae229844d08960ddc2c140218412088c020401f819e00aa009c41d02910026009834d001208f411f828d0466095c0028231045e00ec291850702f205dc1fc80b505c6012c03d80390286007c2a885b5004214fa01dc257001208cc117823100260dec11e823f051a0a1c02984f902f205dc0e9835f0ba6113422f84010806050c01d819480a7004c004823304ae014c00cc22f02f208c405a83f906f60a1c171801f08be00642264021804205c200fc3d1003d014e12b80090466004c028c22f035a174c00cc35f03b5004e004823d047e08cc12b8005045e004c2a4852300a2141a009c257001208fc146828b0512140c119822f046208f411f83f9016a014c28e817902ee012c09982e3006a050c0f9820f0a1e0bbc00a801900260ad429c4053846608bc11e808d006201460bc81770962011601a855307f201ba018c233045e08c4022831f05a612540d58553006101161198051045d002612b8005001203b407b810100a604f4117804504ae001400480ed01ee0404029813d04620a3c07e80f1044202342d18197034a018418f82d30a0604f411783f9006205e4258803500f603340338546806308c405a822f0a3a125402580430061018607680f70202001409e822f01fa0884030860909f213fc0bc83750b16174c229850507de01fc0c2801d0216127c27b84d1034600640484061827a08bc1fc8051096200d404b8133019a050c179807300c2093204bc13d07f208bc0bc80970961014628e80510a35025e01a806f80f602ea029c009051e03f407880f70442095c00285a3032e067c02980558496140a029c0050a9e08bc017822300fe05f408080fd01ee015430484cd08ee05ec0c4809700a50156118822f02fa03b405a8055046202d4117817d01da06b402580318ba6112c03d80310706033202ac04b02f604cc20983aa80a30dd4188402f86aa00ba022c5490a46141c0bc83f905c60d6c274400984120022021c3bf01a100260378008805f0f2c21e400980a20a640048005038e07140df822100fe088c017843b087a101c20683cb030605fc2d185e101b6026420582db098e015425284e7096e0acc0a383e5059500be11082570b46036c06f838b012a0d541a6807f00da088c0be8043045e06b401784390a9e17742a38453089500be219846308ea00bc02240438442092c0ac85070a0a010c2804045845e05bc0c58137008a07ca004c00900df01bc207824680130824004805183360a62004c0090c720024110800504d212b423f829900a2026a02ac07f082204d42ab401180fe10ec21e85e1084e0bac235400984ae002406d80df000a0a641c581d3002201540e5851080ab15042a783bb0b16151a021c4530b15002611080050012168a00ec35508c90026026801d0012072414c401d80da04f4081851e800b007420c82090086055400e841904120014021c29301e20a4402a84250baa1674222834b06aa06741da8570808304b4111842105310046055851e800b001402080fd04be098400e80108083097c130801d04120a640e280118baa01042ce400989ee12c42844005803a10640028011008616741e0851f04ae04f42f8850307f20b8c11784b103ca0c1c004401d847e0072015c02b00c9007600e803d846a14a200ec01d047a147a01dc0330076012c05c82e2803b140c20c8011003a0f3c1e88497078202fc2f6401d88320044119803d04661064002807b0072007400f403d816a007e01c814303ad007608780c4802f13d420c80f3003e005c00e8511013a00f200bc211002d007e12e8529003b106400884f50422007c00b801d0a950566292824b09fd055e10885ac82a30d541e6413d8496092427c40c187960f1426640b1860e0f44322406786b60b8a00ec0790a220d840a6816b004e0b5200bc41909ea010c212800506f6007403380170a51019e0218419000a0dec00e850300ee092c0f981370286147c11e81bf0102057c16c825704c2013c06081f8802f097411a8016803f13d409e801f0832001400884250086054404e80b100ce1064002837b003a0c5429d854100d203ac0aac25d0a51054620c80f30a16097411a803c827b13d400f80430a22140c03b824b030d007e00f823f047a140c0ba851e803f10940218419003a00141bd801f0a52097400b401f883200740218153073200141bd8503002e092c12b801e8217083c2dd4109841e0552083c32d058903ce1f88419002102fe1a180be81d70a4c14880550215039e0db80e680130b74004409d847a0272073c23d03d500260238008813b08fc04e40e3883e05a2065c0eb01c5030e21183f680d3108c03440bf84aa032a051c24f088502461fd83fd05ce0c02044c0890095020e0368186807b1094222801d000a0dec01e8291033a132a01ec5d506960d54212801d0ba21114148829306da06740f5805503a100462a6801d012200f421284450146) (ReplayFast.packedGroup 6 0x140a071c3c706a1037e05c83de81af070c1e485d68187030c28140d1884e0f0c2fd40c784220302028c24300a100160028532806700cc28f40c181ae147a05fc6110a3d00ae015851e808705f402140a38146147a05ec17d01a102e6095851e816b170c28f40b3897a147a058c5730a3d00d601a851e8157075428f40398072147a054c1df0a3d029e0ca851e814b050c28f409f84aa147a04dc24f0a3d021e13583e70b0e090c030407f8182147a03dc0eb01be007203ac42d067101ce0d8860480d306842d14005800a13d2010c021023a18b2033c1e30a3d00ae122802a80c70d04074810680c3018c153405f86ae0e7a01ec21101e20292016c21100bd007624f81ee800f085c2a0803d0662001c03980e4800f15040438217003a01d4003401d8a82085c0a585a8800f01842a08087042e00b400e80170a0e09e427d83ad000d0186003834f005a150400b8087065603f42a7403d818e1502003c54101e2021c10b80b5000d00b600c8532803b08cc08240198282006410b802d00c2007200cc03d005a006410b802702ca02e2030c03d02960064030403d803200b401e8217025a15e414d81fe80c302140fa85a5009500b6091809e80470ae420d81b48033008c0a5801900f2126c10b802d0b4202a2011c2170162008a00ec079014d0066033809b042e006400e829f01ce018415285e7004e01ec0b6401d803a01860f382a10b09007600e801900ce085c0f481250bce009c0b3816d03ea1014053800b0bc5007600c8067042e0a9413a810e8033085c151801d01ce02fc00c810e803b085c14e85ad054608cc04d841b0216033c090801d0a7a14fc29b84250876038c1ab80bd0b3a094c059401d842e16b4119809b083600742ce85d506ae01842a183c906dd018604d841b042e0ae405585df0a0a01f42bd8074803b01fc2a2855100d20ae400e8185093e177c26b80608137085c049809b0282008e0118166825b085c0b3809f004e02e2093c0e70be9049610f81e90549048e0ec849a82430a7c07982ac823b11ac26c403383c200cc0ca40e387b204bc07184930741040611b855481fb0d7c2b780da81cb024c2d440bb81fa040402540b5820615f2044c3c90bd9020e08085e680df05140094051817602d200cc275003201bc18682190106171a00cc34d0466093c121801900a210ec21580890a2d01462c0852a803301bc18f821908aa07a4156863d00a20062044c34d04320f2421e82650466020a037c2190c7a0c7409081e70af2077c04480e50a3601bc2928237023904860908541069a08642d684f50282048c2ff826504660f042ee81f3027e147a091c06d00e217242814121843207a4131811f8466090c08ec34d003d046632780fd02020774089c5e7054d02ae20f80aa813f087c04f40bb842a02ea088c42308cd00b610f802c807b084c01e410f86f6116a085c37b066904261bd835c820f0dec1bc41038246151a080c1270a8d03f6089854681ef0d642a340f3824a151a078c32f0a8d039e199854681c30e1c2a340dd86ee151a06dc3750a8d036608c854681a70e142a340cf88ae151a061c11f0a8d0306127821b01ad027e24d814b013e15ea05fc3af05d900b6090802c817702ec08881dc817702d41538271093502e62f382ac816b085430c40b1843e0a840ff857881570f6415c8181015502b610b809880c70aa40d380e100c6012a055c2b907b2030c03e81f701c50276084854a813708b42a540998b76152a04bc14f0a95024e0a6854a811f0fac2a5407b87320ec2039c399058901be121857680430d2c010404588560112035c26b045d019e24d80a10af5014e19885e480a311542d28498809f10a41a38436809b0f242414045846e1162020c3570472175201ec2af055209cc2bc4017800a005a01dc29102b6058c06981a1009d00de09c855680630f24120843c805709b4035401f887610ac294401981c2022a009c20d03f10026263842903790016002854f002607f40044013802600f400440138026007c2a3827f001208cc00c401f80121634004823304fe0142009c0090466007c2c78012803f0dec004808d04fe08f4018401384fe09f42f980450095002600f82090011004600a8092801300ec026854700e6025c03780f101da0134002808d08a600441c58013011e0adc2dc83430012152c1d1802a8013025c037808d000a01cc02680ed01e2114c008838b011e002403d401180fe0d7c1b8804109b20d0c008400984fe002420e829100de03c407683f1011a16e401b834300ce00040cc805280f7114c0048097083a0a4403780f107e20c3401b806700f5025e039854080f71134225835f07a60c8c307839c80e701cc01dc03b0a9901ce039804d0a8d01ce1ba83a900e6114c2c5827f044a0fb41ba80d9011201ec03780ed0ab60d0c2c08564812301c413b407b81ee01ba039c32b020e0ca2037c009052500ee004803a80570cdc1c785590055019e03f840d072210ec0a8843880c303741b8405380120a4c14880f101fa00dc0e8404d80121572020c309066e0e2201dc293052203c400e807f032500de017807f01cd008618783188013002400fc0050a9d002600482570076096412d801f085608d4246843a803f008407e80f701da007c2158235011a00dc03f8185003a15c201bc50508de01fc21d84390686)) (q (ReplayFast.packedGroup 6 0x1444003854d0bba035c026804f05f20d3406885fb08c6103c25980fc800f001c0028533000213d407980030a9a0d5c0948529006202ca003c0050a66000427a80f30436047403b81f3000e0abc00480050a66047400084f501e6086c00382a5055e01dc07985e704d6016c06280cd01ee034c2fb4007800213d40028533023a006428880770366001c150800b002a0014299821b03e604dc037815c801701dc10d811d03e603cc004c0af01a604aa003c00109ea0014299821b023a03cc15480050a66000427a8077043604740f98003019602d42a6800701c60032003c1a90006000427a80050a66047403b821b03e6032c05a804b0bba017409785ec80070014299800109ea01fc0028533000e002411b805f0005001e001800109ea001429980070242002c119836a8017000427a80050a66001c090800304360a94076811706a6055c2b48540800f000427a80050a6604940ee4003800213d40028533010e01442948007000603a403340038006000427a8007000a14cc04380510a52086c00b82a6800f000c0028533043604940724003800a036c2994001800a14cc10680050a66001c001829f0a9a00041ab807100160f2404d81290a5209ac04885410172161c07680bb00fa02541f081028003001c001800f000a14cc00982a10bce033c14f854d084a095c301801f063e00d4135811d018610640c885d100ea0004288801b0146024c04e801d00da02c403e80d500210006046820b00020d0c07085ed00ca0f041fa80150c86029a00fc035000a14cc08e80c3011a0dcc0f980cd018a04dc00d80e105a6082c0328613002a1802009c00f000a14cc00180c3011a0014299811d01be0dcc01c80c4801f0014299811d0006030c003829f0a9a033c1b9801303e500360228528801700142998007000617b40674003801a000c0f98373001a002c001834d000e043c02f81f300da00142998425048208e42dc85290a8200ac01983e28017003400285330016047c0f9400b800a14cc06d81fb00da01f400380870a9a00341b9835301f2002c04a820b0a2209940f883c1079208cc05480a6801b003c003808d014a0014299801f023a03a4294806b07ce161c2d380bd03560b4c05b82df07c60424006811b0199007e002853306a6112401880870a99004e044800d025d001e0028533000e090c294811d0082007c0028533000e090c294842b013608cc06d8013004614440a580bb025a07a40104023800a14cc06d81fb003e001c12185290856026c119808d02a6008c012804701ba022a012c0050a66036c00980730215008e002853301b6004c04b80bb025a008c085808f0041008e002853301ba0774010c5dd0871007e0028533023e001a00bc42b023a08cc2e64003800a14cc08e82330005001e0028533003e001c004c26b0a51001e00f80170012001c00285330bce1124080811b0c32177200fc009000e001429982a70552008400f8528804300140308532802f001400b8532803f0634080810d03ba1772004c0050a66002400bc0db00b1002600380050a6610940308529001208e42e64009817e043408d80b50225001e0028533000e002400b80be803b07cc03681cd0041005e00280830a65002615382a9015602ea003c0050a6603c42ee8061020214a2002c09f002e08ec1ab801f050e001400e8511043a03ac04f801704760f840248025000e02b42c281f900fa02140a2814100f2008c29d8057005200242a6401d802e0d5c14380eb000a027c11d81bf040e0844024802502ae01f42a0838b08760a64214842701f603bc017801c804b01240fd4017850e00141438133002e0874075809f000e009403e8085020e0454013814103e600b402a809903f214a40a280230a7610bc093402d809207d4294822b008a1532012c21d03f600b408280a1040a041a00bc0170a22009429d82870266027c11e821101fe023401d8137027207cc02a8529085600fc21d803d06960d542a0841d061a10c4111807b006e0b6c0888397026100ee288809f047a03fc0df808d0b6e00ec04081bb02b603d42178068804b005c04f8511047a084407f81bf004a030401f842b053214a407680550092010c02980630461030606c80e70181010e02a8049023208bc02181f881830844091409f850e001410880c70a5210ac11a80c10ac6027a063c287000a0324063413380ee0012097c3430199028605081150af904b606d80cf055904ae00680cc8243086c0904125810a0bd208cc0490231048e0128077015d041e2c28107009503160628502813f027c28140f781ee140a086c10d0a0500d601a8502807300e4281411b8236140a08ac1150a05045e08b8502823b0944281407780ee140a05bc0b70a05043e21f810e823311442a7410b889e153a06ec0dd0a9d033e067854e820f0a042a741058506153a071c26f0a9d036e13a854e811f023c2a7408788aa153a040c20701010186106808680b30834009806103f5012613f854e808f036c2a74009869a17840c280e30c620022019c26b03da011c024820d002608a41178059017a029401983c10bf5040e105851080bf03ac02f836b01e1017e075842500bd00a60738028819b033428140298052040c05740fd85660c5a078c20d053e0462075c0170a6503a611b83ac80bf094402f850281cb077409040d981b2) (ReplayFast.packedGroup 0 0x28533000213d403f8003000213d400285330032))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2051531 : (runProg 5 (evenMask 217) (s2051531,get4 s2051531 0) p2051531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h50 h52 h58 h62 h64 h66 h90 h91 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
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
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u60 := (R (R (R Z4155 u50 50) u114 114) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2051531 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2887,(R u1 Z15 1)⟩,⟨(R (R Z514 u3 3) u27 27),(R u91 Z1597 91),Z3388,(R (R Z514 u3 3) u27 27)⟩,⟨Z777,(R Z2033 u39 39),Z3973,Z777⟩,⟨Z1083,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1083,Z1083⟩⟩,⟨⟨(R u66 Z180 66),Z1447,(R u57 Z3011 57),(R u66 Z180 66)⟩,⟨Z579,Z1641,Z3501,Z579⟩,⟨Z801,(R (R Z2191 u44 44) u171 171),Z4013,Z801⟩,⟨(R u7 Z1146 7),(R (R Z2619 u52 52) u179 179),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u62 Z1520 62),Z3231,(R u7 Z305 7)⟩,⟨Z668,Z1799,Z3651,Z668⟩,⟨(R u90 (R u66 Z904 66) 90),(R u101 Z2317 101),(R (R Z4141 u50 50) u114 114),(R u90 (R u66 Z904 66) 90)⟩,⟨Z1194,Z2753,Z1194,Z1194⟩⟩,⟨⟨(R u71 Z366 71),Z1563,Z3317,(R u71 Z366 71)⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),Z3816,(R u71 Z736 71)⟩,⟨(R (R Z995 u52 52) u148 148),Z2383,(R (R Z995 u52 52) u148 148),(R (R Z995 u52 52) u148 148)⟩,⟨Z1222,Z2824,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u60 Z1413 60),(R u57 Z2921 57),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u91 Z538 91),Z1607,Z3425,(R u91 Z538 91)⟩,⟨Z782,Z2054,Z3980,Z782⟩,⟨(R Z1100 u150 150),Z2484,(R Z1100 u150 150),(R Z1100 u150 150)⟩⟩,⟨⟨Z185,(R Z1471 u157 157),(R u62 (R u57 Z3111 57) 62),Z185⟩,⟨Z595,Z1655,Z3545,Z595⟩,⟨(R u1 Z814 1),(R (R Z2219 u105 105) u123 123),(R (R Z4059 u50 50) u114 114),(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),Z2679,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1531 90),(R (R Z3258 u123 123) u125 125),(R u71 Z321 71)⟩,⟨Z701,Z1818,Z3666,Z701⟩,⟨(R (R Z943 u3 3) u27 27),Z2333,Z4152,(R (R Z943 u3 3) u27 27)⟩,⟨Z1199,(R u62 Z2768 62),Z1199,Z1199⟩⟩,⟨⟨(R u1 Z398 1),(R Z1579 u27 27),Z3322,(R u1 Z398 1)⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),Z3854,(R u71 Z746 71)⟩,⟨Z1020,Z2392,Z1020,Z1020⟩,⟨Z1226,Z2834,Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u91 (R u90 Z1423 90) 91),(R u57 Z2925 57),(R u66 (R u65 Z71 65) 66)⟩,⟨Z557,(R (R Z1628 u64 64) u160 160),Z3446,Z557⟩,⟨Z790,(R u57 (R u42 Z2074 42) 57),(R (R Z3993 u50 50) u114 114),Z790⟩,⟨Z1109,(R u57 Z2499 57),Z1109,Z1109⟩⟩,⟨⟨(R u66 Z284 66),(R (R Z1496 u89 89) u125 125),(R u57 Z3118 57),(R u66 Z284 66)⟩,⟨Z599,Z1712,Z3613,Z599⟩,⟨(R u1 Z827 1),Z2258,Z4072,(R u1 Z827 1)⟩,⟨(R u71 Z1174 71),(R (R Z2694 u114 114) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1538 90),(R (R Z3263 u123 123) u125 125),(R u7 Z340 7)⟩,⟨(R u7 Z710 7),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3690,(R u7 Z710 7)⟩,⟨(R (R Z966 u67 67) u81 81),(R u62 Z2343 62),Z4164,(R (R Z966 u67 67) u81 81)⟩,⟨Z1205,Z2795,Z1205,Z1205⟩⟩,⟨⟨(R u42 Z453 42),(R u91 Z1584 91),Z3351,(R u42 Z453 42)⟩,⟨Z764,(R u101 Z1936 101),Z3941,Z764⟩,⟨Z1028,(R Z2406 u39 39),Z1028,Z1028⟩,⟨(R u57 Z1254 57),Z2859,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨Z161,(R u90 Z1431 90),(R u60 (R u57 Z3000 57) 60),Z161⟩,⟨(R (R Z571 u44 44) u140 140),(R (R Z1632 u64 64) u160 160),Z3488,(R (R Z571 u44 44) u140 140)⟩,⟨Z797,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4005,Z797⟩,⟨(R u7 Z1135 7),Z2594,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u66 Z290 66),(R u62 Z1510 62),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u66 Z290 66)⟩,⟨Z641,Z1773,Z3639,Z641⟩,⟨Z865,Z2276,Z4107,Z865⟩,⟨Z1187,(R u37 Z2710 37),Z1187,Z1187⟩⟩,⟨⟨(R u7 Z344 7),Z1555,Z3310,(R u7 Z344 7)⟩,⟨(R u7 Z719 7),(R u37 Z1876 37),Z3754,(R u7 Z719 7)⟩,⟨(R Z991 u148 148),Z2359,(R Z991 u148 148),(R Z991 u148 148)⟩,⟨Z1213,Z2811,Z1213,Z1213⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z1589,Z3382,(R u90 (R u66 Z480 66) 90)⟩,⟨Z771,Z2025,Z3961,Z771⟩,⟨Z1058,(R Z2430 u103 103),Z1058,Z1058⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1394,Z2894,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨(R (R Z519 u3 3) u27 27),(R u91 Z1598 91),Z3390,(R (R Z519 u3 3) u27 27)⟩,⟨Z778,(R Z2034 u39 39),(R (R Z3974 u50 50) u114 114),Z778⟩,⟨Z1089,Z2464,Z1089,Z1089⟩⟩,⟨⟨(R u66 Z181 66),Z1450,(R u57 Z3013 57),(R u66 Z181 66)⟩,⟨Z581,Z1647,Z3503,Z581⟩,⟨Z802,(R (R Z2193 u44 44) u171 171),Z4016,Z802⟩,⟨(R u7 Z1148 7),(R (R Z2641 u113 113) u123 123),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z314 7),(R u90 Z1527 90),(R (R Z3232 u64 64) u191 191),(R u7 Z314 7)⟩,⟨Z682,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3661,Z682⟩,⟨(R u90 (R u66 Z907 66) 90),Z2329,Z4143,(R u90 (R u66 Z907 66) 90)⟩,⟨Z1195,(R u62 Z2755 62),Z1195,Z1195⟩⟩,⟨⟨(R u71 Z368 71),Z1568,Z3318,(R u71 Z368 71)⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3820,(R u71 Z739 71)⟩,⟨(R (R Z996 u52 52) u148 148),Z2385,(R (R Z996 u52 52) u148 148),(R (R Z996 u52 52) u148 148)⟩,⟨Z1223,(R Z2829 u39 39),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u60 Z1414 60),(R u57 Z2922 57),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z541 u67 67) u73 73),Z1608,Z3427,(R (R Z541 u67 67) u73 73)⟩,⟨Z785,Z2057,Z3983,Z785⟩,⟨(R Z1101 u150 150),Z2485,(R Z1101 u150 150),(R Z1101 u150 150)⟩⟩,⟨⟨Z186,(R Z1472 u157 157),(R u62 (R u57 Z3112 57) 62),Z186⟩,⟨Z596,Z1656,Z3550,Z596⟩,⟨(R u1 Z817 1),(R (R Z2222 u105 105) u123 123),Z4061,(R u1 Z817 1)⟩,⟨(R u71 Z1167 71),Z2680,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u90 Z1532 90),(R (R Z3259 u123 123) u125 125),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z703,Z1822,Z3668,Z703⟩,⟨(R u91 Z948 91),(R u62 (R u42 Z2335 42) 62),(R (R Z4153 u50 50) u114 114),(R u91 Z948 91)⟩,⟨Z1200,(R u62 Z2773 62),Z1200,Z1200⟩⟩,⟨⟨(R Z410 u137 137),(R u91 Z1580 91),Z3324,(R Z410 u137 137)⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),Z3866,(R u71 Z748 71)⟩,⟨Z1021,Z2394,Z1021,Z1021⟩,⟨Z1227,Z2837,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u91 Z1425 91),(R u57 Z2926 57),(R u66 Z87 66)⟩,⟨(R (R Z568 u44 44) u140 140),(R (R Z1629 u64 64) u160 160),Z3469,(R (R Z568 u44 44) u140 140)⟩,⟨Z794,(R u42 Z2122 42),Z3995,Z794⟩,⟨Z1114,(R u57 Z2503 57),Z1114,Z1114⟩⟩,⟨⟨(R u66 Z285 66),Z1500,(R u62 Z3166 62),(R u66 Z285 66)⟩,⟨(R Z621 u5 5),(R (R (R Z1735 u2 2) u33 33) u50 50),Z3632,(R Z621 u5 5)⟩,⟨(R u1 Z830 1),Z2267,(R (R Z4073 u50 50) u114 114),(R u1 Z830 1)⟩,⟨Z1182,(R (R Z2699 u114 114) u124 124),Z1182,Z1182⟩⟩,⟨⟨(R u7 Z341 7),Z1540,Z3298,(R u7 Z341 7)⟩,⟨(R u7 Z713 7),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3691,(R u7 Z713 7)⟩,⟨Z970,(R u62 Z2345 62),Z970,Z970⟩,⟨Z1206,Z2806,Z1206,Z1206⟩⟩,⟨⟨(R (R Z461 u2 2) u26 26),(R u91 Z1585 91),Z3359,(R (R Z461 u2 2) u26 26)⟩,⟨Z765,(R u101 Z1939 101),Z3944,Z765⟩,⟨Z1041,Z2411,Z1041,Z1041⟩,⟨(R u90 (R Z1335 u89 89) 90),Z2862,(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u90 Z1432 90),(R u60 (R u57 Z3001 57) 60),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z572 u44 44) u140 140),Z1634,Z3495,(R (R Z572 u44 44) u140 140)⟩,⟨Z798,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4009,Z798⟩,⟨(R u7 Z1137 7),(R (R Z2615 u52 52) u179 179),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u66 Z292 66),Z1514,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u66 Z292 66)⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3644,(R (R Z647 u69 69) u73 73)⟩,⟨(R (R (R Z889 u2 2) u26 26) u50 50),(R u37 Z2278 37),(R (R Z4108 u50 50) u114 114),(R (R (R Z889 u2 2) u26 26) u50 50)⟩,⟨Z1189,(R u37 Z2716 37),Z1189,Z1189⟩⟩,⟨⟨(R u71 Z361 71),Z1556,(R (R Z3311 u124 124) u126 126),(R u71 Z361 71)⟩,⟨(R u7 Z722 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3756,(R u7 Z722 7)⟩,⟨(R (R Z992 u52 52) u148 148),Z2370,(R (R Z992 u52 52) u148 148),(R (R Z992 u52 52) u148 148)⟩,⟨Z1215,Z2815,Z1215,Z1215⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R u91 Z1590 91),Z3384,(R u90 (R u66 Z483 66) 90)⟩,⟨Z774,Z2028,Z3964,Z774⟩,⟨(R (R Z1072 u69 69) u81 81),Z2435,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z1411,Z2902,(R u66 (R u65 Z62 65) 66)⟩,⟨(R u91 Z525 91),Z1603,Z3413,(R u91 Z525 91)⟩,⟨Z779,(R Z2035 u39 39),Z3976,Z779⟩,⟨(R Z1097 u150 150),Z2473,(R Z1097 u150 150),(R Z1097 u150 150)⟩⟩,⟨⟨(R u66 Z182 66),(R Z1469 u157 157),(R u62 (R u57 Z3106 57) 62),(R u66 Z182 66)⟩,⟨Z591,Z1653,Z3505,Z591⟩,⟨Z803,(R (R Z2194 u44 44) u171 171),Z4057,Z803⟩,⟨(R u7 Z1149 7),(R (R Z2642 u113 113) u123 123),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1528,(R (R Z3233 u64 64) u191 191),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z699,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3663,Z699⟩,⟨Z917,(R u42 Z2330 42),Z4146,Z917⟩,⟨Z1196,(R u62 Z2762 62),Z1196,Z1196⟩⟩,⟨⟨Z386,Z1569,Z3319,Z386⟩,⟨(R u71 Z742 71),(R u37 Z1906 37),Z3823,(R u71 Z742 71)⟩,⟨Z1002,Z2388,Z1002,Z1002⟩,⟨Z1224,(R Z2830 u39 39),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u91 (R u90 Z1421 90) 91),(R u57 Z2923 57),(R u66 (R u65 Z67 65) 66)⟩,⟨Z546,Z1609,Z3430,Z546⟩,⟨Z787,(R u57 (R u42 Z2067 42) 57),Z3991,Z787⟩,⟨Z1103,Z2486,Z1103,Z1103⟩⟩,⟨⟨Z187,(R Z1473 u157 157),(R u57 Z3116 57),Z187⟩,⟨Z597,Z1657,Z3610,Z597⟩,⟨(R u1 Z821 1),Z2254,Z4064,(R u1 Z821 1)⟩,⟨(R u71 Z1171 71),Z2683,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z334,Z1534,(R (R Z3260 u123 123) u125 125),Z334⟩,⟨Z704,Z1825,Z3670,Z704⟩,⟨(R u91 Z952 91),(R u62 (R u42 Z2341 42) 62),(R (R Z4154 u50 50) u114 114),(R u91 Z952 91)⟩,⟨Z1201,(R Z2776 u50 50),Z1201,Z1201⟩⟩,⟨⟨Z440,Z1581,Z3327,Z440⟩,⟨Z758,(R u37 Z1913 37),Z3868,Z758⟩,⟨Z1022,Z2401,Z1022,Z1022⟩,⟨Z1228,Z2841,Z1228,Z1228⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1426 91),(R u57 Z2928 57),Z141⟩,⟨(R (R Z569 u44 44) u140 140),(R (R Z1630 u64 64) u160 160),Z3470,(R (R Z569 u44 44) u140 140)⟩,⟨Z795,(R u42 Z2124 42),Z3998,Z795⟩,⟨Z1128,(R u57 Z2506 57),Z1128,Z1128⟩⟩,⟨⟨Z287,(R u62 Z1504 62),(R u62 Z3178 62),Z287⟩,⟨Z628,(R u66 Z1751 66),Z3633,Z628⟩,⟨(R Z833 u145 145),(R (R Z2270 u106 106) u124 124),Z4078,(R Z833 u145 145)⟩,⟨Z1183,(R u37 Z2703 37),Z1183,Z1183⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1543 90),Z3299,(R u7 Z342 7)⟩,⟨(R u7 Z714 7),Z1850,Z3696,(R u7 Z714 7)⟩,⟨Z976,(R u62 (R u42 Z2346 42) 62),Z976,Z976⟩,⟨Z1210,Z2808,Z1210,Z1210⟩⟩,⟨⟨(R u66 Z477 66),(R u91 Z1586 91),Z3372,(R u66 Z477 66)⟩,⟨Z768,Z1957,(R (R Z3954 u50 50) u114 114),Z768⟩,⟨(R Z1046 u5 5),Z2414,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u91 Z1384 91),Z2863,(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u90 Z1434 90),(R u60 (R u57 Z3002 57) 60),(R (R Z164 u2 2) u3 3)⟩,⟨Z576,Z1636,Z3496,Z576⟩,⟨Z799,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4010,Z799⟩,⟨(R u7 Z1139 7),(R (R Z2616 u52 52) u179 179),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z293,(R u62 Z1515 62),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z293⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3645,(R (R Z651 u69 69) u73 73)⟩,⟨(R u90 Z901 90),(R Z2299 u173 173),Z4110,(R u90 Z901 90)⟩,⟨Z1191,(R Z2722 u181 181),Z1191,Z1191⟩⟩,⟨⟨(R u71 Z363 71),Z1557,(R (R Z3312 u124 124) u126 126),(R u71 Z363 71)⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),Z3757,(R u7 Z723 7)⟩,⟨(R (R Z993 u52 52) u148 148),(R (R Z2376 u106 106) u126 126),(R (R Z993 u52 52) u148 148),(R (R Z993 u52 52) u148 148)⟩,⟨Z1217,Z2817,Z1217,Z1217⟩⟩,⟨⟨Z493,(R u91 Z1591 91),Z3385,Z493⟩,⟨Z775,Z2029,Z3968,Z775⟩,⟨Z1076,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1076,Z1076⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u60 Z1412 60),(R u57 Z2919 57),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u91 Z529 91),Z1606,Z3424,(R u91 Z529 91)⟩,⟨Z780,Z2051,Z3979,Z780⟩,⟨(R Z1098 u150 150),Z2475,(R Z1098 u150 150),(R Z1098 u150 150)⟩⟩,⟨⟨Z184,(R Z1470 u157 157),(R u62 (R u57 Z3110 57) 62),Z184⟩,⟨Z593,Z1654,Z3521,Z593⟩,⟨Z804,(R Z2218 u105 105),Z4058,Z804⟩,⟨(R u71 Z1161 71),(R (R Z2646 u113 113) u123 123),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1529,(R (R Z3234 u64 64) u191 191),(R u71 Z320 71)⟩,⟨Z700,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3665,Z700⟩,⟨(R (R Z942 u3 3) u27 27),(R u62 Z2332 62),(R (R Z4147 u50 50) u114 114),(R (R Z942 u3 3) u27 27)⟩,⟨Z1197,(R u62 Z2767 62),Z1197,Z1197⟩⟩,⟨⟨(R u1 Z389 1),(R Z1578 u27 27),Z3321,(R u1 Z389 1)⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),Z3824,(R u71 Z745 71)⟩,⟨Z1017,Z2389,Z1017,Z1017⟩,⟨Z1225,(R Z2832 u39 39),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u91 (R u90 Z1422 90) 91),(R u57 Z2924 57),(R u66 (R u65 Z69 65) 66)⟩,⟨Z547,Z1614,Z3443,Z547⟩,⟨Z788,(R u57 (R u42 Z2070 42) 57),Z3992,Z788⟩,⟨Z1107,Z2487,Z1107,Z1107⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z1495 u89 89) u125 125),(R u57 Z3117 57),(R (R Z269 u2 2) u5 5)⟩,⟨Z598,Z1658,Z3611,Z598⟩,⟨(R u1 Z823 1),Z2256,Z4071,(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),Z2692,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u90 Z1537 90),(R Z3262 u123 123),(R u7 Z339 7)⟩,⟨(R u7 Z707 7),Z1831,Z3689,(R u7 Z707 7)⟩,⟨(R u91 Z961 91),(R u42 Z2342 42),(R (R Z4157 u50 50) u114 114),(R u91 Z961 91)⟩,⟨Z1202,Z2783,Z1202,Z1202⟩⟩,⟨⟨(R u42 Z444 42),Z1583,Z3328,(R u42 Z444 42)⟩,⟨Z761,(R u37 Z1915 37),Z3939,Z761⟩,⟨Z1023,(R Z2404 u39 39),Z1023,Z1023⟩,⟨(R u57 Z1253 57),(R Z2855 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨Z158,(R u91 Z1428 91),(R (R (R u57 Z2929 57) u58 58) u185 185),Z158⟩,⟨(R (R Z570 u44 44) u140 140),(R (R Z1631 u64 64) u160 160),Z3475,(R (R Z570 u44 44) u140 140)⟩,⟨Z796,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4001,Z796⟩,⟨Z1129,(R (R Z2511 u33 33) u50 50),Z1129,Z1129⟩⟩,⟨⟨Z288,(R u62 Z1509 62),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z288⟩,⟨Z635,Z1765,Z3635,Z635⟩,⟨Z864,(R (R Z2273 u106 106) u124 124),Z4106,Z864⟩,⟨Z1184,(R u37 Z2706 37),Z1184,Z1184⟩⟩,⟨⟨(R u7 Z343 7),Z1553,Z3300,(R u7 Z343 7)⟩,⟨(R u7 Z716 7),Z1852,Z3752,(R u7 Z716 7)⟩,⟨Z982,(R u62 (R u42 Z2348 42) 62),Z982,Z982⟩,⟨Z1212,Z2810,Z1212,Z1212⟩⟩,⟨⟨(R u90 Z478 90),Z1588,Z3380,(R u90 Z478 90)⟩,⟨Z770,Z2011,Z3960,Z770⟩,⟨Z1051,Z2418,Z1051,Z1051⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2869,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z1437,(R u57 Z3010 57),(R u66 Z178 66)⟩,⟨Z577,Z1639,Z3498,Z577⟩,⟨Z800,Z2170,(R (R Z4011 u50 50) u114 114),Z800⟩,⟨(R u7 Z1143 7),(R (R Z2618 u52 52) u179 179),(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z304 7),(R u62 Z1516 62),Z3211,(R u7 Z304 7)⟩,⟨Z664,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3647,Z664⟩,⟨(R u66 Z902 66),(R u101 Z2311 101),Z4113,(R u66 Z902 66)⟩,⟨Z1193,(R u101 Z2742 101),Z1193,Z1193⟩⟩,⟨⟨(R u71 Z365 71),Z1562,(R (R Z3316 u124 124) u126 126),(R u71 Z365 71)⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z3773,(R u7 Z725 7)⟩,⟨(R (R Z994 u52 52) u148 148),Z2382,(R (R Z994 u52 52) u148 148),(R (R Z994 u52 52) u148 148)⟩,⟨Z1219,Z2821,Z1219,Z1219⟩⟩,⟨⟨Z494,(R u91 Z1592 91),Z3386,Z494⟩,⟨Z776,Z2031,Z3972,Z776⟩,⟨Z1080,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1080,Z1080⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2051531 ok2051531)
