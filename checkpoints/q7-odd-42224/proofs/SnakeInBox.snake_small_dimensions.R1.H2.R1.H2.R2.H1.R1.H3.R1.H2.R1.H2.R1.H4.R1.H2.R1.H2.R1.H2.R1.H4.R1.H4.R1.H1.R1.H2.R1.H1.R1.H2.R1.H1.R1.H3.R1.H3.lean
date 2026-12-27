import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 819750800901554310) (lf 778319) (lf 69826572574827)) (node (node (lf 14026940557) (lf 100067638165556) (lf 14026940557) (lf 14026940557)) (lf 62125695672337) (lf 6510288983) (lf 16577650871)) (node (node (lf 7896026205551489900678) (lf 15302418532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7010609527555859234970) (lf 53332690034775) (lf 3358995)) (node (lf 14966841503) (lf 12953575613) (lf 131407277777095) (lf 3408215))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 132505178579089) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 1008925627905638552) (lf 14020102025498287898684)) (node (node (lf 32437673631771) (lf 15436734566) (lf 32437673631771) (lf 32437673631771)) (lf 68723570745373) (lf 8265145767599913156766) (lf 3424553)) (node (lf 123705863938193) (lf 6778691653) (lf 7584161893) (lf 3375461))) (node (node (node (lf 73733) (lf 94568469331996) (lf 73733) (lf 73733)) (lf 90671650296583557193433100) (lf 119311307530389) (lf 1085498367919587536)) (node (node (lf 99516071190675) (lf 12482895930) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 1810525) (lf 14093889002892771967038)) (node (node (lf 18143888236565) (lf 139652204838996) (lf 18143888236565) (lf 18143888236565)) (lf 139101174472861) (lf 1013431976714764496) (lf 3424567)) (node (lf 1351717) (lf 7047094341) (lf 1941613) (lf 3506545))) (node (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1540279456911376406) (lf 1126035161941164210)) (node (node (lf 7822230220957885309060) (lf 14362869846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711688375) (lf 139103053766813) (lf 3350935)) (node (node (lf 6375612447) (lf 16644866148) (lf 6375612447) (lf 6375612447)) (lf 11732696719070832476190) (lf 130307497681093) (lf 3342663)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 139104396091621) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (lf 7046832167) (lf 1827023) (lf 69826438324327)) (node (node (lf 14027202705) (lf 13087703092) (lf 14027202705) (lf 14027202705)) (lf 132504104607919) (lf 53332287332377) (lf 136905708339416)) (node (node (lf 13745439023113) (lf 2031683) (lf 13745439023113) (lf 13745439023113)) (lf 9224218816401005428890) (lf 69825364451415) (lf 3473689)) (node (lf 18143888220177) (lf 12953559217) (lf 9076870068535266394310) (lf 3539287))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 1080978823360118928) (lf 62129856946225)) (node (node (lf 29138736029715) (lf 13893025846) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 1794139) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 2031823) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 53332689952801) (lf 3309867)) (node (lf 7084274890716363292816) (lf 125908377247941) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 204809) (lf 12886179868) (lf 204809) (lf 204809)) (lf 103915728511141) (lf 121510599237829) (lf 1085498367650955440)) (node (node (lf 117110136283283) (lf 123157785346106) (lf 117110136283283) (lf 117110136283283)) (lf 170428463505430) (lf 53332555767885) (lf 1148555360443547838)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 1013431976446263456) (lf 3359035)) (node (lf 55528357404707) (lf 12101532535098593296392) (lf 62129722662957) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 11543273516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 119311441649815) (lf 827477)) (node (node (lf 30238650343447) (lf 16107700336) (lf 30238650343447) (lf 30238650343447)) (lf 16711590041) (lf 139103322218701) (lf 3482023)) (node (node (lf 6375596055) (lf 16644882534) (lf 6375596055) (lf 6375596055)) (lf 106115691405471) (lf 130307497435301) (lf 3457353)) (node (lf 1026919682631049378) (lf 14027432133) (lf 139104396091565) (lf 11543085063)))) (node (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (lf 1333122666856742920) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 136903762043093) (lf 16980598971)) (node (node (lf 10330573011789929414664) (lf 14227767375) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 33539064504349) (lf 140202833862875) (lf 3277083)) (node (lf 106113677910173) (lf 565315) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 14698602707) (lf 111225344864161882050265136)) (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 16846135515) (lf 1139548160517701820)) (node (node (lf 102815008776339) (lf 17047347326) (lf 102815008776339) (lf 102815008776339)) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3522861)) (node (lf 11208532131) (lf 954875284410613892) (lf 131957033582820) (lf 3211631))) (node (node (node (lf 24740152582149) (lf 117658213859356) (lf 24740152582149) (lf 24740152582149)) (lf 6936768500368374268044) (lf 990910679573217476) (lf 2023635)) (node (node (lf 117110136316053) (lf 16644522042) (lf 117110136316053) (lf 117110136316053)) (lf 12282388647) (lf 53332555702301) (lf 70927023841393)) (node (node (lf 103914654638229) (lf 125359358771296) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 15369789603) (lf 3522875)) (node (lf 3557072901) (lf 1679555) (lf 59930162339885) (lf 3506557))) (node (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 8191327264458147414166) (lf 16712130791)) (node (node (lf 47832447049751) (lf 647235) (lf 47832447049751) (lf 47832447049751)) (lf 34638576050203) (lf 121510330736797) (lf 3211535)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 1062975421309026468) (lf 3244363)) (node (lf 1368103) (lf 14832738501) (lf 130307497500845) (lf 12214919222)))) (node (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (lf 32438747504683) (lf 7583965201) (lf 140203773485287)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 136904298930389) (lf 16846250171)) (node (node (lf 10805780629) (lf 15033172047) (lf 10805780629) (lf 10805780629)) (lf 68723570860061) (lf 140202833862815) (lf 3440927)) (node (lf 88521223381137) (lf 1728707) (lf 7047274597) (lf 3473761))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (lf 26941055131685) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 138550679928886) (lf 46732801155093) (lf 46732801155093)) (lf 12685058213) (lf 14967070875) (lf 69826438225983)) (node (node (lf 837756402579759250) (lf 126458065109076) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138589) (lf 123710025212065) (lf 3506485)) (node (lf 11476983971) (lf 98531217821735768159698950) (lf 16846266603) (lf 3408241))) (node (node (node (lf 42334217674757) (lf 131951865233436) (lf 42334217674757) (lf 42334217674757)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 2056371)) (node (node (lf 117110136283269) (lf 1597632) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 139103322218715) (lf 3195139)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705583) (lf 1876069) (lf 3547567)) (node (lf 99517413499043) (lf 1925327) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 3288604689) (lf 131952938975276) (lf 3288604689) (lf 3288604689)) (lf 62125695688749) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (lf 1414164371814563866) (lf 8265136760400524181660) (lf 3326223)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 1612349146718330918) (lf 3375445)) (node (lf 6912663591) (lf 14832738445) (lf 9298240007368015970476) (lf 1572999))))) (node (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (lf 1035927981061849222) (lf 909391) (lf 69826572574823)) (node (node (lf 11879456905) (lf 102266661453876) (lf 11879456905) (lf 11879456905)) (lf 7583703057) (lf 53332287348761) (lf 16712130793)) (node (node (lf 7896026205551422750854) (lf 15436636262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227824150620029098) (lf 69825498701915) (lf 3375385)) (node (lf 1318945) (lf 106115691421873) (lf 131407277777063) (lf 3424599))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 132506252353681) (lf 9372026984762097385646)) (node (node (lf 7748434236364146507923) (lf 12886392886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 1117012018962530456) (lf 139105067180253)) (node (node (lf 32437539397651) (lf 16107044943) (lf 32437539397651) (lf 32437539397651)) (lf 106115557187765) (lf 9371954918371161129118) (lf 3457321)) (node (lf 123708011454621) (lf 5704818693) (lf 7584161893) (lf 3391845))) (node (node (node (lf 1677860873) (lf 98966515908636) (lf 1677860873) (lf 1677860873)) (lf 90673421238059478307651620) (lf 121510330785989) (lf 1085498367919587504)) (node (node (lf 117108257235091) (lf 13893058618) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 53332555817045) (lf 1720444884026638398)) (node (node (lf 51129505521691) (lf 123159664394326) (lf 51129505521691) (lf 51129505521691)) (lf 103915996946589) (lf 8302034753247350751392) (lf 3473719)) (node (lf 3020202019) (lf 12101532535098593296452) (lf 62129722712109) (lf 3539313))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 12617996333166656798742) (lf 1024101)) (node (node (lf 1237015) (lf 15033958496) (lf 1237015) (lf 1237015)) (lf 16711606425) (lf 123709890928845) (lf 3391749)) (node (node (lf 2080595991) (lf 138553766936676) (lf 2080595991) (lf 2080595991)) (lf 11732696719070564040734) (lf 130307766132933) (lf 3375433)) (node (lf 125905692565637) (lf 1679437) (lf 132507057823949) (lf 10200743943)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 7046750217) (lf 1958095) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 12080242740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 5973385241) (lf 17114833147)) (node (node (lf 18143619768329) (lf 2031811) (lf 18143619768329) (lf 18143619768329)) (lf 9224227823600260169882) (lf 69825364418591) (lf 3490073)) (node (lf 53328528777241) (lf 12953559201) (lf 9076870068535266394278) (lf 3391835))) (node (node (node (lf 73735) (lf 10201194520) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 14430150867) (lf 70926084202545)) (node (node (lf 46730922074131) (lf 116560447045686) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136010772) (lf 1558297154291458074) (lf 139105000063196)) (node (node (lf 102814874558611) (lf 16912449615) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 106390194929471084095537232) (lf 3375405)) (node (lf 8265006124671624741008) (lf 117111747289221) (lf 136904835916005) (lf 3457383))) (node (node (node (lf 79174032212100) (lf 13087506460) (lf 79174032212100) (lf 79174032212100)) (lf 97318390243469) (lf 121510599237781) (lf 1085497268139327664)) (node (node (lf 117108525703317) (lf 125356808634426) (lf 117108525703317) (lf 117108525703317)) (lf 170427993604118) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 85837127663781805736230924) (lf 16644751446) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7084401006900703232156) (lf 1013430876934635680) (lf 3391803)) (node (lf 3557138469) (lf 12101532535098593280008) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 122609976631495) (lf 827445)) (node (node (lf 47830836387863) (lf 2031808) (lf 47830836387863) (lf 47830836387863)) (lf 16711688345) (lf 123709890863261) (lf 3522821)) (node (node (lf 6375858207) (lf 138553901154406) (lf 6375858207) (lf 6375858207)) (lf 140200686117051) (lf 1062977070778040516) (lf 3490121)) (node (lf 1026915284114751620) (lf 14832771277) (lf 132507057627309) (lf 11543830572)))) (node (node (node (node (lf 1597603) (lf 2031623) (lf 1597603) (lf 1597603)) (lf 1333122667527847944) (lf 53331750395921) (lf 140203907735783)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 119311441764505) (lf 17114816747)) (node (node (lf 10330573015638421454856) (lf 14228774996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 68723570860085) (lf 123710025195679) (lf 3326235)) (node (lf 123705863954589) (lf 581699) (lf 9076870067985174806694) (lf 3375457))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 1053944579064430763) (lf 14430134419) (lf 111225898279995991730552880)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995749) (lf 14832853147) (lf 139104060407996)) (node (node (lf 120407194820755) (lf 117661971955796) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021037) (lf 106390194929469984315408416) (lf 3375413)) (node (lf 11476967587) (lf 1026932878448541828) (lf 136355549880550) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486564) (lf 990910679573217428) (lf 2023603)) (node (node (lf 99516339626117) (lf 138550948364346) (lf 99516339626117) (lf 99516339626117)) (lf 12819292327) (lf 68725987057693) (lf 70927023841377)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (lf 34638576148527) (lf 15772475619) (lf 3277119)) (node (lf 6778429477) (lf 1794253) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 16712130775)) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (lf 1414164371881812010) (lf 139103053717661) (lf 3244303)) (node (node (lf 12819112095) (lf 139654083887216) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 1062977070777794724) (lf 3293515)) (node (lf 3691307043) (lf 15906480325) (lf 139104127393965) (lf 12482723847)))) (node (node (node (node (lf 78582687194285503361908741) (lf 85772107743256) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 62128917192721) (lf 140203773485231)) (node (node (lf 12013723795) (lf 16644472884) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 123709622493337) (lf 16846119099)) (node (node (lf 14563877013) (lf 15034081376) (lf 14563877013) (lf 14563877013)) (lf 33538661785629) (lf 140202699612375) (lf 3359011)) (node (lf 106113677893785) (lf 1859779) (lf 7584161895) (lf 3490145))) (node (node (node (lf 1122313) (lf 16644243480) (lf 1122313) (lf 1122313)) (lf 33538393350181) (lf 12544200349672429617172) (lf 132507192107185)) (node (node (lf 29139004465157) (lf 139650191573046) (lf 29139004465157) (lf 29139004465157)) (lf 12685058197) (lf 14698569883) (lf 1720445434923434078)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 123710025179345) (lf 3522869)) (node (lf 12013854883) (lf 963883583311200390) (lf 16846282987) (lf 3441009))) (node (node (node (lf 42334217805837) (lf 16644276252) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 1761367) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 1572943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953510069) (lf 123709890977949) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 139653010145376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3227973)) (node (lf 125905692565667) (lf 1794243) (lf 139104127639781) (lf 3441023))) (node (node (node (lf 5436219409) (lf 16644407340) (lf 5436219409) (lf 5436219409)) (lf 7583703087) (lf 1777753) (lf 17114783927)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559979) (lf 9298167940976811344028) (lf 3375377)) (node (lf 14966579355) (lf 140200551866527) (lf 1612345848116068390) (lf 3391829)) (node (lf 56628540203047) (lf 15906480269) (lf 9298226494919463764140) (lf 1597575))))) (node (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 1035927981531652230) (lf 1712335) (lf 62129856897071)) (node (node (lf 11879587985) (lf 12886376500) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 5973401625) (lf 16712130777)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 69825498701911) (lf 3408153)) (node (lf 18144022470681) (lf 12953575601) (lf 135805324288167) (lf 3473751))) (node (node (node (lf 11074183301) (lf 12886147096) (lf 11074183301) (lf 11074183301)) (lf 129204227498147) (lf 1080987069898670284) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 1117015867454570648) (lf 139105067180221)) (node (node (lf 50031738724379) (lf 16107823216) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187757) (lf 9371950412022486253726) (lf 3506473)) (node (lf 123708011454617) (lf 46734412128261) (lf 860261) (lf 3359079))) (node (node (node (lf 1677860873) (lf 100066027552796) (lf 1677860873) (lf 1677860873)) (lf 90673421238059478307602444) (lf 121510330785941) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 116560715481146) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 68725987057755) (lf 1148555360443678942)) (node (node (lf 15944730714125) (lf 125358687682646) (lf 15944730714125) (lf 15944730714125)) (lf 139100905971885) (lf 1013431976714764448) (lf 3506487)) (node (lf 3557072931) (lf 12101460473105837752328) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 119311441748167) (lf 1024085)) (node (node (lf 30238247673875) (lf 15302393956) (lf 30238247673875) (lf 30238247673875)) (lf 12953493657) (lf 139103322218709) (lf 3424517)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (lf 106115691405495) (lf 130307766132901) (lf 3408201)) (node (lf 125906229436549) (lf 5167947789) (lf 132507057823917) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 7046733833) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 13893009460) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 6510288921) (lf 16980599019)) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1548349) (lf 105785658223678075989245982) (lf 3522841)) (node (lf 53328528777233) (lf 12953460897) (lf 8781695141208057757862) (lf 3490139))) (node (node (node (lf 188423) (lf 13892780056) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 14698586323) (lf 111225898279995991999184976)) (node (node (lf 29139004465171) (lf 117659958689846) (lf 29139004465171) (lf 29139004465171)) (lf 12685058227) (lf 14967087323) (lf 139105000063164)) (node (node (lf 120407060603027) (lf 16913129596) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 106389051217826615441096736) (lf 3391789)) (node (lf 1335331) (lf 125907840311429) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 83572078723204) (lf 13892812828) (lf 83572078723204) (lf 83572078723204)) (lf 130304812884133) (lf 119311307415701) (lf 2056439)) (node (node (lf 99516071190661) (lf 126456320278586) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 53332555767837) (lf 1148553160883421374)) (node (node (lf 88521223397525) (lf 138552827412566) (lf 88521223397525) (lf 88521223397525)) (lf 9298023808194401697948) (lf 15504023779) (lf 3440955)) (node (lf 3020201989) (lf 647245) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 122609976631447) (lf 696373)) (node (node (lf 47832447000599) (lf 16913006716) (lf 47832447000599) (lf 47832447000599)) (lf 105565331554456) (lf 139103322218653) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 139653412798566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117047) (lf 1062977070778040484) (lf 3539273)) (node (lf 1026919682161262724) (lf 15906513101) (lf 139104127590605) (lf 12080021511)))) (node (node (node (node (lf 873787397950718084) (lf 2031751) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333122667527831560) (lf 7584096337) (lf 132507192058031)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 136904298930391) (lf 17114816731)) (node (node (lf 10330573015638421438472) (lf 14362001487) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 33539064438813) (lf 140202833862871) (lf 3375389)) (node (lf 123705863954585) (lf 1614019) (lf 1908841) (lf 3408225))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 14698569875) (lf 111225898279994892218925104)) (node (node (lf 29138736029701) (lf 131953610063926) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995733) (lf 14967070931) (lf 2089087)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 123710025212121) (lf 3391797)) (node (lf 12013838499) (lf 1630279) (lf 136355549880548) (lf 3342703))) (node (node (node (lf 42334217707533) (lf 125354795368476) (lf 42334217707533) (lf 42334217707533)) (lf 8707709976289488486540) (lf 972894631594852500) (lf 2056419)) (node (node (lf 117108525670533) (lf 139650460008506) (lf 117108525670533) (lf 117108525670533)) (lf 12819292311) (lf 68725718491165) (lf 70927023743073)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638576148511) (lf 15504007331) (lf 3326271)) (node (lf 6778298373) (lf 1925325) (lf 132507057873125) (lf 3359103))) (node (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 9076770979996205891734) (lf 16712130743)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 1414164371881811994) (lf 139103053652125) (lf 3260687)) (node (node (lf 14966595743) (lf 16913465468) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 1892455) (lf 3342667)) (node (lf 6912532515) (lf 13758931085) (lf 9298240007368016167116) (lf 12483354682)))) (node (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 136903762026649) (lf 9372081034554964132026)) (node (node (lf 7969714099905612644488) (lf 15301640271) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810925) (lf 140202699612319) (lf 3375401)) (node (lf 123705863938201) (lf 1613893) (lf 7584161895) (lf 3514795))) (node (node (node (lf 1677795333) (lf 138548666662936) (lf 1677795333) (lf 1677795333)) (lf 59926672416805) (lf 121510599237843) (lf 132507057856721)) (node (node (lf 46731190509573) (lf 12886425658) (lf 46731190509573) (lf 46731190509573)) (lf 12148056213) (lf 16846119067) (lf 1720445434923434046)) (node (node (lf 981886983952621714) (lf 16644735060) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 123709890961617) (lf 3359031)) (node (lf 12013887651) (lf 1035941177349128326) (lf 16040943787) (lf 3457393))) (node (node (node (lf 86321394720901) (lf 138548935098396) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1540282755513507910) (lf 1859763)) (node (node (lf 7822230220957885309074) (lf 1695936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16711606453) (lf 139103053766869) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 126459138850916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672815) (lf 130307766132963) (lf 3342661)) (node (lf 125906229436579) (lf 1925315) (lf 130307900350637) (lf 3473791))) (node (node (node (lf 82209907429036952849055752) (lf 138550008840236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288702993) (lf 5973401685) (lf 16577781975)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 138001528610971) (lf 9298167940976408625308) (lf 3457297)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 13208364209916567142438) (lf 3473749)) (node (lf 127005338427555) (lf 663631) (lf 1957999) (lf 647175))))) (node (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 7046750245) (lf 1695943) (lf 69826572574767)) (node (node (lf 14027071633) (lf 12080144436) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 6510288981) (lf 16712016089)) (node (node (lf 18143619768341) (lf 16107724912) (lf 18143619768341) (lf 18143619768341)) (lf 9224227824150619963546) (lf 69825498701855) (lf 3424537)) (node (lf 53328528793625) (lf 12953575585) (lf 128108608413863) (lf 3490135))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 1008921229322190992) (lf 1974385)) (node (node (lf 15944596496403) (lf 12214460470) (lf 15944596496403) (lf 15944596496403)) (lf 6863008549520194945170) (lf 1117015867454554264) (lf 139105067049149)) (node (node (lf 10404368998033204142098) (lf 2031695) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187741) (lf 1843297) (lf 3522857)) (node (lf 123708011454609) (lf 97926681115943859833552900) (lf 925801) (lf 3408231))) (node (node (node (lf 139273) (lf 102265050841116) (lf 139273) (lf 139273)) (lf 103915460059301) (lf 117112149942421) (lf 1085498367919390896)) (node (node (lf 117108525670547) (lf 117660227125306) (lf 117108525670547) (lf 117108525670547)) (lf 170428463505446) (lf 53332555816989) (lf 1148555360443678910)) (node (node (lf 51129505521685) (lf 126458199326806) (lf 51129505521685) (lf 51129505521685)) (lf 139100905971869) (lf 1013431976714698912) (lf 3522871)) (node (lf 6778298403) (lf 12101532535097922191368) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 918828892453707908) (lf 12886310956) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 122610110881991) (lf 1024053)) (node (node (lf 47830433718291) (lf 15436611686) (lf 47830433718291) (lf 47830433718291)) (lf 16711688373) (lf 123709890928797) (lf 3449251)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 106115691405487) (lf 128108474179749) (lf 3424585)) (node (lf 810742502000967812) (lf 100344827939109294114897932) (lf 139104396091597) (lf 10470088732)))) (node (node (node (node (lf 1335443) (lf 16107044871) (lf 1335443) (lf 1335443)) (lf 1333122667527847972) (lf 6510223437) (lf 132507192090855)) (node (node (lf 1234000593027235859) (lf 116560312827956) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030833297) (lf 123709622509781) (lf 16980599003)) (node (node (lf 10330573015638421454868) (lf 17047249022) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 33539064504365) (lf 123710025195735) (lf 3244315)) (node (lf 53328528744465) (lf 869299194305052832) (lf 9076843046387410583718) (lf 3244383))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 14295916691) (lf 111225898279995991999184944)) (node (node (lf 15944596496389) (lf 123157516910646) (lf 15944596496389) (lf 15944596496389)) (lf 12148170917) (lf 14832853203) (lf 139104999932092)) (node (node (lf 120409073885339) (lf 17046683727) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 106390194929471084095537184) (lf 3457325)) (node (lf 1306066984232058915) (lf 125908377182341) (lf 136905372803301) (lf 3539303))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 130303739076749) (lf 121510330671253) (lf 2023651)) (node (node (lf 117108257235077) (lf 131953878499386) (lf 117108257235077) (lf 117108257235077)) (lf 1396149973036613654) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 121506572230805) (lf 139652339056726) (lf 121506572230805) (lf 121506572230805)) (lf 9298023808193998979228) (lf 15772459235) (lf 3506491)) (node (lf 6778363941) (lf 12175328519692063703106) (lf 62129722466349) (lf 3416479))) (node (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 9076798002144061571270) (lf 17114800375)) (node (node (lf 47832446984211) (lf 17047224446) (lf 47832446984211) (lf 47832446984211)) (lf 136351657132184) (lf 139103053717709) (lf 3383707)) (node (node (lf 10805829787) (lf 16644964464) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 1044961022799544484) (lf 3195211)) (node (lf 1026919682631049348) (lf 14027432077) (lf 139104127590573) (lf 12080701492)))) (node (node (node (node (lf 1089541) (lf 16912539772) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 6510223377) (lf 140203907735727)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 136903762043033) (lf 17114816699)) (node (node (lf 88520954929301) (lf 14362992726) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860077) (lf 123710025162911) (lf 3391773)) (node (lf 123708011454623) (lf 1630403) (lf 7047274597) (lf 3440993))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1744981) (lf 132507192107241)) (node (node (lf 46730922074117) (lf 16644489270) (lf 46730922074117) (lf 46730922074117)) (lf 99517816152213) (lf 16846151899) (lf 70927023726655)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (lf 106115557138605) (lf 123710025212113) (lf 3473717)) (node (lf 15235063971) (lf 6912925767) (lf 16040960235) (lf 3375473))) (node (node (node (lf 24740957888517) (lf 126454307012636) (lf 24740957888517) (lf 24740957888517)) (lf 8707709974640019669132) (lf 990909030104334484) (lf 2056403)) (node (node (lf 117110136348821) (lf 1572931) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841255) (lf 123709890978005) (lf 70926889525345)) (node (node (lf 8117414157133615939732) (lf 16644833376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705591) (lf 15772442787) (lf 3350935)) (node (lf 55528894341157) (lf 1794255) (lf 139104396091627) (lf 3383707))) (node (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 9076798002144061472918) (lf 17114783975)) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3293455)) (node (node (lf 10671579287) (lf 17047683198) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 1612349146718330950) (lf 3440973)) (node (lf 3691372583) (lf 15906611405) (lf 8855504637150434525356) (lf 1572871)))) (node (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 10994736874783114616866) (lf 123709085556881) (lf 8855513644349823500462)) (node (node (lf 12013756563) (lf 139650057355316) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 136904298930329) (lf 2072701)) (node (node (lf 1269787) (lf 15302516836) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 140202699579551) (lf 3408169)) (node (lf 106113677893777) (lf 5704884293) (lf 860263) (lf 3539297))) (node (node (node (lf 1677795333) (lf 139648178307096) (lf 1677795333) (lf 1677795333)) (lf 59926403915789) (lf 119311307530437) (lf 132507057660081)) (node (node (lf 46732801187861) (lf 13087752250) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 9224371956933029675162) (lf 1720445434923302974)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 123709622460577) (lf 3408183)) (node (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 9224444023324234498218) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 139648446742556) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 1540282755513507862) (lf 1728691)) (node (node (lf 7822230218758660702340) (lf 14228652116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953510041) (lf 121510733455517) (lf 3326211)) (node (node (lf 4228128799) (lf 131956697071716) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 128108474425541) (lf 3211591)) (node (lf 99517413499013) (lf 1925339) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (lf 7583703085) (lf 48934106603545) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 15301640259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 138001260044443) (lf 1826911) (lf 3490065)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 128108608643271) (lf 3359063)) (node (lf 127005875298467) (lf 647239) (lf 62129856929895) (lf 1695879))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x263a4c5c4ff08f11c8e4fb872292b703b416447d1876e15ea386c28b050a01d2385c18b0a651c1e2468a888b0f123453a437d8fa21c2a0a8c7c70e0d01be345806f12b62a144a0865702a2273c4bb41518d16243c4988a8512821c344f88a7d00de256c512868d1316289c40c86910d1e196432b864d151a11444bd83ab07d2054406d8541012205d42928475077a25dc344838b0b0e2834176837d05b12a36345806f12b62a1454f89408e1b1a2c346890f1262289c037895b150a25044c586570e1929f6345806f12b624c4346890f150a25044c58a270cae29f44f8870d87e62a7c22846ed8dda1c3253ec68b151929c643f833f11dd1bc6378806880df1a2c4bb8a25107e01bc498868d121e2a144a0898b144e1a4446a865714fa17b41f9896508a2115c23d80a5009223bc173889f14e22a9253ec68b144a20fc0378a851282243c4988a2713e22a841d48965091a2aa4553868b121e24c4512883f0d1a02c453e4aa18d16243c4988a85128227c44bb868d1316195c22884570d0e2a82555c2ab03421d92554c049061a2a94553ca8d113d2a960e98aa385561cd408a4aa18caa15ac15d89650cd6227a512c68b14492a7e24c897680df1a2c03788bb153e0b844bb4a9f8d1623ba4bdc65712f501be34582c300de2a7641f8a2591de0bac4bb42938cae114408d845680df060c34589310d1a243c54289411316289c32b810500de1a94149885f031623bc4ad833b05de12644bdc54b07d21142149c34712f60bb2037c10503061a2c498868d121e2a144a0898b144e1a44347865713e22a5451283fb0be60fcc2288457153a217c06b80c702b20bb409e806b00de05e41494a9d830624c40c588ef12b6123c2a3852500d601bc0c0829385260e3a54dc17b02792a6603182568dd31ba43914a9785ce25da54ac3ed07d61aca390c7c70e412a4e0f082c0952316a42b64a8f816629d2546c33b11dd2a2e17388ee951310542994a858d162a144bb47718ee20f3a1bec06d06f92a163458a8511dd2a1e39187bf0e112a16173868b0cda227a541c4cd1503121c1d0843a92f725ec53fc3410d6529f642f897b0d660d044774a7b85d620fa53ac18b14e929e61ce843a94ef122c53ac049022929ce19f86b294e324c4487830d06220c3c42f887f12f617cc3594a6f875215c2536c1cd042929ae031825894d307dc1a982c694cf1e7438549858caa153c4c286aa94cb169c20a83c894c707e41634a61888e0ec22ccc59903f2083a52fc661061610b40bb813a94bb07e42cf821094b7289435683f1144d294e26e8a5294b3139424c84588eff180c282863308ba1edc0f7c7d70efd07a60f4800703dd295e259813a8ea71bd43d9875294ab0ea42284a53885a115a528c33b0d5d293e30785530b112936287843108dd292e216845094931754523c54f0ad529160678454948719543634a078d16281a520c291051201d251fc5b70c4209c41358302944b1acc35785d70bce28920cdc19b033a238a51ec357059128d651a807502520dd41824a35844228d251dc6030c5928e62a8856c946f1dbc1e74a3586e60c0a1bdc37906f601d2519c8e50bc223a2518c223061128be0658a2d89e610ac22949fb86ce27ea515c5050d7d28a634586ae944f1a34512c68f07c1288e27983410d5d28861b7837100e9287e3378688943b19b450dc667127d286644d866d1279285e502888f142b19a444a4a138a9a15aa508c345141f076416047178f9e1c5a506c5410a9605d40d44a0b87e60fc43554a098d161aaa503c6130d8d28163358a038cda24da500c69706150efe3388673077d27fe326830493fb0db433d86c693f70da403a47d18f3a1f424fcc26302e601d24fbc6e90e6d1cbe3df872e8f471f3c3d149f58bd21ab24f9c42d08a51b9e373879693e31ab4359868d13151cb63e7872c938b03244f6477b8a6627143bd49ef8bde1ab247ac8f5002927b621780a2917f22fc3fa801493d71abc470833b112127a633885ab0d11279e3ea879293cb17b44f1c57113c30fc435949df932a1c724eec5510add276e27f87478e8e117c376878893b30d5c35f49d7821e1cf639e87d70e05275603483cf0de21f243b749d38cb610fc2b749d18b5e1a224e7c4991391273627986ae93971a2c35649c989ca114a3cdc79d0f35271e2b384548f9b1f344e2c7cf0f29270e2158474938326643dc49bf8faa1eda3d4c7c70f5126f637687468fab1f5c3ea49bb8d2219824dcc177013203fa377c6ef0efe117a4dbc5050a5d26d627986b093671f6c3a0c7c70e8126c63ed87c70f0526be2168660935b07e42bc473b8dda1cea4d5c42b08dd26a608887358e6a1f3c38249a7818610bc22949a581ae0b024d1c05f04b11be63b086e180d21b8437c49a180be01d24cfc4d30a5d266e2d7899a933b17940f0856c933717942b6423584b209540d9823493331f3c3e64997886a19823d2c7d70f4926563eb873c9327001400781ea9323052c0a48057024604844c7c00100d21b643e486f08dbb000436dc6dd0db5263621884789317137427783e093130db41bb834a930f1f3c3bd498589b213a41f0498380020f3c36d87c50ee1260627286aa92ff0cec35641a18f9e1cd20c9c1a1032601d21eec3dd002925f6076848308c125ee27084f507c107ee0fd86050af1134620884d10a65) (q (ReplayFast.packedGroup 6 0x1e3c13f8213121f18d4404c7210f751e3e47482e711310e4e024871d0ec62b8c1e483cb07260ffc1d1850d93e207dc13b8212803700b402480b3132a1d240bb8a630df20f243b6872715c6143402b83a3039a006a286c50d05ce221c445890e8a1b235c46d890e82db27ac02486890b2a02cc08a87030e0a1c240a889950e921c5c4c386e90f2e05b457084cd0a6614bc540843b0292105c20a816507220e8c091812515c6289c51e850d0f1e1b7440485af101d289e05984cd08760e4429983fd144e0d4c4874ae383e6070c108416d8166012408a87090df61c0c4ca81510b2a152c2a2840d09fe0f241e583a315c600c451e8a850d5618f41f6842900ee05b41aa83530df229860fc82ca82db1bec1e4803114c204840b64ae38df601241e483ff07261ba401680e914c20d4c1628213042209f40e189f094c305dc5318a6095c3224c559c2e711c5298637d83c90df209f4029807c93d7193433989ea8df30ffc37c83b8946f13fc28a86bf12ed28d63388673128d289e05984cd0a6610ec1fe839113e128062d5854d13ff15bc2b689a387e6012a487c9f104320bca486c6710b5a1a22485c053082e1bca483c1cf042905de0fb82c6820719dc30c8588813305dc04c810292070cc402f82509203195c22948fd8662268a47cc6190aa616fa387c2230e1e004a47ac47108e619f41de48d98a9e1982452c29d06ee2802444c2a505460f6a435c82915a20954425c3f508ad20a61fb83f308ad206634d87fb06090dd609483750601205e14e8377100f1a5c1814285864a0a1414588069023194c4ff480793f601d40948300900b0a8c18448038cae11523ffc65f08ad16362c6864f0b211fee09b83da8fd700443e447e7872a115a0f6c25504a217642f28013001207b23f2c8dd044e002446e8223044e1f5e008878a8f9f0cc451a4015902200523dec8070f791eae40b87aa8f3b1f943ce4791902a1e423c6c7f10f191e2e3fc878a8f0f1fbc3c347c9900623d23bbc8050eed1dce40687728ed71f9c3b5476990161da23b3c8190ecd1d5e3f587568f8f1a3c51347bf804e29821f0c7ff07c10e5e01c83968763101c1d843bb880e0eea1dec40707790ee61ff839307710f863fd83e08027004c1f0400980120f82008c01107c1005648380148f7b23f400a47ab921a00523cec82900291e4648580148f1b229400a478b91b200523c3c88900291dde47c80148ee7240c00a476b909600523b4c90100291d9e48780148eaf21ac00a43db87b600521cbc39700290e661cc801487a30f4400a4395872a00521cdc39b002900063ab80008eab1d5c3aa47138eae1c4a1e7c791079d01a63c880688eb31f2451b46d98f921b6200dc75900351c9e3ac87268e631d6439846e38f8e1b8a3a5c7c70ecd1bde3e786f68dbf1f3c36f471b8f9e1d2a255c79d09551bce3ce86f28e331e743c347018f3a1daa03ec7bf00f91bfe3df87bc8dfb1efc3d546fb8f7e1da20d7c7d7035d023e3eb808e89571e3425546f78f1612aa1f3c77707cd0f3e3b983ce835f1c6c0d7416d8e3205b2047c701011d01f637e807c8de71bfc03e46eb8df601f2034c6f700d11b96379806880371bac00d46e38dca006a36fc6e30035000636f800093230c544c8477f8daa1dfa521cab3148527c601689f0946b0a7451a476f88061dba547c487151d296e1ca8a5a947f102c51f447f88fe2b824bdc4e312f526161cd898495670a345614a8d8ce62a32513c42d144d29861ca8a6094230a64508460d88061832286c4010a190e9e1c883a6877300c41dc43bf88162aca1d8c397077d012e1ca83b0806700cc0254429880a10a2213c405084d10962028424820700d408140ff806a03fa080c0350201081601b82048c3f102c30f4201806e0802291c4090a450ece1ca83b28c43102c31046238816188a292c4090a491486204852087770e5c1dd462588161892101c03704050ef61cb83bc809b00cc0264ab184d62ac24dcc03513712b86076845e8deb1bd40344adf8c9e15c256ec0ed118d1b6636c800095b70e841e349f983f208423a8c7590ea11d263eb8748810b02144fc4ad98aa206fa56bc3ed01152b56147828700e91ec611183028e1f1a6418146db824e000436d870e8edf0f3c306876f0f921ec2569c4b1095a1b22568c3f707f20952567c6110d8d2b361f583f70c8d2b062f2857294870c9c5218ac08a1706ec33045098a1614244ea4acb89fe14aa521c69706d60c9c1448a4102520c04182865305462ac436347b38c26190a3a9c6190d8d11de20484050a9111c6238865108ed0d861b0875300d11bd63d986f4860f184c5218aa686030c1c32c83009593074c43a4ac7896212cc1824ac59192235428288c695870c94560c36b071d2afe1ce8572957b03cc2394abb8bfa1af2366c4af095a11ba365c6cd0c9a1b2a55cc4150c6913f62a6858889f713f41e984fa956f15345534ab581c613fc2394ab38a9a153c3124ab18b7a08c2557c223037d1406280845c955b1b4c35f47c580be06640ae475b8f8a1d6a554c0ed02212a9e33b86130b112a962cd83b707861e0e22e81ef0ec51b9e37387829543193454fc5e70d552a3624a84728eeb1dd41e74a89852e0cac1604a7d8ce225b253ac4f308a5289e26e84be944b105c1e44a0d88aa197c16049f78f2e14ca4f8c0e901ca) (ReplayFast.packedGroup 6 0x90c0298057043627c416447eb84fa014c12247dd8b4e08523acc66d0eae21bc0e580210e7e1c143b287d912b6298c51e82c70d7e1af4499893901c607c427f85fd00921d643578341109e02c42c38935092a15123acc6550cae1934546847908e6162c49a83b508f616b4532893a80431d5c437830f12260aa40d0871b05560084058884e8eaf244c19f8b0b0fd5130e2448527031623ea1f1c0090ead052e008876882870aa416182ec80372c8c0a1835700de1abc186801b05ce0d04447814b10c1006e03786af061a237c4338885068e006c57241439646050c173888f10c20f8c54287590d5d0f8e1738861111e0f8c44984c3113210e43acc30d0682052e421801b8296122c00d44c385ce218413f84c312b6298c4f58af9112e12544f4854b0a8a1a24575840d09fe165457d44c385ce218413f87430e821bfc3ed86bf09fe15142a3814b081a0d043ee43e385ce2184447848907c6226421c830d0682052c5134439911a1acc35785d70bce29da1f1c2e7111e1224430888b110e1fb413f8b2107c6256c5318a3d058e039407481f3009205b42d3841510860d0435985c10c6a1eec37f874b098629940c786f887c70b9c44787430e8a1d0437d8a670f361f6c35f86bd0a0e140c3008439111a222c44387ed0316063c42186f106821d6435783e30d1a29de34781eb80260044004878682872c8c46f87f910ce22140f58a850d5e0c341a3814b0916050a0f5c1eb11c6237c53b88e9160e256c53188e1162a239a583c88510ce1d043ed86bf09fe15140a583470d661784582c66911c929de43388df04fe29dc4ad8a6311c2239c24a85a713d2152c2a28aeb081a13fc57dc635137e1afa53bc86704fe22143a187410dfe1f6c35f84ff0a8a151c0a5840d068e1f7658286b283d7221443388df091207ac54286af061a0d1c57d8ae483d7219c44288df09122c3c46e87dd11d207ac4ad8a63058e27ac47381f1121a052c1a386b30d5e175c2f386550d1e002458341eb910a237446f874514ce2a3c53b8849014a0d1c0ae86b30d5e0fec2eb85e10cb21a3c1608013001207aa3eec8db11ae1fdc13f8b210fb92c3e46e818b10920d1c35986af0d1a1a3c0378b2511d2179c584c013002200243c547dd9612256c5318a3d058e03940f980490b4e105458784c30dd21bfc03e8215047e18d2261c41509121e6438487dd0a6629dc35e84c3099202dc300898296131d0c3a286fb14ce2c22592cb2104fe236c46b87f7030e063c3708b2512b6298c51e8aef0df2042c0e685a714ca0854593c7270ed92c9613f88db11ae1d0c3a086ff0fb61afc35e85030a5218043ba85cf0b4e18d2591cb23110a223419f8a730d5e2c2c2ef85f30d1e004c008878696470d1417387d78d5e1a3c35985f30bbe237458580130fad2c3e0248a3d01d2122457786f9016e04545878a64964307dc3038b1f858e26cc35e4b1d904a0b9c40f8b1b8cda20ba58cc61307021b1a010c3410d661abc346868f05ea047c0ab815900420fec00880de962f034c0628790962b12544864b13882e01f2588c6550d892c3e37d8708961b10444ea4adb8b4a2b6a585c6af0d661a3434785f300112c263cd84388eaf00440098756960f16b42f3858f0022004c1cb4439891201242d3841514ee0f2c21c8532960b169c2e0863496072654531416d83161334244816d151d2c0635786b30d1a1a3c2f98af695ff298c4ef820e95df0d5c5778a3c95fb004c008879c9233004c00888be8ed7004c008876a91f702cc08a810f007a010c47d84cd0a6610ec1fe839115dd23ee47d891915dd2bb6024848d14c91fae35786b30d1a1a3c2f986df80261faa05ec0bd00ae0e8c02081cd0dbd28de0fb8aec8947128c25380490a8e169c51b82150e4e1f820a5ca7d02960c54572414b94fa052c5724ae18cde1b220a5c9f7016611ec0a580ed15fa2b84326866f0d5e0cec44f804915d12b8657e804901da2ba40888a850e061abc4ca81ef0676256c23f8ae1113d2bf6076804915d2044454288ef0e0619bc4ca81ef12b611fc570c351078313fc364414b88f62be424a8ae115f601240c584cd0166045438187050e1205444ca8717130e1ba43cb814b087614bc29980530722100417387ed07812bee0c584cd01661fdc46b88db0092161c38187050e1205444ca8717130e1ba43cb814b087614cc02983c187822b8c534899095f32384173889095ef004c008879095eb1c0c38289950e2e0b1c0bb814b03e6014c4c84af38432263a578c043007a2654577c2c702ee2bb60f989f095d717042e486b311ca0cec44a4143944e23ac4ba88d110b6226c19d80b30092249c48486af0cae01bc57480ed0286252a574c1110e7a28f20a1c3570166012407188f509fe1afc3f087d9137a1d443768987058e05dc17a811503e6050c0c489f115cf0e8c21d4a2794fa289c572c84315170b9c4244a7d917a0b9c4414a27803627de47682e7113906163a2871908c1006e059801b01da0614381863d809204420c2c0ed132a07bc4ad8a3d059611fc1a88a8503f213fc0c2866f14f906163648a8b113d05b620a815113ed006e05989eb0d121654024816d031606140c48ae10a96103400d81110e061c244ca86ff147a2a1435585c10c7a1e3c1c9c27f0c69006e20680490b2a0e4c00d8357058a2a1435585c10c7a))) (q (q (ReplayFast.packedGroup 6 0x2e861a088bc973f159c46183a90042220c33388d30d1a2e744238b9f08921aaa5cfc1c11192199c46989e90d121ab4466866f0ce60c3456288c709020edc22e87890e760aac058882305d622f2555cb951106199c46988d11186296452988c9173a2e7c2b8856b038216ac2d788cd119e2e8427784f30042211c3468ba508aa11ec24e84910d5a208c463830d009202c41db8aab14c92e96441866711a61a3427987f5085610bc46384811746220c33388d30d5a0d2c17082eb1142208c5cdc0ed17352e8e0ed81e307b92e8622b86570d552e7e52988c30cb6153c5c78456973b230c2ed85ed00412e6e0fc8b99876e06125cbc54d0b1d2e565c888d09727038c27f88f497230b9c45e4b8f89de00825c6c4570ad21ac25c5c30b06060c9c09d4b89917a0b745a14b878ce612444d547b185461ec25c2c2a502560c125c1c6890b5a0ef25c0c17d01fd2dfe0b880fe96fb07e4531857d16f71bf43a14b7988a62dde01383b296eb200c1f88900807b00f4057811496e708b40df4b71853e0a841ca4b03839e1664581871c96df03445444b6d8d92195c23749bf8d7626fc316461b8c361b1a5b5c1f90af217f459182c696d305443cb4b678b3e0edc1e4840d0c822d962fe857696c70a3419e838e96b32adc3098b5896c301242cf81f914ba2b8c1658213039a09f44f84b5f8ce2163c2c48b5d84de08025adc673092a1a225acc4670d9506160c282ca96af210c19e886096ab0d0c06282c08efb1bec3be4b5385360a643c84b5186ae28ac4d9895a969f0d5c5a6ca63136614a21aac35506a61b925a5c435053619825a4c54d13392cd60748b34968f184434986c4968b0b141094b43862622125a0c3570d79061e0c380e902252cfe30086bc967b0ce419b8840967710c43304a6d807a29b259cc1c303e6083a59bc5510ae12cd61aa82c88f5724b4009800900221eaa36fc9130dbd2bf6347868d105a002457e4b338bc21aaa598c68d0d1e2b22597c68d0d1e052e00a814a965b2b242f388e88313010c0c48114802b17842f689250026002400880148297257c48f85e7002600240a54b2b9132178444a4b198bd22c62594c8790bc221d2592c68d0d1e07aa3ebc7d710cd2c8e1a886c695fb20b4346868f15f900b6016802b02252c7619d834710912c662f7895e962b0e641cd8660961f17bc35846f3831e1bca0b0c15f02c21afa479c40308021aea379c0430506106c379435b8a0e0d6a1acc3590c0e1af200dc01b11e62c3c50c435b86b61afa587c8b705b623aa584c9bf0c5d2c1e34685db0d6123ce00d88f311560b8446f4b018682213a36fc0090dbd2bee2fe86c695f313fc22f4af7868e1aba479c66d11e52bd617088b295e30b8445e4aeb8e6e1ba41784ae590ce0b844314ac991ba2c22546c49511c11dae004876a950b19bc33a88ba94ef072c56447238e460852513c1cb05e103f607e847493ef15cc4c38a789233246444049eb9122125444949b1816613345478705130e2a0247dc6b30d5e175c2f3868f0f1923ce00d88f311f62466170888491f70b74479c88105ce228a400c5ed0bb607ae44681ea8fbb16dc30f478d9152004c00480110f191de60f7870281fb03f4291846e8eb31e6c3e0471184fe219a37ac54d0b5615b2375c5890b1e09bc31046e38d7626c422e463d85c22092294c6030d79006e00d893f12ea19b44fb44d18776163a261ca670c79128e3a587ba87cf07c410843a58b5e190a00dc01b05f32344106c8c50cda29f2010c0091231006e161801b11d624f40108357150a1abc19d82ee804323ac010806f041a1aba010c02112de06bc106c33b143106be49486b30bae179c03e81098d1e1aba034c33f0bd21aca010ca19127a20ec034887b04fe00844ab892906761abc359868d0d1e01f42f683ed12c2152c0e784a280fb002457b4069867e014649480688043249c409890900fa014442d834100421704359407d925221ec19f806996162c0202cc0690dea1ca4388821f024e0be202ac5030a0e2752028c489062a02cc0c584cd035e2bd40878af10229008613f8b210912249c4098909004226543ea8a3d058e1afc35e80e503e6140c3008051014a02dc083810902ba2bbc000804f08361dd403e84c90f3214ca028ca3d01ca12240288aef039a0162028c27f0086063c20d81150e1201f402a80511305016651e80e915de1b8401e87750822132402c83a50dc60f9a010c27f1642249c40989090042029405580b702ba055c027811f09861cfc38d82f90436087400086dd0419130e51e8aef020e042420d86ea841b1d0c3a087db0d7e140c28387750dca1044021818f00f900863db870304fe2c8424489271212130c0e681c30042063c57789f10e822ba43ed820d0d7e14a431a44c38e3a0bc602487dc835f13340c58b2109121c0c3bc87930986134429785330e82140c3ed86bd0c02141c20d89d480430454087804313e1006e58e801b055200841ab806f0d5e1aac18685c10cda2004479891111be1d5c43783410396213c05882ab0e661cdc39787eb035e09fc49d85e1142d06be1aa83530dca0914121805705e2086c36e89f1011d050e10d81ae8043050c3ac806f0d5e1aac186833f0682170433688f312222504437884f0cde072c010873f14c624e40bb88fb04fe2c6449d48fb81620aac39b872f048a) (ReplayFast.packedGroup 6 0x9b40df4bc58bde272a59dc6950cf22cea5e1c31505e92ee60098bb8978310d404984be977f004400480da977b072c40e887710e22eee0fc8b909773004400483e1054e2c525dbc34313492ed626385030a5d2ece20a852a81ef03dc3408bb18926270a5d7c6770c3a0dbc363425f84be096c2bc4a078cee281a5d6c5a914252d262d48b48975713d42f386b0974f067c5d34ba98c1e154c2c54ba7832201d25d2c4ad15a613443624ab78b522ada5d0c04b07aa09925cfc42b0922114a4c7c1f703e6263a5cecb6902252e6e0bf80fe972b0a342f2856b0ada192c0f183e900952e46076848517312e3e33785ad0b212dee28a846f08e2195c2198aa781fe05f436448bf85320a6c45f45918c260c1c55385910aaa2d961368200968b1afc4f3852e963f10ac2488673170e270c465817f08a612b42914b0996121af2586c0ab016e1b62251c63509460f2a578c6ed0e4e2d140894ac5814e1b72555c58f0b1207c42fe8b1e954b132c2954a7d8b3a181431946078c0e18044ea40e1882a166c070499f8316267a3bec77d079528ee2cd83b7079127762d789dc93af0a7c33f81ff05b12356338868891a715442b7856d0bda012a468c4150a61233e4eb82c8919711d4237817f012203fa464c6f50ef31de42b548c78f4a1d8a461c42b08a122862a9866090cb1374229441b88362c32132c5af0ad60fa4325864104ca18923fac0b10b0d0efe325864104ca0efa3bfc3b508c51de6014804a8ebb00043ae473d882a169c31946e38d1e137435744d186de187a261c5770f5a1c6422e40e18daa28ea06ec0dd000a0382106c68d0d59059e36a816c8213124434440df85961cf408840cd8b562d6a060c27f05e1027e39382f080432e5444186670cda19ac46988c51196008404f86550aba153c55286aa813f220c33588cb0cda231433388d311a203044118109119e235406f809f019a07040e58b6510ca17bc2b88027088e22fc04a8660819b220c33588cb0cda231433388d3019a21942f786e309a10336441866b1196008433688c50cce234c06088230212233c04f80a504fe0bc438f81a105560c343bc4021910619ac465866d118a199c46988d10182208c08488cf11aa037c04f8021173a17bc216868f10ca072c13f80cd0cc2025445f83af004a15ba066c66b119619b446280c11046042446788d10a9a2aac466847b0922126446388c9076e01241788b2714c90086441866b119619b4462866711a6037c04f820d0986079c010854f154a29cc45e4021813e037c33688c50cd6232c10688bf012a025c33388d311a203044118109119e2354461856b0cc20ea4347868d0041030606f809f0182220c33688c5019e030c45f40c181be027c06680c1117d042646888c302122314332866d0cd2234c44188cb0b5e059c4ed410991a2037c04f81091106199c33588d3119616bc2f084d1041a130c0f386e3867e22f2261c109110619ac46588d1013e15b42b9844d155508361d780250ae5042606f809f0192036445f40df91a2130c1068109119e037c2ca800f013e1fd45c888830cd6232c2a885ab119a1de445086e3088a113c27286a7154a15c44648ba3036a2194330827f0ce61dfc24088c68dc716ac46686ab0cae01bc3458b650c06159c228847b0922126446388c9158a0edc36a86e29143037c441866b1196001c007809f0d52158c5ce842d08a212745d080da8ef313442b285db16ca2a94357410981be16bc465866b0cd2220c4628167118613442f385d7154a042400944d18d5a1acc3468aa481bf22f406f882305d6234206fc0df11a1130e469866714f9037e5cd88cf11aa041404f84c3117a001c00786890922037a261c4c315e22282087c45f0ef2043a261c8c7171e027c05280ed09a2130c3a244d19736233c46a88c701da1fd416581f103f223342aa84d081bf0b9c06f48d58cde19d4338867311aa228446688c701da16740fc860305962dec2bc4b9b97362e7c4698105000e003c04f88c3174a231406f86690576276c4654ba597362e7c469809f089a2e44441866b119615442f0856a973f027c33286670cc6231444188cb089a15440ee856e97372e3c5cf88a10d1219c433988cd1736231a5cfc6750d112e3e246848511a223245ad88c696cb230c347868d173a29bc0104aab8c9e1a22552c8c309ba2e3a543c66f0d16198217cc18b021d027e04f82f893b717843568a5b0caa15aa460c7190f591dfe20a866f0ce6235446383b70efd1fce27286ae8f3316dc3564361842a2a1c08941fb8df61e6204fc8d1013e232c3358a7c82cf0cec45e409f91a21fd45ca88830cce234c555839d075e059c21684dd0d1e273c229847b093a124441188c70776027c46681fb1666233a0fdc8c7076e232420a859b154a0f0c27f8ac50ec619bc3d28b650d89027e441866711a61a3c3fa86710a9a16ac2c7866103e206ec5b882a71142027c07684bf13b60b2a0b3caab07522e54441866711a6230c5ce80210d1a059c22186aa82cf230c55583a90042153c5ca88830cce234c3468b9d11a21fcc46089cf11922e7c2b686f50b2a16bc46688cf0d5613cc42388bd05c21ab4450833f03f221940e5827f041e1c7439289950f4a298c16589ad03f6059c3018361031a011c4854b9f91a22e54441866711a6273c4618aab075200845cf84f3160e)) (q (ReplayFast.packedGroup 6 0x1c3c3d882a31532088c1808657025205346268c4485fb076c2f88a6e829b1c34435814d071d05ce626822306620034127817304ea021414283ed02f22b5417e82570382076c47188e9104a23b447285c70b420bc420a8a81121d0bf60b9800d049e02141f6817915aa0bf41118285100a2dd41988365102e313c151855503fe0dca1b2c00d000e28c41bf85c102e6093c04283ed02f22b54111828504ea0d444028c4d11c60d944704805885612440a7436591d20d9436b88ec86cb0d9434ec627188d0fb6111800d000e28c41988159100a13c4009437f8bba26821b2c4150c6a1edc4ca882512b6228a0b9c24f189a2dd41518a99044600340038a3106620d942ca804d04aa09440f685c10aca06c40db85b106ea004c27883f302e60fb4036808b174e0dfc184866106e60534215837708b20eec2c985fd11c211ec0c18c1911d22a0447184150c5a1f0c3768825114603b434e437f8cae1a1c0a7417393f60dec1b982fd02b205cc0d543738cc228fc1b943758d3216dc33083738b2610ac1dd424f844600340038a3106620a8c031805f002627ec1bd8557100a1a640bc87cf06fe2f1c138824f0b7d0d965ba82a31532088c006800714620cc4624881706ea0d941b9807500be240c0f681b1036e1a2424883bb0b1e313e4708bfd91c623a45fe88ee9893001c02682a31532088c0068a3106620bb41c389fb00be09540f68c4901153136006800714620cc434884f30d62312e2f985df002531261f6842496eb1944342814e83db09542f581ec953307645db49a18be2004a294c8990a52225a0a7c223001a001c518833105462dd40a781db0aa22f1c54c83a900261774402825702f2268254cc55103b611442b884f10bba004a0a7cb75044600340038a3106622fa454c845109e2053c40280129533088c19882a3001a001c1d983f307e20fd454c8255036e0214131828502b20bf40bc86610cea19bc1bf4b75844600340038a3106621ec438783010d222dd427880630252035c22883f304aa1c346224c478b4e16944af4c45910a310e33388ec98830b844714497892e0eea61fc68b187b1ab41fb86ae80cb055c0ad807f00c930ee1ab82c698731374277878c986f148c0358175006700cc08e4c358162161c39ac735055528c6198812f0d362224518480786d6201a619c3af0ffd30b632483ed0c8523ee1de8478841b083461688fb117110ee265843a986307741604367831e010c089422b8d320d9c1158302985f19543644acf8d262b3a106cc25110208346144c2d984a199c44048058d322012611c5d50ad9083627084f5184608343c64c2b889e15aa614c6671171308e1fb8c22984f1a6c0978304984b0b9c45b4c2389c2175c3c64c218bae1ab255ec43315791a76024811287bb2c541ee83db0d39307e0e881c50db92ebe33b858d0b1219542aa89fd175e08023d5c5e30baa1eaa485c66f0c262804485854d000e2d942c54beb88a62fac5f449078b4a241a60ec42b1356232c0bf8be9000a03fa60dc6730d1130660cf88ec982f0bac4764c15825e056a609c2270bb2183c2df4c1194f61a22607c06f17ef137435548c98ce22322132c5e304c91df6243877c96b31a545ac4b7387622dca09bc00b026d272621589c896af155c5ab4bad880e102c2c64ba58daa14a25c1c59f181d1df62d0877c96b30f7c5d2441b87fa106a4c7c02f131d1426200850880ab100402a477b89161dea2c8c6770b21234e00388d2921716a45ac40fd8d0203f20c6c18d12151c3e151870e94fb09ec53e43078cee0c1a5b9c039170504de34d8136952315345484b5785462dca5aac29b16a91be601886f8967b1a045fb4b298bc22eb258ccb3d16ad00562ed801491f32c64594486d8d2623e2081c55302050f8e43683e280fb24a403e48bf852e22fa1d8c03907610ef601c83bc8ecf24c40048766981f297459383c8981b193c4ff4c0b8e4e083a5d0c1e5174215aa604c2270611301e2ef86ac980b1b5c3504a8581da120c17c43c3882a166c1e14a7b8cde23bc337867112da2a140fc8673129e2e4453d47679262004c00887669033130c4484231927a10ac4a54137826e0a94007800507be20641188308980707bc2304c0181aa031c3c349bf8d1a176c35646078daa171c26784c50c0e26fa5ffc75710dd2ff626188e6919315342c486eb07aa16dc46443bb80720eea5fdc341150713d435944c38b36180c261477b831613343bd80b315052fe64cc86a097ef10cc07d84788fa30cc4095815a8b2f165c3e84bf5882e0f2a5f9c02700952fc636986ba95031b5c471477d874210543be8a8097bf0f545ef4bef891a105436b87cc97db1b1c36281810a412fae27884df00112fa622a845307e20eca3e6c18b09a614cc3e686a097cf196c22b4be597ca2274187887c97cb0c4c18b886097c70fcc3254be186ae28aa5efc3df09f12f7658e86ae97b71a4414b832f06092f663338bd78cc622525eac45308a203241ca423184d208c25e9c36f17a3185c3634a5b81da0d5c16789b314550df620584090d8904361be810c859f0d5c16741158bc2296c35686550ae100fe01f81149393123c4e44bcf853e0e5a05fc0bf016220ba426c31f11d91dae426876a89870edc240850509852f3649485db0bda01f25e5c9290bce175c03e4bc98092123408a4bc784d2) (ReplayFast.packedGroup 6 0x137c27881ea91431a344504b8d971a2c1c6444c8d8aaa323265cc0c901b22c5265bc12b014532ae65586c8996b13bc64c4cb3804e15ba658c33f13dd32660048013193132be3498695002529161d78a44995b147c36547538d261d4a655c51f00e9016e2e7805b048932a634a851b0d9d329e34b8b84994b0ebc0f1857099470b7c45b4ca18bc6175403e4c9f8d2a146c3624c9d8112109a641cc8310b5326e2f885dd00f93266008879c992f16bc6084c9580120044009876886670ccc3564b978b562e5a649c68b0d8d32460448642991f1a546334c8d83fe163a645c8d918cd32263478c66990f177c03e4ac785522b1a642c93f06262312641c4e109ea01f2640c5db0ae131fe465845498fb319c63dc69311b131e60c5884885b313bc635429d86ee0a7416c4c6d8bda31b263bc69518eb319c2b74c7382ae056c0b8807f035531c627784dd0ecd31be2198660979f0a845e74c6d80120044009877698d7004400480130f7931a600481e698cf0ebc1d483e10022004c1ca4c658022004c004877298c713bc2f68a0898c315443304c5f875217c42b949a189e2268262ec6af187a137403e4c5b881a0f2262cc697053a198262bc3a908ad2cb647485d71659315601a803908e9314e334887498a301bc4e64c4f926a13b4427498d8a362632626c36f189706c41004c498c26162a620c3bd11950b5616a89c2983b13bc5644307890a251a0dbc4490ae615ac0db865d0a9e00441f0800916290b4e183861305a6163260cc42b183a11d2609c65b088615c25f5c459177f158c3554b9b973611ba402c2e111dd01c60388804807701c401d436580e20d925dcc07117d52eb60388c4a86ff01c41bf411580e204525d3c071177d2e2e0388bb896ef01c45d349db80e2276a004c071001100460388010961701c4585470d80e21c32142c0710509004e038801286f701c41bd4a2180e22882521c07114852b560388ad4948301c4520498580e226123e7c0710f9d27ee03889fa80eb01c403a419380e2064a5a1c2a90d161a5c563c021168623b2537c4e1159128fe0aa815d096604f2518c8ed063a219a4d0c0d507561162426c84d109124c60388ac7002200241f08b14925b2124494c3110041026619a8098924b1144013845292431374277807c923f11442298a0b16ed246e25b866091bb1ce405888dc922f154c34c8c1292271a34347807c91bb299c2c348a9892227a2416c5c10de91eae4f488e48ed724cc33489448e8f1bb42c344fd8cd2258226ac5af16b511de62088ae88bb251c5cf8938881724f442d84f312e9102627984dd09de1daa203c5050e8d101619486ac87b30ccc35843d7876e1172038c07112510df62e584d50d4101ce4c782ca80e323744d088dd146201c451f8049115201cc27e80ed08f62eb40fc89130172037a039c407081211dc48b407191ba0b8445480710ce219cc4908bbb122d01c64548071080e10242378917177613f2038c10507b20d441be88dd080e0f5c03980710816196c32f86510cae0b8445483570042101448b8bbb1242164c10081b9001e2e2a0dcc1b9040110162038071081210121ecc40708120f6423bcb870cda244a1ecc4771236245c1be83d9098613f649084fd0cd6247a23bc91711ba1eac4168a3f1152256c076874514ce23743d5882d090a01240898111030602e423b849912250df64988a7b06fa1a2c333892c89fb16ac27e43d987b22372202c471086603fa1ecc3d9123e24a4203840905c20bac4548925105a24845dd866908091eae24f87aa924b24a449285ad14dd101648b8b8712250f6649483d9124a101420585af0c812f1e0e582aa96f707845444b7580520eca55ac1f905990f661ec8928911b19e45bd47ab834a11da1ecc92507ae0f6455a891f02961eac5ba866711192eb624e8bbb10592ad655a8b7585ce237255ac66b111929be2038073081619c42c48bad0aaa080251fc2e111b913f6203840b0ce213f2518c2eb10592686173888c92070394165486b85e6205e38d873e900b13d427080128e1f126460845b1892a0eea2a1c6650cc624da1f6c17311d10de649b80b910690dd647283738cd622121b2cad50bd60952127cbbb11c1053633288de823b25740e9889680770cc400680071462088c0a6811d049e239401d81ec84c70bac4b0424f866200340038a3104460a140a6825103b2047401d8a1683db19a446f41738da223ba0a7cab50d7d00ee01d8c4d12ea088c0a68331001a001c51882a3153204745ec414d801a001c518833100c6093c38740998d222732042c66311c9020e333888480770cc400680071462088c151803b0932053c32b8303049e047454c81730cb6139c4028b7501320214041411d83b60dfc12b409989ce0de41bb819302ba032c1b582ec810b0a8c1118303061205e40068525013202141318543011201d204cc2230546095412881b106e5020e24c81ec807720145ba82a31532088c006800714620cc40a680cb093a053c32d865706060c24127817301060954128837f038206c4171809906ca0dec1b587c5033213c408e801300760dd447188e911c2228c4738481082a0edc5c14365893a0dcc0f6c5b10d11020e0bc808504c601d4041811d05aa02620b9c2a304460cc4181830902f2093c006800714622b540f6414d866200340038a3102e6)))) (q (q (ReplayFast.packedGroup 6 0x1984699c69b18cd34c633989c29a5f03540ae40318bd6192a015c03100560f225c9c7d5132a2e4c51e4bd5924a2f52298c53103f60f22696c499121934ae24886731831308e2a78c2297d7030c5f543d98d220f62694c0290729348e2728d229a4f195c34c869b1a4b319c2284d2393a219345994a2f808228ba5abc49f14ad08161168b570b7e09bc1024d218bce2bf268fc15309e2137c3e84d1d868a27d268dc4c31061342633a8d08962b00240098b149a2f0b0465989fe82ef26540bb4d158cfa15346378cf099fb04dc6784ce7844605e2485c90b13d132a63458a228827100c2094b2186ba2c82639c35719f90d261988c7280e30d240384ad180062b4219ac099066928e61988a38957b0d2455e47d186621f4262cc67b18b10bf62a882fc978b0cfc5e24acd8d022b3216cc4e505b1327e33c8ca8992719e464f4c8d8cde324a14ec67b05391d4e33b87528cff19fc64644058d22101254cc299153116c62d88b7284cf0fd467341b984ce06e2684c67f12d133ee2f885dd03d52e862b689ff0be2177400443338bd20cca132cba104c92a862f683e2930b17cc3c6426599da16bc2f084d5130a0eec2b6856b0052012c1ea84e9083a0994550864b19f2092464681e6974316bc2f084d505ba261467c8ba10ad933de1a486b2819b033467c4ce987aa0992284c50908bd33965dd889099bf077c5444cd3977622c20c9c19302b131ce0958a3902ad2aee02482129473136c27587d199ee1a64008447d88fa0f5a12bc9950faa2aec61d422583ba28e20a9c12b18e61f4405180630cae10d467b407182a613840388bad044a095a663c02300952c5e58b885a807f02dc01f4ad183c6331a566c43301f611ca1fccad107f22b34135823497fb13d45fe477b882a1dea65fc297060532ee1358624975733945d54c818d3604bc4448304985717cc5644bfd8bda1ac2541c587109129be27a8a6e925b0c345fe86910d1e1a344968b2d15062b225fec30d11d21abc4fa86ad10ce34245964b7985520bb247ec5af0bca15b432a87cf051e23f219ac691066a33ea264cb33197e2ca2208c4c9082214ca5a6c54f0ad92af627a8a758be61ac252bc03311dd28be023898e9183153c6404865885a219220dccd310a10c2e45a84c3115906165bc88c28067238c47588c1188623ac4608b4d083623ac65d88a319be33a455e8357117a00cc34886711a223464522854d0f160a9433040339976228c6748cdf11d6106c55e8357117a238401980c3019e1e2c335869111ca154468a88e9146616bc6158b32806732ec4518ce919be23ac20d8b4d157a0d5c45e83510552238468c845309ba13bc56488e703f21a4453a8a450a9e176c5fe848109860edc2d78a2f030a0ccc2b6865301c6079c0d9800f0616295c035816f00652af64518d17121a23a436a86711579345e470850511ce298c38cc7450e3212041eb4b4d91d6230420d88eb197633a45a64d158c4e2ff25a6cb4d1a3130de282848117652d3632888e1145e189c1dd8d0717f92af668c88a3145e2d344f488e6945f2744474441b99be23ac65d88a319d210ac33982e9110a30dc5178357117a2af406180cf08361e2a55ec2e9110a19cc2158b9f09ba13bc5648d151a3210ac5228abd0f1530de33986d50d1223a42d78d18945f32ec6748cdf11d60ba44428a2f0ce610ac4518d17014a030c067878b1a3624b40a787330cd60aac47281c10396154443385ef186d346e215841b8836154468cc66b11c9345e65d8ce919be23ac17488850ce610ac4518b9f09ba13bc564868d1a2e19ac4728a450a9e23642ed8abd054e06d461bc6f50ada239c2d78b4d11d12af60798c371579053e4ca87d5029e0b2268bcb9f09ba13bc564868d05d22214339842b1a2a19ac4728a4511b20a943c54d158aae106a0bcc30302f20c22689c3f30bed34462aa841b854626ea209c41b0c1a1dbc3da84130dc1343e4ca87d505922e4e5c986be993b190464e86429a1b13746334d0b8cce25d2684c4e106362122683c5ab0a9a19c46718d058dd6176c37a4c0b8afa219c38887af0396302a681c66511d934060f1878a99ff19b44424abb83e22aec2c5417982f204ea67ecc3b13661afa4cbc2a5132d33ee3578c3d0d5a13842eb86de99cb339421c4cf9877633625d5cbab0d5e1ab427085d703d533de152812b1812004267ac1f9187533ce1608cf183ba07943c84cef83be0b0216cc4dd05b1165e0fc859699db16bc4ed48c185d222122bdc8c10af533ae66c88e499d3337c24e88ea99cf008c1d94cd98ce216ac66c4cb7854a32da672c4f51649338e2c7858903622d72670c2971375337e47582e919bb221466dc66d11bd33662a68b5f0b1e001c0d88a0080f717bc199407980f201ea660ccc1058113f627e893c996f10cc65b4be997d200a422a4cd785ba23aa53ac0cb14e92fae0678790920324045f54cd58a9e16fa669c85709862162668c8970cda24e260ec4dd1839333e10b81be8d830d442c985fd0d813336282845e80f701ec2984ccb903222623f3c3990fcd332621b8a18998f1794662cad504b10cce34883329987179c0f54a3f947e05e40aa4cc183ba07943c54cbf87e232f221ec4dd09de10f4450866107c200240098011073532f659485e1009600a45484cbb85c623aa5d9c6d5176523262d588c89913) (q (ReplayFast.packedGroup 6 0xc341a788e3091a0a743558119183a13cc46088490382062c1a5c04915450a762ac82a90d5228cc2ed85ed0bde2b241a5842d14a6114401980c701aa1e2c2a8856f082a123447584910b5623844738049053a1db451d434f89ca26042ed85ed159210b46ad434d8caa195c3468b31183a17b422b80330ae101ee2ac8691013201ec6c2884910ce0c3405881cb05561ce439b8a670dd202c42c3826911c628cc4c042fb8f5e1db42ac88e9146616bc5b38d4711cd0ace39d829d055623a40528119173e2ccc6ac83bb0caa2cc46a38ce8853b1c9c37682690bde19b446f829d109202c42c388e309ca12646a5429d89e633da134c8670e22289a126c849163a3142123c0b3150908b65c981e98ec62bb208cc0b90162237c2798848812b23bc34581c10d5a303c504830d09e613bc4248ac9012a1c4411688e70b3a23ac53d82b9110a07a408c820f0e3a1c7c4ca87a503420aac058882505c62dac451422f95f626b2116c86d0ea606cc0dac2fb04d208ba08cc54f0d161fe40f881f91146046432f842f1ada0d2c4c4829d0d8e08b455841198cc23164159834a812b303c4778a0909de2b2434586ad0ff2091c43688e7012a23945d188eb085e303c4778a0909de2b242a78033150e0a8445180c3138e3042061c49d0922093c412409591de1a2c356834506e500ce4758375061a0af44428025014a070452f88e51b0e00cc4778095104a0aac39c873714ce1ba41788d7b0e22212406d8247049a161c04988e30e1e159c17686c1114a0d3204ac03311de297c4728375057a009406180cb093a1e2c608855103b606d42b2897b069d00ce6c48d8714be23941ba830d057a221401280a5038200cc41282ab0e661ce439b8d7d14ce1ba46bd884901b6161c04a88e30aba12642728d2480671ad452f88e5093a00cc08c85690aca275c3444d8791d2297c47285af1b0e23b46c68d8f0d1a1a3c6338b289b1f16bc6c686550d161a343478ce91591297e15e837292f701bc54384450d55046624c84e50d561a34347811912f62b2214ec29d0cf60ddc52f4d8d8bc21aac227844b0ad6362e32789d0989319dc6244d8991da361e15e808286eb0af44428375188535ee01281c10196031c412878b05e2076c388437586ea35ec6c2c6af0d5a30f426e85db15910dd615e8374975b1acc357868f1759360e33188ec9b031fcc24c864d0d1135fe24883ba9afb29ec338867511ce07fc4514d7b8d1a1a3c56484ef0bda1aca6bcc3d307be17da6bbc6910d5d356e6ad88ea9187124446145fb87a60f7c2fd4b2d8d661abc3478b2c93af194427284508d83126427289810cae11420ffc7a50c0616744d6410b8906141436a845b0f3e1e243b683bb186e105426188d10982239c0c586711092117c076810b13ae228c36082dd0b4e22141e58cdb073a07fa4ebc5050f3e120c36a88d10316212426188e7186e130420a87e10eda038c076810b1146275c1a886be93af0b744eb88850b4e336c1e5839d08ae0354063878a8d83130c47386710a0a1e7c61b84c10fc2189c35a865b0cae1a1c2c486eb0bfa16dc5f886ab11d907fe3f0878908a2116432d842f01aa117c3c580e301da228c0ff86c113ad35d60638d1e9ae703245444d7191ca073c4334d6f8cee338a6b6c1e51ad9323e22b8c7b191e19826b6c1dd073104f60ae816f027935ae217842d027905a60b482c89ad3074c10a4d678d6a357a446c88d13d20ef2498c4f11261353635a8c9699cf0a5c19581e116f6353462a80c9197226bc6734d4d852e35345bd4d1f86620a9468f4c1589be30526b2c6670cd6258a5a6c5dd1699321e2f98c869ac7301c62e4d618b8e2fba25bcc67096d262e4c588d09abf124464b890d077a34aa0dbcc630d161ad42f08d59181e06da610cc2118b935761fb85f898ef195463b4d5b893211426acc68b1665355e0da82a69aab08e41794d3989c207aa11ac23500be01d2467c37f0ae101fe0ad807f02ad092607688ce832709240c94bd180ea0dec5e84c5b8862146c69c414b802a052c2eb895e8a3b1474364447d876e060c3c0876508fa118427f810b18b6151a588c90d0b5a184c2c6858b08ce2c422deca0b0bda284a135c5bd04d6187a58ac3e100222c520fac1c303ea050a6a9c17b09721482018c421051e00c2446c4951119326e64d887a91f71454326865711f533be0698cee849717ac125421b84360bca662c5e10d5930263478010850f1a64604424b800601840ef8cc48327092c1438192998f0fd466347798ef215b2690cd210d6526de24189b69aa31a4419786b09a9f03b44a54d4981da120c6a44d4d8aa232e23e8c87700761f443b94d4b9a4a26026a4c40712b534ee6888d3a977f12445ad84e5118634945df4d478b5e19c44868b29149e1124633868f1665291e2248a469a4b195c346868f1a49348e24c8d229a8b176c36f4d4390a221145dd88569a83265451e4d3f81622a8a69ec4dd03d534ee4dd82a5072d157624c84e513021a242f685db0aba24044d78ba69a7311e44dc84be98ab0a5c62a4d3781b203243c84d358ba617143ba48d98d32236262ac32d134924963818110896f178c2b540fd8cea10ac62a89c3170e03f407d84ad096e230c492839516e231824a1c6710b5615342c48ce316be15b42b789d3054634d2457c943115e2eec4a94d358b6e) (ReplayFast.packedGroup 6 0x23a43098b8f076a25f4470846700921b1406188e711d2184c32a86930d2a312456481f1185a09d41308c4b121623942d2821285f710dc2254193914603b4230847f076a14142c888ee818709940c9888505ba228c17488251776238424a88e30186237c17d847b11d213dc4c386690cca23944768ced09d60ae426680b314f228ca27bc8a305d220945dd88e10ce6237c024859f03f2033c46d88d70e7e1e9c382871f14c62a3c1a4821104ba21240e08b6110ce0d0c54482c1117a19641ab8b6b11dd13ae4248b1d14de2cb2243c0b715cd0d2e5378af685f7064c44282dd114607e4174882511d20bec34986990b7216ec47788bd0c8630ec13a87430dd20d262cf8aba85f7064c44282dd11460ba4412826511d20bec2eb86ad0d560d1c0618bbb151a2f7a17dc193110a23b416e88a305d22094132824f09220532159ccc116090a3e46f8199936221220c9c2650332099447481930382074c47281cb10ce2a1c1ce82b30bca11ec2cf83b705f6237c24e8c5f104a01241e387630f4a15dc2fe86430c820a3c21342fb886e336a0c9c26503260ace24c8cda832709940c9849d19b5064e132819908b620942508d190aea09940c98199077a11ec0d5cc4300920acc17d419384ca064c0ccc8e10922336a0c9c92d158e15cc426803b04ca033c47487f90332127c24c882511be2eec33488a311ca179447e81e30f160d240958a390a7e064c3254199925a2b1c2b9884d00760c3413280cf11d206ac24e8b5711be2d0c0cc86690cba0a944728d01133506ae22d803b104a12845dd8d1f11461e2c0308c15147e13c4018815d02b604a40d5426586960ba44428265188511f60e081cb1336219a132ca1f11d2121c472847d019e2404132448793ae0d2a0cec2e9110a033c47487f9061a24b4563884d0ae600ec0ce83490f1601840ae815509d6136c0948ac90fca2b542ec825488fb0d2c50f8a568333295c33782e9110a033c47487f9061a2b1c426857308fa06643e2803100be13dc097815488fb0dec5e886c902f60c121a5c8e9104a24341a542b19a8222f20f6c92d158d046e5c788e6819f11f447188e903da23942d7811b019e295c41282b113d20d2e34488e70ce619d443688e0856300cc47288e9089a22345198c44819f00cc47480cf014a353424e844d111a20944ee8a87110a1e2c2b980c718f20d2a08dc8e903da239423e82b114ae046c6a642b1935223bc474847d03da23942258b79110a209447188df090e16bc06782bd05620aec5138a01181a33b4062809701220ef434488ed109212843698a8f08f2054427f8797133d26a6474847d03da23942258b79110a209447188df090e16bc06780a50cde353425082bd05620aec513890b184627fc6768a31018a0ef432a884909f6316c5478ac90e0a178c4fb444b85ba33721b9c9a9055507b61b982dd08fa238c05288a30cd62214174882503da23841dd866911be035c4248a850e061f5406780c90f160ba441288a308fa238c4748bbb11ce19c42d6890d0b22155422588ef0b120aec59685050bfa2fc447641ed8cd62214174855911d207b452ccd2b09222dca518c4c1099628a447644d58552296223ec47d11ca13544ebc2e906e5135623e84d5138f2c1446f44d588fa239426a85b185ba0dca2b9c92d1461135623e88e9093216c44518d2b13ae238223ec8e909aa238423e88df0932348c4e886751146310c44282e913ad11f621b88e909aa23842d88cff05d20b7441288a319b2271a067c0a511d2009401380cf11c62a0c57d88e50b5e308c2b9856f150e13542f1864f0a9a219c470800913a2239c23d849f0932209446f859f00922eec45182dd110a037451881cb1546136c15581a108f92bee6c18a83804e00945198373004a009c51980d903d9033e0138025019e23b45198afb01b2034c46f8a8310912bee0128027019e23b41b98a3391d2239451985af0ae5033e0138025014a1a7c33288df01b20354067888510922134412818b069623940e98049091a2a8a1a5c8e90b5e15bc543864f10ce1a2423d81cb06952a1e2d78ac095070ba44d88824941f0a645074a5f852e0cac54c8cef1aea1e2a52cca5705d929362a8899a947f1fe456487e50d32176412a828f0f9d289e660878b057a154468b4a0b85ba22121f6ca57104a22f44c488e111460d5c3fc8663092210ac47283ed1a1e029406b8703150526265a888a2917f1a64699488d80660364064844d13ba1e2a3d0c2dd11450fb61f682e9104a0b744f483bd1146239c5dd88e10ce62c7c21589ab1386115428d851f18ce03fc14d8c7a87db1e8448088ed05ba228c1748825055227a447383bd17762384339888d09aa2e7c2158a4d11de0fb43c784e308aa2d3c56483af117a22fc46c4901939e139432889010d111e8616e88a305d2209447285a51312194432b842d08562384076808511da1fcc52c8981065e0d141ce8a0b0b8222f46b88ac90ab616dc3d08995147a256c59188ee93af209448689c79776239a4c4c9cf12f7021447648a5917a07045448d7090db2eec451427b850609ec4ea47538b9a0c843504739977624ca387c6990cc11b0619c80d702b917fe3a889bd058e0bcc0f88cce8abb1054070860306eb08f4319434f89ba32d214ec5ff0aed0176002836b1442017451f4285844e0a1412a41199b0a))) (q (q (ReplayFast.packedGroup 6 0x209406688a9007d033624887ab0b62228a03fc1cb041d016632b86550d261a546338ac91006114401983f70ae100fe08282c305da00fc02c897b068a1a2c35686af13de04642ef8c1d11ca13841474059820a0b0c176803f0cde00c420a85270092169c3888059150223b403f81c11ae203343e08725042607c40fc88e70a9a1bd42d585c10b16033e2fe8630819b00fc345848d0062105402485a714ce1c041e5839d11820d2c424818b151e161c08988df014a03b460e8b9f11c101fe08282c305da00fc293803100b22a04476868b0e22219c33786b5091a10542d382f10e3a1c94390899514ce1e6c3dd807f0c6217f464686c506a213fc4ad88e11926033406786af05762c745cf8a8f11bd033e246841509820fdc2968ac90316176c12689c6819b1a2c50486ad09822c74061c18b0a5901fe2468049082a169c38083cb073a299c34585c10b92282435688e505722c744608a8f183a237a02cc0310e22219c01f866f091a10542d3805905e21c94390879b0f761cf431a85fd0b8217344768a090d16130456586c480b31c44433848d082a01242d388db11ae07046b881cd0386016447381f906921c743928721132a1eec39e863514fa17f42e6823f11da1bcc64689f106a20b2202cc54d0dea16ac2e0856f073a128a01fc031082a169c47786d5023607040618aed0e961eec01f88670e2235c42ae8635105a239a01fc48d009200c40618aed0eda1bb40c3874b0f2e1d8c3ea8749132a01fc47088ef0daa0b0c3fc87f711b6235c11b80cd117a0d5c0678a3d14d230ec35e86bf11be03940f986010a0605b402c818f007e10444c140c3823600c403f88e111de12342938049058604143fb88d7076a2c7c46f80c311ce0ee466c875f11ca35c40ea81c7019a1b6458688bd01ca2ba2061c6d50b4e07e45a788bd0186219c388855d02a720241a4411b806201fc47088ef0daa105429385a70586041408d88670e220bc439287210e021eec576873d0c6a0ed430185c9163e33ac473411b806201fc47088ef0daa0b0c24684150092169c3fc87f711b608dc06688bd169e239c06788df02da046c57683cb076a0e84675411b8daa2c841ab87630eda26543a487d50e4e28f459a8c3b0d7a1afc17880e503e61804281828300b1033e1ab86d50a4e0b0c0828b1f092210ac1da822c819b19cc01888ef0daa149c08282970186237c58f849108560ef434489e90afe23944dd8d8281870cac14b8527020a05b4424803b19de1e2c062812b02a60a1c5378d0280ff23bc36a82c3091a149c02485a7020a1fdc46d88d701da042c4c48d490dda1c9c45e835f06ba04441b38113052e1bc4052818b10920cb416081c105e2084438881f314be2c3446f403191d2033c018888505d20b7441288a3009201fc06188df14b223841dd811b090a2eec07688ef11ce19c42d68a4f1a5a238c28280cd117a067469688e30b5a19c4174882514be2a244248ce3031619540898d1d02a223b43cb82e2833b228c024848511d22eec4738a4f019a22f414b87f9033a212462a832d19c6264c32a865b0aaa34a46a4845706a224c20cec50501da1214024818b0226064e3778702819b03b45a88a3d0da61d144768a6709d6062c08940c3960a01fe018888505ba23a42d782650186239c03f88df019a064c471407f85d2209424c849111c60eec08d8d47128623bc47686d307d900c6474803100fe19ac47285af04ca11ec33688df093a124441288e1077606aa03fc8e903a623942d7847d018615344734031819e23a43fc830d125a15cc0f6884d033a06cc34380c311ce245c03f8ac900c600c43e7843f02b60bfc0948364887f13c466d407f8ff21a6c09787cf00fe137c66d41b38076033c47487f904ca16bc472866911be06cc32b842d085e1f3c3c5805f134228fa0d9cbb908aa0f541ef8267147d067615488e905da067452b81b31a9a34620d9c8e90d0e125c06181b285f702c454242e38da6267a08dc8a311c20eec5dd811a836f19bc35a85af036e325a08cc5df185501ee17188250cf61a2c3fc807b02320ebc5b882fb143e157c2b186610886282217dc44d089210fc6478561141109b62a689e9087e1982125c467077506ce2c888e680e72cd40394193960a149c174882505ba030c47388e904da092c0c9876d0dda2a3c0d9426d91d210dc2648d028327228c21b852704ca041425080490326261c06188e708f623a432a82ed049609b417d86911a050bee477804911d2236c46b88bd03661334547818b1362121c381870911ca26545a48aef10ce09f40298b1284db10dc132847b11d2184c5c78c49076a119c56d86cb11ca09b448581dd0401092e1ea860f0b7232720d9c4eb1a05064e29380c311ce19c4132847b019e23a439f87810e0a1c7c3b287d905f6228c22588ef09aa064c44288e100922a3c42481b30caa196412588bd18760d5c0f88ba90b1613ac2fe88ed08c31b4c35e424b88f60cb41608ce3076a11a456d8cb7198223920d9c8491146030c4738265019e23a423085fd0c1e13ac47686d30d7a0d441ab88bd052e0cb461382c1060a2e141818ac9025206cc558824b0f15118645184370ce2118466c858d11ca07c42d28c3b114a0842230c47b076a119456d88e50a9a19842c5829703e230ec45e444b8186239c3c082fb11461c7c21b867104ca) (ReplayFast.packedGroup 6 0x186e5d780608a5315d429446199402018230acb4900c1184e2ba8b588c1f2aac03045918b220182306c6eb00c1174650980608b732ea403045b3952201822d8ca0700c116b659480608b57235403045a98aea33a22c9cab700c1163e5af80608b1b1ecc030458b8dea0182081c10300c1162648680608b0b27a403041fd83fa01822c1c61500c116062c180608aff187403045778c3201822b9c60f00c115562aa80608abf1604030455d8b5601822a9c58500c1153633b80608a1b19f403044f78ce20182275c5750c3d13562c9806089a3163403044978b16018223ec58f00c111762c48060888f184c030443f8aea188a208c55300c10fbe2a6806087cf15d431242038aea080a1dec57507790f062d48060874b16b403043738aea16ca01bc815007200dc3388b9686630dac34b82e2863b1f24173866d0fdd0c4e2ea8640828f051c089430787de10a2147c04913f10a1e0c7853284930034001800b0f161fc41708814823b199c44d410f907225245dd88b4812b024c0ea406191ce13544b483e7112e10fc473806112a620dc1f38897074a24e417084e511660a1412488cd012a19443268a3514f6273c3f980ed147a029419f873f10ee06845e3409580c2254c1d2893909ca092417088b3106e0f9c44b809508b603b41838049021e25b46548a2910ae0cfc0588bbd06e5043e0308953074a24e424c883700920b84272809508b60c1c45980ed050a23341f3889715d219ac052890112b902560308953127212644a3845d08563102030c331012a01844b383e7112e043c36b86d512d2239c4b5896d14f601bc5ac811d061a272c61f8c6504aa16dc43b8c8d061e0dac466411d87ce33440308967021e239c4b486d514f602544b68b590dae25ac037811d07ce225c2778c6504aa21dc5e3810f00c2259c36b896b012a13cc42b83e711ba225a087c287021d04761f38897016202e408e428787ce0254143885709e63342143c095098201844b383e7112e062c3838b690fe9095619f8c06823b24e42798856812b0254087c25512d5025647383a5127211f441b804904920c7408783e7112e025442b822d023a072c1438312812b0a3c04a43a587ce19b444b43658df22bb218ec31d066311f441b431d92d2043c244848308b90c4e43b82ff867e2c3a143c65718ae0bfa087c3e7021e3342124c3e7112e0c343578d770d660bfc46685f3061e21da087c969088e043c2468836821f25a40308967050e1b5c36a88e712d625b453d806f05d632a441b88570316043c248842b0625043e41b80a5128e2bd4076824906a20f04087428792d20a1c4a3842b092228d4473847d06270b846204287850e0f9c44b866b12b90a1e052847d050e215c12a896b11ce0a3e1a083650d5d0a1e4b483e7112e239c21f8837031601844b3828711a21d1c3cf428780c213fc282896d14f601bc504828f0d8a176c26842858d220ca4357425587ce199c44b406187ce225c335806080c719e45108caa80c3257420888e707ce225c030896b0bc2125c202885706222332030c30d11ce0f9c44b880d063e0c74189885710ee233401d833104aa017c030806313f61dcc1438b8484ab203447385e5051a0a1412a8cbb074a25a2198c87700760a34561836b194e0cc40c88ad10ee510461f3841119a113561758968892f17845fd834105fe1ab223ec44712d1112e215849308a5111e17588e68823104442b895d11ce0f9c44b8413087f199c4b5441389e6178453f441192ba10444b44115867e0452208c8e70b5e0bac41b818b11ce0f9c44b837b0396199c43b896b067e276a1bdc48d009234fa198c87706622034030805f00c61f441bd8c8087cf0f9c47343ed853627121f3c2e712d10e4e2e6839287cb09fc536417786ba05da1f0c60d0f6a140c28384130ede133c299818f0dc10f0e0768ccc86cb1acc2f682fe869719e428a88fb0d910cb63278c2e85ff1a3c3468c6485c719e4363414383e6050a11fc42d088e08fa15cc0611a5d0a3e53d86c8850f1a6c34c8c6484cb2c1c1d78a5300110936571850c847f196c21788cf073108b60c58d3e83db00c447541d589722a6a0e3c341022906be0d78c210d1a24820e1c2f505e604840918af2836716b43098bae8357141438c419d867e27d208bc11701222dfa08dc6930c35042e08c886681fb0f84009800900220e541cc845081e7174412283e50ab502561a084f3139a1acc03dc6570d1e1a3422b882900120eca02cc283042500fe01f805909ca34943558d850bda042a02cc03f0b560ef44738595006203f435a866f00b2318c6c2807b114607e40858095181e28245648c1318f623041ce811b08ea0ab4071854f114607e41768a4501e60b2c3c58743037a1bf42df85fd0af1046e47188e109020edc5f685fd0afa231c1e1410b8bb6158c3548a4b159101ee03d8a0a81fb00fc2d580fd023500fe0188627143e067408d867501fa153401f810b07760704682419d8062169c50f88ef120213945df8d811a4a238434489e90576260433a88e7110a17bc451860303f20edc605411b823600c43138d07007e0eea08dca5711de238c01888e7077a130c58f88e08217295c412804911c600c42d388ef0cea03f42a6803f11c20eec085858f0e4e0f9a07ec8e311de00c447383bd098603f447040cd86ae2e4a01fc8e314ae)) (q (ReplayFast.packedGroup 6 0x16bc49d8bfb109e012405f83110fce21bc53983f1092a15c424681c10459152615484bd105e0bac49e41158382072c08a886e897b01bc347868d18ce12ec25e85af05d620e41a78d251186346c1a544bd897a20ec0d7868d0d1e319c3538292897b1a343478c6706e612ee347868d0caa15ac2b785ed0bde07660098c6880e3219c06280d30f1607641a180711a0512d625a891a84f312ec25e86608353189c0f6407180e22eb20b7c60504f218ca068c695085a135c29a87a708a6151c25f800f0532034406b82bb02de04e40d480750452201a0c2c42b0309151e29a80870a31151633c849b168d150624a86b2817302e446d453f90ca114c29183fc817302e444582e7124d14f61fe86ae82eb146428b8175034e0f8603a852f0b06192216cc6d307c10a3e18a82d88393167c14741438392050a25bc3d3096d14ee24687c88a7312341b3452787fa313a253c527094d13e629384f8894b149c25244a18a4e1282213c527084d109629384248a47149c29145218a4e148227dc52709f5075e2a481d68a6f151c0eb45358a8a075a28cc54103ad145e2a581d6834f069c0eb4195832a075a0cbc19703ad143e28781d689b7136c0eb44d989b2075a26bc4d703ad06960d281d6891f123c0eb45158a76075a289c53d03ad144629f81d6883f107c0eb44238846075a276c53903ad13a629b81d689cf145c0eb44e58a32075a271c51303ad127e28881d6893714540eb441d883a075a24cc4e303ad125627481d688c7139c0eb440389da075a200c53503ad0ffe24d81d687fb13940eb43cd893e075a1e4c49503ad0d2e24c81d68347068c0eb43318aea068c3c0800b0d2e2f4c3298327033e084430b83311aa502e649388db017219b448840b985c202e448a834b09221614335891c81731fc44158049114e23c41e687fd08020ffc1fe848501da118c3c487850dda26f437d811105960f141e480b9015202d40f985a50eba0e9a1a5c80311b60d2c0eb882b124e100c1ff83fd091a167c3fc434b90560d2c493847b092a1e0c48a434b905619d4493840307fe236c17088a706961fec3398b5b0b2a07e42be87af0f521c9c3ed88f30da2248c4e8891d03a60a3a3fdc82b177624521a5c2e1114e100c1ff892f182216540fc8b7d0afa0d443d789bd0596038c076834b122919d6493892b0ff611ec1de880310561234245848503ae244448a86730856272433a88ca90071fc449347fb924e100c1ff83fd0b3e236c175882b0ff301241e487630f4a15f40fc82e1114d1fce04d8c8a8fe30bac46d478388020ffc1fe80490b3e1e0c1e4467585c2236a299cd7f0d11103e20784cf0a65095e1ab8256869b1a3c3468c670699164601886d50cea19cc2c845ff82161aca2c8c98911c10b4e169859081b70d5c2ff4007801e001c06d46f987de157417086f88fdf036466f400397a6000a23bc69508ed075e0eb88931566255a130c26118951f962a8839a8fbb0f041f786f483af199c0eb47bd87de1982391c4f70aaa26bc01d46ef885e1ed44e941d791c6255c0eb82e71125147622386c483af075c4ab44778e32147403a42d98436070a0bec0ff02fa05c41c742118a0e0c1203fc27f00fd075e0eb866d1269075e4ac88e303ae0b6410888730fba0bac41986ef0caa1a3c6358c670bda2fec2b5885308ee1572377c0490396288c599885312aa02c413f85a70e460932108c33f175a2c2c53986af0f7a17cc60441d78d1a075c3f286aa83af238c0eb867509ee19cc37782eb1065075e471868d04aa21cc511885306360bac41980b108ee01240eb89510bb616142ae84490ba1075e0eb82ab0e6e1ba42d28d69042209fc0f88955074a16e223bc0b10396093402487370dd2297423b47e7839609fc575824c8fcb176c3eec66b12a11f46073811083f71c1c0fd8aec8f9f034422547c9808a289211dc2110476084a0bcc78f12dd00ee0078223007605e23e2c42b0a1a1982031c2e712dd000e0018062847f000c11f47b5800635b2066c00301991ece0018d2880bb000c02e4235800608d23d5c00319cd1e9e0018bd48f3b000c3f34787800632e21eec00307b91e060018b768eef000c5b8477380061fea3afc00311111c36001870c872b000c1ca439b80060e6a1edc00307b50e66001839887a3000c1e84747800623d238cc003144115d60018a428a5f000c5204507800627ea03ac00300e90c76343858e83870c540e142f987de15742b7424d86362f1a124c7270dda0624024824d022108361a084f314462cbc35940619146211410688b48073141c0b0852e806f02c417c4035892200365cd84748017185c1b786ca800700340058003102a1e2c01a82eb0f3900d6006800b00061e2c18e80350eee20541248bbb00c200da01ac815007200d42488d30863b002c001800d102a0c743c5406185ce19ac3c34037901600dc030434b8aea0d2a135c57504d51be66b7806084db09b403041b38366018237acc4900c11bce2ba87dc8de32c4403045bd8b7a0182377c575115d1bae2ba8d428db334ec03046bf92860182354cd4700c1095e12b80608d33293c030467f9a2a0182102c575040919f6688806089931324030441b8aea106a21ec43d00c119de67180608ce333e4030465191920182312ccd900c1188e65e80608c3f228403042d385a6018230ec67f00c1) (ReplayFast.packedGroup 6 0x223c175882f022a33b41168b008a8716bc2a143838c6e17641c186950d261b7c20e82e10d12190445582eb07921f2422345d987061a5434986df0bc6150e49b82e70cd6223a1c1cbd30a8617ac24f85d910de18dc1c145eb97a6150c57086c50fce1c6431c85fb034e17aa2a1c54315c20fc438c836d05d6069c21188ab105e075c3f8c3c90e71150e272849b0a5e01d4499842305c2191c455844705d62eec417438397a608dc1c1893f0bf61f9c272852f00ea108c32486110dbe178c2a147e795c22d1c36287190dbe18e40d383f70a6d17ee1c185fb093e0b844e883f111560bac1e487c98e7220ba1c1c68b0706179c2eb86df09b2127c514838115c118de3e4893f0d160e0c31b85e70bae1b1424f86de8f9316bc2a144e985ce223a1c1c68b0d5a282424a84d90dbe18445a386c709d20e0c32345eb8a6e136449f85e50a8517662f585d90dbd1ebe1e483ba8f53136424a8ac88993001c26447838972148a1f0c1a7032e0f823adcc2318e9052609180a702911d5e0e5827f0a95194605887e68a970bc42a4cb2715d9147653d8660883712bc259856f03ba0f6c14d80a2852b0a546848660862715cc18943f18a9a14720adc67918f50196032884b02b504b625b8011025a137c032434d8eb6152a153c5df130903761a5868880372214018801b0b8217bc67f88df007e11ec342834b093a1244343882511c20eec20a87110b4e09a402487250e421c043dd8a3b0c620fbc2fe845c817f234c153401b99b6001c01f86870d56291c60e400781ba006c0f080bd069a0704003868b0caa02fc1f8803105d2189c38885a7104a0124245841b0aba19442b583b5073a0f1c04f876c883702f403780dd00360fc401885a703c21c4434880210382106c3d043f180360b9c05e40bf803602f400382e711bd006e05e80070036223c46f80bf0a92157205fc007069a02f446f868d0d1e1b7c5fd884f0caa15ac1f883e905d61d5c359882f017e21bc1c487e70c9624ea00dccff0cda02f400d833f19da0d34539806f164a22645fd849510861b54175816d103d006e34880bd004201bc1a680dd0382001c347868d0c9a195434f81d90cda22144308bfb10861e0c2b5868905c20fc41f482eb08f62204359881f07160e2402480b30036192c574889901da1b544f547838b2a16bc2ae889904fe1e0a3c2c2eb103d1e0e442841b0eeb0b8444047718daa1cf2147c585079219c205ec0bd11d502e605c828e85b302e416c42498172092213dc0b904f501ce05c8072838702e40e1475d817234d2372c0b913051b8605c8a2e8c0f02e430346a78172263a352c0b916c10d5605c83548d4702e44ea43cf81720f3a33ac0b90ee915d605c86e08acb02e451b454b81721dc225ec0b90dc9102605c89f086f702e44c840bd800e02f450c41e7800a003c0f340bd88120dec2ca80dd03c207741a681c100de33c443d82e51076012416d88b7017a072410a83c104fe25ba05ec2e510761a4401083571226195c32c871d132a1d2416480e3017a028c08f8bc30a9502f605c872514ce1c743a4871f0916204c48480a5162e062405e828e89770b6c45b441b86ae07e457f4409800e24f21bdc33b01ba07741a6868f0d1a19542b587b313c200421a6c68d0d1e03742f680110012004c3c5834d10020b9c678434d81ba1a3c34685ed0012004c2f782a903cd037606e866d069a001c347868d0caa279436f434d869a037400386550d4a15b42c5837b0a92237a1bdc66d01b90d3606e82a9000e286206ec691004201bc003868f0d1a195c32c865506f6102440081eb110a226c5fd85710ada162c1f883ad0b5e29cc359889910c20c3413f82eb110207e440f80dd06920d3438e44098d1e1954204833b05ce2f344f1891288131a44010806f0d1e1a3432a88eb1592228c01882e90bda20942b8856d0b160fc42ca81f919ea1d0c02486e90d66084c1a2871086f70dec16d8cd686f72214170889a869b1d244ca8a3d06ae30ec07182f505e607c408f8217037e028c1e8431198760b2c56e8822852719b442740078d1e1a3432a8c67052615c42f68ac9000e20041738bcc85271a343478c670cae0a4c1bd84ef08ae0c441a681dd01920f421a6c89b000e23aa188c37b09de0c442b2868d0d1e319c03785af0aba15d4461834d0d66001c19d8cca86f71a343478c6705260c442b2801100261e2c00381eb06761acc173892086231a343478c670cae19542b5856f09761a8c15e845685271a3c3468657004a00242778456800f0dec346868f18ce0aa425d8311000e0a4a1bdc68d0d1e319c32a82a909760c441bd841b06821a343478c6708120aa425d85650d65106e346868f18ce0aa425d831110b50dee5e68570852720ec346868f18ce24841494007827e0aa4082837b0d1a1a3c63386570caa0ff422b8ba7000e17b42b886b3004a0cfc0f3437b8d1a1a3c63386910caa062c20d8571038224a41bd4311855216bc2ae83110979152e5fd885a88371a3c5e643118aea1a44010868d0d1e319c03786550ab201242a583110812230c20d820d0682130c63686b28623123402483110fea08b438481c103961bfc2b888790b8203822bac3fd069634922a5c69100421a343478c670caa17bc539857108120ff40e08311091a08b22a4c549020a1a3c34686910caa1b7c46285ed127a))))) (q (q (q (ReplayFast.packedGroup 6 0x230c1dd87690cd6086c4a2476989e6288c32b86b30d1a1a3c00983f308a2179c326865519521a1c30643f5818e03543358768827b19ac279877d12c1019603288851a3213cc3be406589e6035c03284570cae2732032c0d700ca269432c89cc80cb00a403289b507e615a41d94065805213cc32b86911662001c347806507ea264c09e487390e621d44e64419883218d243ac4f31662001c35985e70fd20d2c475487389e604fc0d1853d1056195c346868f10e6004c00880fd00120d2c3c8487389e61acc54a882907f614dc06381d502b1129621584a48a431b1436383710a4121c632a84110d5a30f42fb486f86e21b22385c4d30e1521a625c817b0a41053e215850d029d219e215848f08a51e0e0bd878290cb115c4148b750581218e2a882a30cc121861f7856f0ae20f042fc4129864e04a2420c9b90e8d20763da82c0901b153422e47f58d8e06060c085208fd314f435986570d1a344c22847bd8b0609ca3bec0070d5d1c3e00387bc853f0a7c630468388221c3a054c0a90d4d188e1f7845d0c1a19dc2db858a8087219c43d82e710c2010c333887c87c70b84169c5330ced09762ae85d083a319cc248842b05c231fa021c04310cd07161d2853305a5010e43d804310ed015e26680b30ef9010e02b887b10ee2194341884110c61fa440e80b1000e21ec1f18869009212343fa87030e12265437486fb008613dc2c283ef0b7a071443c85a7082a29941e583b5073a19dc2b741c5800e2ccc31184490b59010e24680490ab2167c0fc8a6314ba037c1a4825d038207140e8840900862fd447c8abe8fd3207405883e310f621a43f485950aba16bc0fc8879009212343fa80df0e061c2407480e5132a1ba45318a5d00860d2412e880c90cb0b8443d4683800e0d0435686af09c221fa1f1c87b10ce0f8c34187af06962194170862490cb21ec341834b18a621ba341c87b10ce0f8c2c282e7112d0f8e43d8ae510f60f8c1e48871177620722d5c30d0d5d0f8e341864d07c621d444585ab10fa219c1fe8a51112d0f8e43385ab10fa1a0c326886510fe136452888610cda21bc1f1889290cb16ac43e88670c8e1ab4437833b0cda2182341c86710f616ac43e82e110c61a24173886110ca21d4439868290ff176c5504873800e191c1f1c5ed07c521960fc881d0ab20ef45c8888c8b5721ec433881d05c2218c2d583c9069621c4437888918a516ae43d886705ce21842d586838cda21ba2d5c87b103a219c170886310e60b9c2d58683112e2224438855d077a041443289ab138610ac43f850f1196115400686d118ce026c5a788d90041225e43a866b10c116ae43d85ab112721ec43382e110c620745dd8c1b10e121ce43d887910e621c433983c90d1221ec43883c90ce627441d283bd111b21c44338875103a041443d82e11a56222e334886e90e721ec433881d10e621d41708ae51113116c5dd8585069619c243bc2e710c121ce43c887b103a21cc43188770cd22eec43784f701b921de40e887b17760e92439c87b05c2219a432c42b0bf5215e26e868f085a247a1f1c5db0ac60f8c429c4dd1495207640e887b05d6219a0e1c3fd123d015e335887480a7015c02981c2909b123c4e1484b8776135241bc5fd092d048609281210d4520ce211808a873f0e7c351421b92ca130c4af41c38436070a416c64f19663032403c4d30d4114962568520873325bc36a8976870710bc1cc412f900e055a094c463034604bc297812902ae035c06582ee825f118c0d18383071e141c21185370a2e14941ff812f05de035c0ab482b8d22149c357481587c214da09ac1350601203660f84bc901703bc22f4807825214ba132c0d904c9200e59586ac8eff07c4162877f09a11ff61f7856c8ff7001c599434f865220bc41c84051aee175c1a743d1819203641e842a58dae2ae2108c29b18dd0626057818882630a94108813100e91fe6283838e8fe3022c03a47e78cce25e23e4c8ef00de095463886ae8f5715741f7849680b322fc3d540438086016239cc65f05360032323c3fd0d5518de34a86cd18b50cc6198893a8bf7126c2f5c3c908dd13a627f840d0a310fc62838302877f127c1f8438383220da41c74123824604943724335868a272a198c93d022a237a13bc27711bd065e0cb81a700e909de173893c817b02f4599422d867602f466241d383f201240e4834915c6073413b827d081104561c1868706620454274822d066a07040e581d310de24dc1468b4d172a2b042f283bf0c860fa41f385d980da109a19ac331022a13a417088ab05d620bc116894103920b1c392835714ce23143fa884f066a286a1c1c4e905520e0c4e88a1687070b84455811505d60e0c4174331822a0b8445582eb105e1fc419883838ce61ce2198c4e913a20e0a08ac58909d2045417087af0c4a0e0a0cec3c90d1104562748a1d074a0454437828d033a17a4034868d0d1e192c1f586de822b162423d833109d20c3c175882f009204541c1c66b126d0cc6175882f09d223141988383127e0ca4348819d066a33b44378a77109e150e18d8c348707199c2744331874a13dc27482e10d120aa43d78625142d0c7e2118646858f07e40e489df058d08b6173888f0a8619ac49b822d061a276c49f8c85063e0cc4427422d85d620bc33782e7111e012433589370706123450e811585ce) (q (ReplayFast.packedGroup 6 0x3ce00e888505c222045dd858517b203ca11ac18b173a1c2a079c01d110a03cc17088810cde2eec2c28895009203b4447848508b6023c44c889d00321a2c42b8ca90a42210c2bb818b03d6044c61f8703070207bc57c86c881e7007421b84090b0a285a00ec8850eea00741e488910696285c02fc2c3111101763378341145230fc56981ea80af1a5c1b586c6803b2214082808f113203cc02b889504fe010c5e2889d05c2220436e801d110a03cc047889900ae225413f868700860b8433783ef0c361eac1d385330496324c5d08c4d0d95007644283a1108603cc13a808f1132015c44a827f1632010c1708881178a227408286bb0afe15dc3c0838f15861c641b8823500be17c4212808b009a007402e45498f4a26b21d0c08f1132015c44a888501e609fc0218bc5113a1b5c02485a7082a11ec0c5870b09a61e7c3cb81fb0dda1d2c1da83cb073a15241db889109222a3c447405781e609d4442808f1132105423d81050ab216841d0804904fe010c2cb85fd0afe15dc02b888f0bea210c2e3889d0d160cfc3578c3f1a79171e36b85c70e161d6431645f599520cf46448781071e0ae4561871906e2013411a805f15ae17d202bc0430cca015c44e884316321a2c55e8d390d5d165e047889901e622141d0827f008601241d384911926223c3328057113a210c3458255157a07aa1d3c88507761a1c30d43a181e622141d0888f092222441d387ad0b2e1dd21d3c891076e023c44c870115d90e86442808f113219bc332889d0d161da413f804281e7023c44c841508f6169c02480f3112a0e9c3dd87eb0e9628ec1e588910742124444743a781e6225404788990b4e221420a880d113a21ec24883a6901b171c15243a78cde1ad434583a70c6217f429083d307be137460785f7067e28a23f5c0f3112a012404788990b4e221420a847b0cde1f0c3dd87270e960f2c1d0888f09221be43f5889d101a137427785210aee07aa406c04914520cfc48380428fd711ec02480f30f861bb404788990b4e10543dd874b07960e7444a83a1111e2bb41da87c10f361c9c36b870b10861244448847b110a19bc17086871102084c08180ed03e23224088847d014a2f9a37cc68b0a5b2f6444e40f38092023c44c85a7082a11ec44280f30f761d2c57683cb076a0e7429685498df20be2296c08f113203cc3dd874b15da221433783b71122124444785490a5a1cb6332889c8c270d441b68a63110114b644c87bb0e962bb41db88910d1614b440086f30a360dbc364452d8f861bb44e58341151e210a079c08f1132169c442841508f619bc079888f0a9217f439e86310dae170444e89cb14121a2c1a084c11086062c396861309f20f54275836f0d9213fc2968b69151d1cb61f7855d0b7a1de22a4c049011e22642d3866f0fd61eac39681f1076a152410947eb910a223c0478899082a11ec170888103f20d2438e8725132a1e6c5318351191a1b2c44e84ff05ab1b5c55240f3910a023c44c849111220eec16a889d0dae1cf42fe80f30e590b5624883bb1122023c44c85a7082a221434582d50c6217f44fe888117761cb61f7855d10190b5663186b50b822824607844903d6153c343856a811f0b546a68bd70fea023c40f42d5910a0bac40f808f05aa1244332888e85ab0b8444082eb103e19bc44882d5038b2eec0e242d585d6207c170888109420b52204cbbb12310fd61468042836f0b84440881f0cde0ef45dd88910bf6126c32b84330d9211c41c0817c811f227434581b70ab2023c1fa888f0696191c42b85d719850fd644e8669036d0b561e487af11222eec0d941b78d16189c3378895165616bc6a681b713b63564442838107120d043648ad30c9610041f584f8811f21ec082889d0d1619bc2ac81c5077a221416a808f09de2a7a16ac66f038a215c2488143912203ce5dd8774811f19bc0f5861107ea1b1c24882d514b10066442855900320d2c50b4019913a1fd4170881f110221ec1fe8285110600641fe833f14e617cc592853c803301241fe84370b42156431388870fda010c03287e90b9209fc0e78843061a241c38e871f132a050c39687a314d203cc3f58243048a156c10e8019073a048c204845900e60294047487b8cd2223a28cc5350a32151c1c58a95085121e613a827f071e21ce192804289d3130427447f585d622123b4c33f04aa30fc357861303d51b7640f86bb8cca223c2488ce4897b0e542b743a78b8217243568391867e010a106c8e5126e258c1068854869b0e441a683a681e31b7407884bc865f0cbc29e469d891e26aa213c5030d750fd630887f5168d0e6624780cc868f10cc0ad42659922109a032c065127a019446f834105ce285c003877d17fa1ab42708d4480cb01941a0834711d604f6442807b8cd6006e00d88e480cb21cc032813d00f60994172889a80f70fd4279877d0d66288c628807b0d1a035c60085f707e6230c1dd8ccb0ed10996032813d10e6010c1cc8007136a2ff4279889b179a035c132842d14a62d4c5c689a48873123441d439988721a7420a8ca907ea0e6441d896104fe073c43bc5c910eb243c17844a588ae129422c443992de0fd6279843901ae01ea09ec065027a01ea14fc50518e5086e340829e80f713cc3be86b300f6288a09ec065195221cc279813d0efa1acc511868d0d1e0fd400983f30bce) (ReplayFast.packedGroup 6 0x22743bf85fd17e1023e0218019113201742c4849111220d2c00e889f110a0bac40f82e11102060c0c5884316c60d446a4405d803e006444c88850fea207c02e888f05c2220452c8ce480bb007c50a40358ce6067200fc8850f0a017401a801d113e221400c889905c222042d78887011e22443398491111e02ac1de80b701d2008406186550cb61974079801f01c611e427f878302361c7439287d514ce2a3c421832713b60c1444e83511559046e2cf804914ba074c0e08ac1008503ce00c88990b5e292400e889f110a0b8444081f90b3e012402e847b006a221c3f687430e8a1ba437d86fd14ce29741a489ad030e070413a825f0bfa18245608649185a010c20681eb04fa0f2c254839e81d307e42cf804906ae33d4163873f0e86070438d86e915820d24021823b1aa902de00e889f110a006444c82e1110202ac0fc859f00ba023c4488491111e012423d80350b5e0e7405b835719ea0b1c3a187450e82070437486fb14ce1f6c1a483cb151e09d420688430c92071c2fe8461113902de055805d020a221417088810042030c2b08405016d030e055805d011e2244248801d110a006444c82e1020a22042d785590b521de459580b78dba2272055c05d011e2244248888f00322264264872c811f007444f888500322264170810500ba00d4440845b17760eec25086a90d7e227444186d316a10176442801911320b8444089d10b1219cc17588911776207a01ac88500322264170888100ba274433982eb0069017644282e111020f341e48035903e22244484019910a017401a80190b0a0b843d7834b0c49006602e8018806b017401a8019912a2f6400c40358fea207c1de801d113e221402e808f111e0d2c1708881177607e444886730d3a074421589c309fe139c28780351196319c04d853f11b2227444186d118e5023e39687f5103e0174442808f0792050a047c01d113e221402e82e111021fd440f86031776224404784ff0a1e2004202888301330d5c67a89b30d85023e02e801d113e1fd440f888505c222045dd88910092122c1de86270a3211c420180e3108607fc059892480bb22143c2805d111e19940478843110a22741a08099112a26fc003877d187a34e204cc05d10f5023e02e888f003a059c44f405d910a1dd402e8891003a227c36a80ed16a202ac010405d910a1244215808f00ba220c3ba801d113e116c36a8627147a0d5c06687410e061d8c3ed85390a520d6c1ac8364811f10ac2488673003a227c24686d5082a221444387ed01c611cc4e184ff076a0ef417086890b0a22042ca889501d2012457685310ec61d2c0c5818f019a1e5c421802117660264303889c80bb1244339801d113e123444282e11102012405b81130222060c0c580a5108628b444e808f0ec6265402e8bd6816f124433981050e061c240ff86fb0b0a2bb41da8c188157007444f848d0c4e0b0c44883bb1032141401188950326012424681130316210c04c86631139023e57683b5003a227c20a848d0c4e041416180490b4e0f2c1ce80791032008c5eb40798ce612442158c7e804713dc2ae8622803f19a4443801d113e008c04781510f2e1c2437d86e90e061e94024848b086e0b0c44a801f082e01e42d3859f113218941da83c5073a16b43964079858614ec1da8625156a07e42bc83490d721adc03c401f910e007444f8023011e1c144c3802109162214055801f0746121c21d84c1050a227200fc7ed110e007444f8021003e008c04787090df60124245888505920d741af80890aea240c3b0866503f20ee444e8a6506521a4440140ab816e02ac164808986be0222047c049091614e40888187016e02ac044c6a70595008e010801f112219cc245801d113e0f2434480490046210c05981110e0619a444a855d13a207fc44c4023910a008c396405d8d12165400e889f110a15744e88ab503f222641a881ff10f21c74109402388060a1200fc01f0e5a2214202828509b2200450a401f803a227c44285050cca11fc44e878903de0ca414286ed0f2613041238c3710862eac44c401d910a1e140828885003a03cc44880c302b6223c50a8105110a007407988910112030c0ad888f05c219bc31b86b518221654440808f1132161400f81eb00ba1c7439289950c26008c27f8b6c80bb07e402481c90426070413a827f00862f1467d889d0dae05b44218b1914d5008e0828885003a03cc44880890186056c447808f113210542468a670f362a3c421805d05aa227200fc88103f2223c0828899082a12341ea86930a9e109400f8023001a06dc23884ff068e0b8c08d85fd0de615c40e081c90743152438e43478702184c4df8745113a1e6c16a41b788da21bc07f402388660d1c04d8474803f1a4c1ea888f009212341ce804b0796007c01187630eda265437687270c262a3c10986c90236210c13a851f0f021fc20adc2e10cde18dc21589c3006a34ac0e8809b02b6319a061c01d110a19bc04486b51822023c44c80f311220ef42c2855f0df212341da8aed0e961e5c44a84150d8a13fc2358669111e14b4654891f108613040614089910a03cc448849b0cde0e843648719003a069c0eb80890a8e0fac1b686c5020a1ad460881b70abe15dc31b81ea874303cc448849b003a221433786b50cae1a4c34a8c110bf607ac1de855f0d961c641c3841f03ad))) (q (q (ReplayFast.packedGroup 6 0x78c021428b8516010a19ec33d00850d0e1a18042866f0cdc02143478d220c0a044c3670d4e02241664345932a0b2a138c27109d50cfe3a08a3c83af075c29a83eb0851030e06180428443001c658416b8442010a0b4c16b02d109461288042864b2534331894485730ae406b8a9916aa1e7208cc345066a1abc26c811885ff178432342fb853230c2146c5f3067e0a341fc806884bf0b9c41d42438c7a20ea117c3450085082e17f8042841320ec0c4c1891049081e16e828e8313082441a82070652208c19d881f067e010c0c4834b041620e41708381104208bc147420984120626121820705ce062440f42078efa26fc1034243867e010c19d881f05c20ca44118821041620e41c0822f0b0a0622117c1f90cd6167403f88350e3a001c4ca87a519ea20fc53d822e841720941058243103e097c41d838b05f6145c335841d106a2bf459942fb86962c6a12fc20b0d66179c57e86ae8487294419d8d208417081c2eb83fd105e125457e88250d5a0cec336881e84130d2c334882e840f136424a8c9883ef17042e6857103c30784021419d8bca010a0c4c66b1069028632686530c9e13dc3e2894a812702840498456826b0da409a4151882214342eb85b70b6a125a097c68d0f3104561468325071d00162d680bd1a1a1322000c00103120014084c2e7003100160028189000219b408a81c68153045449d4005831207e400084f7000a16540f882e70032037405485a512ca14cc1f7847c815300040fc84f70b2a0424000843702a207e427b82070b2a07c41dd84d108fa17f432a865d07de311c313868908f606740fb85a50152258c106843d0b5604ba054c50501da2fc46a487e106be02a20fbc5a511fd06762d2894481531bb40544189833a00020b2c533004505460a880010b4e20e40b1c2eb0061054600086270062000417381f90b2a000417584f702c620f40b285330d5205420b2c2eb099205420b1c0b5000105462d2883480030004096c5a512c104a63c88151155d023617288ea805f0d5c18b8a3d102e0bd2014c4d9092a01f2000c1b705f6097c0fc83ef000a23ac2ca81f1058600a40008021005e010c4ce85e5051a0c9432582ef084606943fc402f804223ac2ca82c3046e00bc0128274809f0c8c67e402587de135c216804f075e15bc0128456809f135c34d83d30ebe1f141dd812909a2019c2c1863b0c72065c28b853707fe138c02687f0805f08dc017404b87c2192c29b84e30a5d00be08e832319fa1ff2000c00512ee00a417d825f03f200044ca8a3d11d6012c08e4001800a25dc1ab802905f6097c1e981f907de23ac10482070b2a00bc381872b0cce226c4ce8043062e012c51e873f0e821c6c3ed82f5023e000402782450b8208943fe8cf1086a1de426b87a6809f0d5c475890900a6013c0d1885a800300144bb82fb06ae07e41f78595133a010c18b82f5023e0bcc10e80290c4e097c25483d311d6082410381f303ee00bc0008245009e14441f0400188f60fbc48485950b821d742e987fd0e261dbc67886c3011a059409380010aea1de40c483ff1075013e1ab88eb1212013c029885b0672136c0ac404b81c6012c4a5850d0862143c239848f04e9012e07682e28053189c002897705f6097c25483df07a607e41f788eb1212082c10482070b2a07dc0f8802f0da604744ce8043068e008418b816310b60ce4014804b0e561f2c12182450d42085c02784c1099624f43608387071a1ef43c0404b8faa095c5f0850d129500a642d83ef0b2a26742e082250ba21ff458b802919e204b4025416386ae1b4c26983590eba17142e9876f0d7a1f843ef89bd0ea2063451e8bc302c615d21acc31706ae1a843e587d30e921cc40298244868f010c1918297026e33c43fe82e50582170441d80a50cca24f406b885b0b0e0c842698bf90e090bee12f83df07a607e41f7859512ea06dc05e85e112421de216acb510041097e0fc825f0b4e0b52171c2e510750b564b784c9059325d413ac6651279097e2ca81f903e2169c4b782479942174463385b90ae614341dd84d083b707945a941c78b4e24ea0c9c1db008500160c981c7000a067411dc2e7016b199c00c40a9841604441b380b5015100160ce81f90b2a15340f883ef092e15dc23e87dd058602fc34585bd000a079e009800900220e5a05fc5a712e100162a683ef0d2a0b9c23e85330b0a2f14123846716762b841b583810d5e02fc00281e70c3102fe173823b017d091e2a685330ce108ee34a86b5095e2b4c28e836b1aad071e0fc81f103261f740dbc5a712dd064e2d281f903e225840c9819d8b4e00c20c9c54d188e06cc37883ba82cf267402141518aaa0e6a0a1c67311c104be17d80b10e69046e0e785a504fe1b5420a887681e70b9c074c66b0031030e00389ee816f17341c989c10d4102ae451866f05d220941de8bbb11c2124439c8c7d00f1023e174882480bb006444d401f86ae0bca00cc01f112a19a400e889f110a006444c805d05d6207c02483a505c222042c4847b09ee223c1a5853309221a64448850501da023c11b81930222044c05281830316210c0328c89113a1b4c6a48b5106a20084193812f071d023e00c8899003a227c442805d074a0b8444082eb103e1624248889101da0d2c282804908f6010c04781130e0626540f787d5147a256c01083330596) (ReplayFast.packedGroup 6 0x264a28cd31069000e0fd866f0cd60b8417581c5029616bc00580090bc6192c21083e907d615ac504865500060a32004c66b038a052c2d782a900ae184400986550d2a32bc0d9800900220e540ce856a8027015c308866b038a052c2d782a90cde021c58a80090022004c32e83950ad615bc0ec819c810f185c17081c50cd6052c00585af05d619bc23b81990c96021c211808101221b24569851b14120a32048c2e100160ef4175838119da0a3433780c318b6263427d84b302fa02440aa419985c20714335814b00160ef417585e1051a030c50e405785c20714335814b001616bc17582a90cde015c32185e10baa06740e5819903662e2c28d828c8367195434a8caf001200440ec84bc83331b2c36283510d2a3264163878c80171ad464b866f0366111c3ee819904961b140058caf0401071617582e10cd619bc1c282910a5e0e24144847704ce071467685af0cde2b3c18786cb065a18ec2b58c6714390c3e28f828d8cce02aa133c1b3088e32b41dd414b829607ee173801c8297052c175866712c616c417081c5916220d45dd89451ace28120ccc447074a30b20a5c2eb0c4e071422383a503321634649814b12c60b9c333801c838b0db4458836b00420d44531873f03420b9c1c0801d038a199c4b1868b08c2072c18782aa838b0b0c33786b506f220d46af81c5128906661dd81b282b707b408cc66d0151042e36b86670f1d030e248815a810b1abc61e89bf09b22b22038c1e106b215c202cc2e700b2030c476808f010a09dc085807100621b5c424818b099a02940b940c380b2023c0428277021601c442480310232030c472819900de1b543bd419980b2023c04282770232030c0cc88e482170b9c04288df02160784582410b80b2023c04288df02320b0432c810b11ca340c0ccc7d70d5a0e1c53781988217021446f81190cca030c476408580b20214186822f066e0d0c4768031011e212436b818b09a612346b08bef0e0e23942e087930f3e07842c589950f4a0b742cd88a3009226b4531862915e1021602c81fb0982021405280d705ce00c4047810b109223b40c586d702e5021617381fb021623b413384250109099e16e88a3011e099c23f865d0cbe115424883bb11c22eec18e410b851a042a133c47f03f6042c173826705820a6c3c583af11ca198c476828d866a0e1c60e42678892110c0f08be883f70b9c0fd832b073a042c5cf82dd14520164018808f11da228c47086d7090603b420a85a7009208d442483cb0eda1bb40898183051a05740f0826686571ffc068845683f7042c5148059014a035c1738031011e23b442486d70316134c0b9c70716d22f22085c173045e0b9c3eb82e702e608bc26e84ef02162cc4356417385ce05cc0f0897a82e7016419582970a3a31541fc83b9090e0b9c16e8849014a1e2c4778031011e23b40b988a30316134c1fb840911c2050c21588cb076a07ea204c18b136e2da454243f78062189c47786850922110434388e10776130c2aa86830c190cae173802100b223bc01882e9011e23b40b985910656212416e84091146197c5a888e109221ce42468049019a0f761da876314c90cae047818b11da134c018802111de05cc16e88a316a223842158491019a1e4c383424f81b203241ee403b8cae0cac28e803b0705034623f8451058102ae45c83f71079025e375881a80b301641738097045e15d41a580d105ba023c47688a30ac2198c47280ab0856093a2bac2e704ee025c08cc22f1a05025e17380590d6a025c037811887ef2eec4a640d1893e034204bc3f704ee0b9c476809705ce15861a5855f8b0a0212228c1df0705025e17382dd1146023c33188e5012e222447043f785ce340a04bc3c900b2126c17482dd0cde11441de85fb08e2195c04b8aa684ab1a3412a414d81da2ba202cc2e705ba023c451805909ee2eec0a1405985ce0fdc47680590299114617482dd0b0a10941de873887ef08bc3eb87a90d1a0e1c356405985ce0d2c02c88ed045e030c1fe88570bfd016617388ef00620d2c368808505ce0b74451808f00620ba42c28b4f03f20ef40108b9100b201e447042b986fe15b2110c3f307ee1142021c22100850a3615c8042823304640214237851a010a08ac115008504a60948042809f08dc0274025846e00922a4c2370fd1151e11b8d788a7f08dc4384065846e019229dc23710c114e611b8be4854f0a9c0214335866a010a296ca75008514a665280428a431f2402143338666010a02cc059008514763f780428a331c8c021403b8076010a0ecc23703b108fe11f804284ab095402145118c2a010a275c2371ab906d611b81b489b7293402144cb846e264a134c23704d1121e6b9804288ff283c021446d846e35c2235cd630085119e643804288c327d4021443b969a010a1ecc3d9008510d662f804288532dec02144259526010a1bfc37f0085107e3d8804285fb0bf40214137846e04da204cbb700850fe65b7804287c308dc38843cd8e1a010a034c069008501460288042878b08dc55843b99512010a1d3ca7300850e8e508804280cf08dc0334227844e010a1cfc2370bf10e1e2ef804286d317740214367846e17da111c223008508ce11b823286cb17c4021435d8be6010a129c2530085096612c804286b717a402143598bde010a195c32b0085077e0ef804283c7)) (q (ReplayFast.packedGroup 6 0xb6c16088b70672095c00e87cb100d035e2298747014a035c071801d09a6062c08686a085e7205424786390f4e14d424b81fd032d0bb6001811c849f1a7c2b48457049e0b52168c12d0b3e0fbc05f85950cb20b442b782d5169633c2168c12d017e0ebc5a9811c856f000c65083ef08fa0adc2b4867703620b4421680030cc212c422b8d3705ab199c02e42b787de117431c85830bfa11f40018ca1033a008c15b82db02390ade2168003116e08040dd8661096a1a6c2588021062e036c3f08b410da62052096cc47000604b205fc2b70b3e02fc15b859507de0b543fe85db0b4e25bc27b85330c190b561f782b70b2a169c0f6896f09ee0f8a15bc5950006167c4ba80bd0b5a178400283a90ae60994189424f83ba0adc12742a589c20072149c4df003903f632385ed0bb603f210fc50f108212fa0b4c49914a9049617982f5043e04940b4428d817a342a145c003017a09b6332897484cf02f40d4c66312e905c634a83be822f160c32140bd8352045c34784d914a2000c05e824b12c1045e001826711d504060b8811710ce0402133c2670bae1a344bf864700062862133c003179601f40018495017a25842a0833b049719ac02e412185e62f0c10c812081fb0ff41ff80fc8477342c44d42378cba15ac1d68778841b287400c41c587c223a20d7c8ed033223a20d5c0d7003905a61e787288037006c33481aa82c31b540b4816111a1066e0cd801c803706bc60b82eb05d2006a0d5c1ab03890766261894c835719ac0d5849d035e0bac0ec41fb83f20e8403f41d991da00fc47241c585d200620d7c2e905d6020a0a1c4c3028506ae17588de8197032c00e4023838a06ac44f866712f219ac4b280070cda25044bb800312e6008c35584f3003a194454e40238356227c33389790cda2504335896512ee29ec0d782c30bda176c3b381d9093a1244011883e83b31a242b18852838b06ac44f866712f229c40d5889f0cda2504333852112f106f62e584cf180906d619e801c80cb0c6c032801c8367118c00e4095812a14da0ccc27f0b9a06620d7c8bb100a25da02dc27f0396016a0d1c1a3003902a619980a88047000c4a783bb03b2008a0d5ca9711dd06662d382a4803b007442d4189879a0e3a0b1c1f1106d05560de81b48207123c56640f390e62cdc11182a3117e0fc4145825281870a646304097885e1ed201dc42d007501e6404820e803b00741758848803b00741708848803b2a2c0cc801d00f2025c42781b31091025e2ae83ef0cde14cc2c78677020611f417c8c77037609b200ec079012e2a2c00e409780f20aa4176881b0dd60ef4061829280f3217c42482e705c200640798097077a058c0aa866d079219cc422800310b2213c21580791196114c0108527169e1b4442e416390aa34ac334884e82ab000c42c80f310be212417088450daa2d3c4238097077a0b9c00c829300f319cc248842b00f226ac4e1800d1196114c45f84ad0fe503ce42482e105ce006440d80f3109e212400188590cd2215401183b502c615740aa8757008503ce42482e105ce00640c484f7000615740b240e98c06167431781ff0f6d02a61ad822f0d5a1a3400188eb046e244a034c003035d015e2ec8644806b029c3e8401381b214a432e842480170a6c0648424801305ac12940038c4e00c411d82e7003200d409f80e9086e000c313866b0419000e17082e7003200d40748413185203a4009803508260b9c00c814b01d200d420982e70032000c3f380e900ae00241738019006a104c333894c801303a402b8013077600d420985af05ce0b84004850500d202ac27b83ef0152163c23e845d0cee008400581bb0bfa14e41ab80db0fc21b0a034c0e900ae0eec17080090da62d440108bbb015100d607482e10012004c001803500ae0eec034881b108a217c04b88510d52161442e86bf0da60b52034c03500260b9c00c82e1001201a441086670122010c45c406981d200d402b801305ce0064170800900d203cc0488043051903ce01a806901d2015c1dd85af05ce0064170800907de163c048800a80d303a402b8013077610dc173801905c200240018627107e01a4354814a80d320c40fc81ab06220d3c1464035838a03a400982e105ce006400480351042199c04888b900d2095461c403581d2004c1708a5905ce0064004800301e620d44b289450162199c24180490122053401a8962838b0b9c0ccc019031319ac42a41638cca217208cc1190031052e333883c81d30b9c00c8627023102a635f858480af19cc24889d0806b0ccc01040098152016400c801300ae0b8400485af02aa00d40b1828c801302a402c8a170026015c170819914b20024054805901d102a6313803103f60b840c480130c4e052c45888ad14b219a4054414b83f607140c482e70032072c0a58013000607e40e4871d132a092c192876b129e0c441fe828484970b9c1de82e1002634ac50b41fb838a062422d82e700320b84009866b001107665dd88ba838b189c0cc80a903670b9c336801883330d2c2c441898026189c2d7803500620b840aa816305ce05f605a80aa82c716bc3138031000e276c2f08b3305fe0e2432584950a26362c3bc415589ee0374147414b8026189c0c4883d047600c2048c1cb0a85021e02c801880af189c01840138c4e058a001c627000600c2005c19309b5) (ReplayFast.packedGroup 6 0x70a088c04901da12141b08111014a11641fe818b077106060bf88e500f6017402c846d0062168c2e48003038a023c178871f0f46156c1ce87210f761c94533804900de29ec01388df08f612441a588e1082a03b431881110bfa02941c2837714a606020bfc07b00ba023c161806f14f6009c46f803f092223841dd8bbb0aba0fbc37780c30b1d01ee154807a82070ee4357408588ea05fc1d6405f88220db41c284d504c20eea013ccff010a017c5828027086e199427b82e911da161416e82ad09421894232870e810b2c1402f8437040d009e04282bd160a021402f84370aba1ff417c80271345021602f808f00b210dc018800305ba07fc160829b053207143c58b050aba08dc17c8625020617041ce83f3091601241da83c70eda1d2c39387bb042607c415b85fd0b6e18c41cf8415010907fe15782b303820b7402f84f700b210dc265855d07de19dc1da820700b2000c0e2808f0a9600c202fc05f160a00c42cd808f00b2000c16e81fe84e30e14138837883ff01240e288a303f2084c392872114ce1eec54783d1035d017e58281ff077a340c003805e813b29ec13085ea80bf023c174809d11c2017c3d0409d94f609841e4847106f20b74237809d17010f460038b1d0efa30f44df82a5159107fe16e808f00b2000c0e28031114607e41a481ff0e390f3e168845c82b30ed42a5413f827e13e2033c13f00cd04ee09f813a827304fc09c401d82b200720abc15700390efe201801c8323064400e40d581aa0072069c0d30039067e0cf801c877313cc00e4327864e00721a0c34100390ce619c801c818f031c00e40c5818a00721d9c4f100390ec627a801c825704ac00e43ad8d6a148a1d2c6b5087d0e2e35a83e687131ad431040238d9e008a1c2c6c500450de6364802286ef1b1c01143718d96008a1b7c4e500450db62bb802286d70dc4011435f86de008a1adc51b00450d3e28f8022868715fc011433d86d6008a19ac36d00450cce30b8022865f1844011432d888e008a192c37700450c762a68022862f1a5401143158d26008a189c67900450c4633d8022861f1a5c0114121862a0482029c31500a5074e2cf81d280970a8402542a38efa1522102c55704090216003808482a3176c0a841938546146207ec00701f9050e0a18a7a81e7064c079405b8636016a15cc193057100160018004860f197c40e42ff886e20aa179c6530e710bb65ff88de85af1a6c4cb42d58d220cba168c3b10a65099e3468266817f153c05f41b789b206da01dc29700750b3e0018ca08417001c105422d800608b215bc4f70f550a7e02c808c8217000c085408181020c1a13cc3d1105109b61f7884a84cf176c66a42259026000c4074171893e008a099c83b000620e207cc90900062412045c4ef0a59013e05d80ad0dc9009601283af04ce2582012c26d017a25d45a983b307de013c69b844d089e08940ee8ca102e205d431c80250a1a143c179404f84da0ecc5a980bd12ea022c0278cf0811714441f782e50ada1d6c160804d071605c426b833910ce019c01285830c7214dc04584e300e9013e1f785690c86192c02785830846135c4f9807510ce145409983bb014603e425f426d883a2f8a0dbc68f14a100060db80010b2a167c1f786f50a9a111c2c98265077610ac136807d19421d6c5248c7b0a8a015c1d78bce84db2cec64f81bb05ae2d92132c3d5096d098624d8022849f099432040d18cbe03420e3c659058105760ae801c82cf0aa41774001825a059c0018103021200040b380030cda071a0b3c0011432000449e81b711d608b4136416596a633c456c8790821b0b6c02e40af826e0082053c2df11d5022626986d30a0a120c07684091a92267c05780a706be1e4c3cf89950dda0222081c5a711d10006000859f036e13dc09685950b4e07b41708164817f0da42944001825a000416a80be809703ec2158279096a028c2268acc800304b42ca80030b3e04342e883af0ffa0fbc31381ed03ba33c41c18d370002013c26b845310ce012c28a83bb0846040c2c18075026612fc1f680f98c9a03e433b41038c86134422e8d0904c1013e2e887fd07de000c63382470ae6190c127845d0a5e09841dd84e702050006011812d017e1b4c001859f0b2a04343fe81dd1a6e17441d7838316a633c41f781670c4e07b415b804f00420b6c45b8001059e0a7c05042cf8cc209e433b84b107da0eec2348452856f000c3fe85d10752319c123857305b6015e13080571895093e3268d09037306e42df41a7862e0082012c3ef00060eec4a5845d09a2193468481f10049035e216850d0f8a12d425887cf107610e402480d6821b04b40018ca1085a06742cf83ef0c4e07b405f80230b2a0434329864d1a12028445b8001034e15a408e81e503ba013c69b802108ae115426b841b08f6038c20382ce834f000c08e802587de15bc1d78003116e32840ce8023049e0b94026883b090a01240768025004230ec0a6802f0e8a029453382c102260ce40a0801c804b0fbc2b783af033a178c0018c55004a0c8c03381b9026a0fc429781a71065093e369850518e6008462a82e50646007441d82c109a60294204410d825a000c650842d033a17042cf83ef0c4e07b401180bf0b2a0adc1dd82d10cc212d434d84b100420c5c127856f05da1f3c41d804905e61b4c21c80d7089a)))) (q (q (q (ReplayFast.packedGroup 6 0x22d204ac343030900761df815d012a0072014c27d017a00fc01482e105be0b6c104812f02b20d040c4c96f0ca201720acc27d007e01bc0e1812f017a04ee09d86ac825f00fc13e806f066a08dc0ac83910312119c359402984fa02f4037803f05620acc014812f06e20de453d82ef067625fc09dcc3d027504be13e803f00de0acc03d812f14f60bbc19d853d0cd209da097c171005209f401f806f05620acc1bb812f06760bbc01f827d06760a2400c412f817a1abc24a812f056e04ec4bf42b78d5a16dc5c5402984fa00fc03782b107221abc0c4837914f60954014418986de13b40c442b3807e0b9413d413b8b6e0d9a097c12f0565003e09d800f07890ace2028c3d06cd0ac613e806f007e0e0429e827b05ce13f2157cc3d17150a7e18b84d7085a009c5e08139097d0a7618e831506da0dda14ac323061e0a5c1bc8661060a0dbc0b8842f0275063e191830f197d011607180ed008a252a080c48f0202126426b807d062a0db40c7414781da00cc24281468203098402281010a690a2e173827a851319ac03d424f861e093a13ec03f00f609ec0d4c2e7035109ee125807a84d3198c03d426380b20a7c41d425d86da0e1212dc66900f50886104883c80bf0c7418a805e825b0cf4193830280f7088444a8d6500f62392047c33d06ed01ee03d826912c2023c13188350b8204b412d825d0681096e001895f04fe088444a88350396096c49b825d07721abc03786d5040d09761108091112901ee13489610006257c13188350442225412e807b0ca20d02137c6e1042909a611088950722023c1c3835d192a1b8c501424f867a0de2041c3bf0105023e4b082eb106a2584047868d0d5a0d0411088950006257c3288254811f088444a824f192a023c12d893709de1acc1c8896100060bac4af86511069093e127825d926e096e110866d1129093e3478bf6846f05c40ac4221844225820cfc19f00e9088617388e4827f151c09f4207882a21d203dc00307fa01ea0e1c33506220dda0bfc31d065a05fc09e81c283ff0d4c1aa8ac506f507a6247894a838b25bc2d0896083730c741b6831503721352039c31518cd00d637689bd006a01ca0e1c32d06ed04462478110837b196432b88648363219435841af8256055a0d3c44f17e504861ab8120831f09841898384831b0984189869c824f02f40018975024e000c26b828b1279049e1678126830b0c741bb4181891e1434006417f86d60d7c03a415986220cd41bc41438c9e0af4416844f0add04f618e8655062e0c540f3845c824f198c4b0411b862e0c5403e4117834e25d2075c289022d032e2aa850a813f027c06580e681d3011c13e818c81cf017419d80688197000c0658005817a001c00285e1078216f42b9824e819719ac4b0409f8006132427e408f86820ec4359408386821aca022c42b091e09843a3403f804623aa018c0cb0895008e01f88ed0046020a013c4d713e5008e011808f007e23b401388df00620ef404f86d70da20b744518bbb0089027e0478023009200c42ce80590006071401f82dd114607e404f8213101206ba04fc3bd00b2000c0e2803f11da00c42e6808f004e237c5dd80e9008b2384215809c806712145544023807e23b42af803f0046239401388df069612744128031000600cc02e8059035e07140e7809f0f8500ce01f8c428047008c01388df01d6039c3c58045089a00ca073c023004e237c1d780e7006700cc17c40eb804e237c24883bb0046157427b83ef08fa117401f88ed0696042c24e882511c218740dd81b111461afc17c856d13a622f41d485b70cc22d4418b8ac881cf008c01388df093a20941a5803f0062000c1d782f901ce078c44281af101209a2022c0230aba13dc01388df09220eec1f7845d08fa09bc01f8003001e10bc2c782a10cc216ec1c4831718ce2b2412e83650006011412e40e780b213dc24883bb000615741f786ef04ba1174022c4570b6e13aa011c02711be124447083b700620d2c24e8825027a2bb401388df093a209424888e101d60edc018859b0696105401f88ed021611ec46b87f70ec61d2c0f787a50f76140414e80230bfa18b431985cb04f5008e018802711be0d2c20a849d104a00fc476810b08f61d2c3cb870b0b36124447083b70ec61e9414e81ef0a021d240ac80e701d6046c16184c30286235c3fb817f0d4619d4022818f0e261d54298812706c613fc01188bd17120bd20bfc74b0f2e1d944cc810b099e06f42958b8909fe008e18783250045056601388df092223841db80310b360d2c20a803f11da042c0ac86050ec61d2c3d287bb0afa096c3194159804e237c24888e1076e00c41a5849d15da209209ec02711be124447083b700620d2c24e882508f6300c0f4411b804e237c24888e1093a21b44124111885608840c2407b86960a8a01fc13d00f6009c46f8031011e044401f800709220d2c47083bb0daa130c27b855d07de1bbc23e8ce1052a07c445e8a5b11450446472808f00b201ec01388df0062000c08888e10922046c1fe82a305762e7a088c08f0092016400181c500f6009c46f803105ba241c08d88a30e3a0b5407682b080f701ec45182dd027901ee018807b00ba01640bf88e50b92168c2368003038a0b0c04782e900de29ec01388df05e21c7c39287a314ce156c1ce8181022223842158c1902b2) (ReplayFast.packedGroup 6 0x23640f340518052189c69b829903ba0fbc1e983df09ae10b434d853b073e0144061839d089a1ff44a58553090a06fc2518229081a065c28b4025805234dc0ee83ef12de0f043ad85b30ade135c216844d004a18fc0ba4081805234dc14c81dd035a032406c83ef0a2208fc4b786d10102008418c835701b6050459087d30fc2252c050837d13b22cfc24784ff024a11cc3a680e3067d0206014822301e604a41bf81fd09ae1a6c09a819706120f3425c8251010214da054c029009222dc17d8093064202a404b86d104fe02bc17881c105820a5c5a98021075e05040f48a0c815f1c7c392899914ce1d4c260814710ce252a04bc09712dd02a601484d7085a219c22b894b075e05040578790812f00a41e08247059e03ac100409380520bec00584250f22004c61984d71935015e01488b707de062c26980890da6252c02b80a51a6e077414c817312de0f0428885b30eb615bc19085c1089a035a02bc029102622dc04480a10da6134c0c58001020a0fbc024843900e60c84043896f0782015c010835704ae2d1438187150e3a1e4c3e58503010700f40a48ae3081e1a842e286e480e700a4082843905f60fbc288800b085225bc3c88021082a0ebc18c81f70f9900ee014810507de0ce40d5808b00760c74036808312de045c02480870366068c0ae8157010214dc1b7817103aa35ac14d809300e61982043c02904fe173400086d7027e10e420a81c1016e128c0ac82c0807700a419c808b035622dc01d81b30346219c0ab894b023e03b40178021052e04ac679403b805200ec45b808b0002041421b86d3010e173413f8097022e00841ab8b090c0204fc02484150872073405b84a3098a133c1a640978052022c13f81ab00020a5c16081c1027d022e01481ab05f6002c2128791017e30cc0c281ce810f00a436981ab05f622dc000810507de25bc1e0851100ae045c0108b510142095c381871d0f26012421c818715c6021c3a6871b0e821f6461d81631681021e014835712de14443698813003e0bd410e8219010e1d043ed8b4105b22762043c029023e0f044098c3b147a07c407180e5048e0fb425483db002e1b6a02bc02907820fbc1328511052e0b046788137048e01f4167857300ad020e0148297061e0b0404b866080db00a41f783c104ca0c74196817f027a125c22e838500da312c1dd835b0eb501ee19e829480a300a41f7848f1a4e1f1201dc559005300a401f82db04f500a612d814d04f600a401f825b010e020c02c8337116e00ec134897503d61b545a780210d2211aa01dc08300b222dc1318029007e0cdc12d808704d225d40f586d50076252c5a88d4900420d4428e8691052e2f6c1a3808b083e1dcc113807c807700a4043803f01060cdc02c825b03d61b5445b826300a2062c215850d091a012401d87030ec61e4c2c3811315da0ed4083403b8856143401d802101060164014803f015216d4043833704b607ac36a80cd04ae195432e85550f0e10f40d8403b81060a5c33e80d10075014601f827d00f6014412540e78c1e095c246804907b9014607383b9010606d402c8050839f0a4c03e40e784b6020c176825501cd071635782a5055d05e61528c98810f021c12d814d927a020c02c8a1681a7077c06982c0810f021c01f403b810608bc34883d900761e1c43241158a0e04520a0c35700921214076814d12b61cfc3a2871b14ce0bd40a08112810f01ec331808302f20a24043417992ea0e440bc41bd91720e441fe88b9074e1b8c15340f185061062077c0ef01e105e61fe80508277031c09d41118d9a0216042846e81cf0ec40bc4083807e0a2c13484fd005200fc073862712ea020c1fe827b06760b5452886b30546008408881bd08f60ffc4a580a5107601240a684ba810700a401f828900ba01ec0738627038a073c2e4827f0daa0b9409f405386ae1ccc39b87490faa1cbc02989d90d8618ac122401d886e0d040d1808303520bfc4898a95003907b636a8a2b13ce30da084c109007d00761fd801c81cf09ec0f6806304d2000c0f6827b0552039c0cf41eb92de01a449e418583560ecc1d5832a82a30c4c18b835b06f104ee06a8790805301ec331802880df0ccc1394029827607ac02c897500de00fc09d8059005201ec0c2826302a226c413b410781c6041c4c541eb80f6285c0f5866b113907ae09d803f00f601bc12a83910dc6022c33581ea840f12b41384179854a1b7a0a8c1b504aa320c357413b846e04ec01486d700f609fc2d185c9039e09ec01f82e505ce04fe103883a827709ec01f813f041208dc313827b02f20c7401f802900de25fc19d853f187a04ec52882db06ce0ddc1c2836b06be14943e2829904020b9c0a8413f856600fc13d8209046e189c13d803f005201bc19d813e856700fc13d833904b609dc104806f020508de03d866304f605e401f819f013e018a0cfc975000625c20c8c191033d023e187808e83531a7c20586ae82f301ec01f827b02f206a2104c2e712e905e601f827b06760b6c03782a9056601ec12f8209027605e413f82b1046e22da158c2e7007d08de0e781f9160616641a8871d06ee265453d83131a9e0b2a104c03f04f60aa400180e781ce13f20e1c31d0aaa19820c2c22f00b211aa068c059045e248430f844501a104fe61e86ad027e1aba0acc39d09821ffa097c8b70006)) (q (ReplayFast.packedGroup 6 0x1dc431a85fd0c02173c042802106521ac42608921186e16fc3cf8795042e1cec39887270482093459c81450dee013a042c5050daa0d5c5f08c7303da1f840f984c701cd016e05f802500ba00144b7827f0396000436a89091026015c249842b010a00840668b210e3a1cac39987b71672085402d824d0ee2011c02080ad0c020484372812300aa1d3c26384aa8063009402e800512de1b544758415116e242440980bf000e12a426e803112961414000827f01261dc431a86010b82173c02586b1065200845f08c730fc207cc073c73b009e0932049c27f0396120428287b70f861f044ca81ef0faa1c9c3cd880b02c209bc03f4031804a137445b80bf00ae124c0428031089600840528357049a053c399408181fa02040b88093032a0a7c0cd4083820e020c0dc4075820e01d2018c3b900610376215849309ba0d6c0498031134e1f1c23980f50271035604080fc80eb11f40658074815f0c7405f8025000e041c3558c0f0d5a13bc5c5836d053a05542df408580ae041c249850d0856024c0578084817f23ac0218024810b015c08384930a1a1b640424093885a0b5c09e80af07b502060b884d70a6901d6083847d16ba117202bc0d50046015c00380d509ee03cc08382e10d120b4433b858f08fa02fc065405781aa0ac400c802305c2052c06a84f701e6041c03a868905a219dc22e858f08fa015c04080bf0b6e06ec0548317038501d606a80f309ee041c03a809301ba16dc1e740dd81e613dc0018107073e13ac03988c301e20eec33b40938202035203ac0d501e613dc01180dd0216041c08080750126039c08480ed0d3603c40f386768217042c36a819e81cf008415880f309ee037408380b51172067c1ab80e68213042427b80f3020e21cc0c9858f072e0b5c0f3410980da05d4078410181e613dc08382d302010096484802481ab24240848437004a090c47582db0359012e00383b906821ac2017c2a10856012c07d8b3d005e028a063c06d01aa1292025c3db0526031c02584a48213042421b89751076055c15488eb035b027c02181890353001c1a081a882af042402e88eb12ea001c19d812918b901c60ae8157035a01c20d8c42d091e087a0d6c15d000e08bc00586b1072a113c1d1410992121a7c08440259a160092060c1cb0181059e1938136827b1a6c09e410982ce0096084802511d5043618a80a880530a444194025821a0092002c005005106763f280288287050c01441878ff600a20c2c1db005105a60b4802881fb03f40144181843600a20bfc267005105ee619802880030004014417785f600a2009c0130051002e00580288187030c014407180e200a20bac1e300510596212802882c70b3c014415d86b200a20acc1e10051010e021802882af14a4014414d886a00a20a4c2b90051051e105802882830a3c014413f8efa00a209ec863005104d61838028825326fc0144007800e00a2092c22d0051046e3128028820f0fbc0144105847e00a2080c58b005103ce2ae802881e30be401440ed917e00a2075cc8b0051039659b802881bf10ec01440db91b200a206bc67f005103466788028817f274c01440af948a00a2054cc67005102862148028812f2f340144015802a00a204acadf0051024e1b480288107176c01440818ade00a203dc563005101de0f2802880eb0d940144073875200a2036c3af0051017e2b5802880af15b401440518ae200a2022c551005100ee2a78028806b067401440338bc200a2017c17b0759009601f805d05c625d44758029020a017445b803b004a0c74036896f005e0cdc1918033008a0404024894b090a00d405280d90192037c0f8805f04da01cc0b240358052041408083bb12960c7445b83ef00ae00a41918337063a0fbc156803507020a740288657085a0ddc04a8c67046615bc2c081be80a300a41f781c3062e046c63388290ae100d60148485009201141918021063a0fbc1c0829d00a2195c1c18379012a005c27f836f08be01d43c48077006901460148661062e046c63382790ae100ce2e6830d17dd00be014806d12de0c7445b810507de00bc022807b020201244a583bb090a00cc02880a51a6e037c0ee829903e2017c13681bf00e70d0c119405180520c741f7805100af33c40ed8677085e19842b3811b0932115a028c02900660c741f781c705822d4c1d78c33141a15c4200825d09d500ce01481e1012634dc06c823f0532070c17e811a805f00bc1908050805f1b5c269818b02e602940394025805200ec45b800107de10dc017830d066e0c8c0108033028208c44a5848f00ae34dc15f82b5004a036c36887c30fa61f841c9875309d2276202bc48f116e219c01384c100ae1b443a983990f95015e01483ef12de025c1e081dd0eb500ce01488b70002022405080290da6134c0c58357102604141f78439168a140c0198257078225bc028c5cd17dd00ce02484d303161c0c38a871d0f261f2c041402f805222dc01d881300020fbc21b8057009202a40528d37035a077414c80810642009436885cd04fe00cc118894b091e0144010835701b6033458487c30fa61c7430080f106fa0f9410981230aca00ba028cd37053203240828051015d00ce13f85cd0da20c84024848501da00cc38187050e1207bc0bb89990dfe0df4078862f0c021422057c029091e10ac286818102d2) (ReplayFast.packedGroup 6 0x1c8438087bb07960e74029830f011e17f41358631025a170432e865f000a1a1c02f4053802a006c53d8019009e2872023c001002a0b84175804300320104055802f006f19b449f40178002005400d8a7b00060cf40478017049d00c600080150006006417582e1021e056c017c001002a006c53d83bd09222e1c21581d106b6001408680ea8037005417580150032006c01b8001005e005400c80310036180c02080470ca20192023c0010b36005400c80c10e3a1e941708001135a22e2020c0b5002900c600a8019008600c450e40378cce0882018c001002a006c1a582e1008600bc3018019077a199c0de80ab0ce62e1c21581d10a1e13fc00280a90132036c010402f8036005400c802f0396056c0008015000620e41de82e1021e22d4339884d0392038c38e899514c1007600e8050805f005400c80430cce067a00dc001002a006401786030b36006c0188243104209fc0e581f900f21dc2018c01b005e005400c8651002a006433380530002005400c800706821ab42e080e10f861c9c060401b8036005400c8043143900be00d802b8232005200dc01505c2000400a801900060ef400d830b021e180c36a802f00620c6c26184150b3620c447b848d016200ac0d0803701060aaa018c001002a000c1de801b021e006433381d9000e0d04081402f8002005400183bd0036043c00c86670086076200dc6730856124408888cb08a50056017801500ba00c450c81a50036342a018c02f05be000402e88b70062180c2cd81fb0086342a018c01500ba0a344b7402f80ba005441d811d12ea02f402180650ca225ba00dc3ff01a9005600d80150c4e204c484805d082a00c411d8043005e008402a894b0902328c019c001076e072c2cd81f9170600cc03f8b990082011c38e81f501dd0156000823b0036010c01880150b3601741de83131432000407b8bb1116e038c0fc8080806700041a9860516f900c600a805d107608ec0218651006100be0038329067a10146bb807b012d005611d800700ba25bc01986ad002a0b7c0178242802b000402e801b047625bc01984050042061c00a80430636001c45b859f03f22864490832f02fe085c02a835110d6298a02ac37700aa0c4c240894a80ab00041b8837709fe0c4c4a583b70af60f5a00dccc9003500ae000859b0daa1d943ca87b90fb200043018427082a0384015863302de173c2e18281174a1a8c02a815f11a101a620b8286803724f404282df000208ec00380851076017401781eb00d2130c021894b046206240c083b9003500be1a080910721006e09d80010d0210ac1de80c7094a1e740398777005e03ec59e801b0972028a042c93d000208ec042805d077a0234313859b0c061b5445b84c3169e07ec4a5823100420e440a3849302222484329822704560e940bf408d800208ec02e8813121222dc0f5834106520e4401081cb06ae33d439f874303421c6c374824d14ba02ec02380b8810b08ec02e883b03520244021403780021edc3e187a50faa1bb42bc86bd058a00da041c37501c1020653089df00fd01ee259881100e300041ef8206802b001c1a086af0d5a0a9400a405b82ba01c40058013033900260cb838d0011003e189829706460cf4187824f011e063c1828151069e003a029c001033e180c17088b903f2072c13f859d0742083a025c00103f20d143e5403b80b6197402280d30735008e21781348037195432e803b1629005e434826b0601000600b80230002005c025801b05c20b9c0a080430032046c1da866d00a5012e00b804b00460b9c00b4053802e000c000882f0eae24ea025c001041a005e475804b05b6005a018c34100a604fa00bc017000223ac0188a1900eb001c0db809712fd019600383bf06821aba02dc29b018a0592012c0c5035d005e45b8031004a012c02d88eb063a001c000893d1212041c04f804305ca25bc13f897f14a220ec2e08097095e12b424480b31696030c1c287910bfa005c20a85a704921f0c318405b809600c44758057963a001c52880538252320a027c007068204a40e240258062001c45b8001127a041c475809f12de1b5402582e50676009441d848904fe129c20a85a7009205b4027802116a2252c286821101a2014c2e080970c6a10c406687b680a7001c358805107620e740d383cb026a03343b1404f800e013c04b82a517b9013e000893d11d60b9441d84890676027c4b78d5109820ec4027894b186e1b9c1e1404f852e001c083850d0422035c67081350f7e0142025c001143100c600082c8804f0294050402582ba001c4bf401d998e0962002c47501360032000c0570036000405380568003009402b8107006200041ff8005063a0202002c057004a00c400083fd07fe0174002896f017e10dc03288b71212204c00388eb0c8e069400e80fd050a170429a8027004213fc05281cb00a60932018c08d00ad000601280070062000404b804b0776020c49086aa809700940188001012e001c08387c511d6009420280ae800300c418e802500ba00144b78415017e001c02b8107085a03741dd80750002072c13f8c0f085a02fc21b802500ca001c02b81070b8201ec52980a517d60aac065873709aa1bfc0674031804a0174002896f082a02fc21b8065116e24244098007020e23ac36a8031012e012c00081cb04fe016c4a585050126))) (q (q (ReplayFast.packedGroup 5 0x1f0c39382e7069220ea004c00505ca002200ac16300a1002600080170d3e001409781331776002400f896f1296006400e802500ee0af4068804d002a0014191813708660a5c247816908aa019c03e80ed0456065c0148130804b000400b812f0266002434f801f00322eec4a5896f002a00040028323052e0b0400b83bd091e10ac69b80c9001a19340128127043e058a012c001077a10ac0028323052e0b04064848f001a193407282050152113c0d8401f85ce001200ec1a3000a0ce400e80158cca0cc2004c001000a01640ac833712de00d41fa825304b2085c00a8009004233d418c873f0e36007a004c001000a0cdc01a815907ea094c004816b044e04541c5831e802b001419b815900b200ec0458014803b0a5c0d981ab004a05dc01182c10f66115a00dc2e50009005e00282e50002167c369801709a6006c20a801d004f0c8405b401d8002006c00b84d30da6001402c8263116e062c5a78173004e008200dc001002e134c369801d064203e4097813303f2006c0e4834903a608f402586a08037000424684d30b3e1b4c38e87250f4a1f54533879b0072006c4d6401d8002005c3698005077a01640ac833704c603e4097896f011200d41fa894b04a6096400e84a7198e0bcc04a805102ca196c465401d800a098c19b815900b2002c009842b033a2d4c3c8805102ca088c22680a50042161c066870280370004304860b09a61b4c0c5802d00d2103c5da86a2802f00042cf8005002e180c00d81990f6e1e944d68c248037001419c80590cca022c13b4017800a0ce40308133091a005c002869f05ce00640088274803300040fc8021022e33d41ab873f0e860b1c38d86e9003e08e41a44011800200140d581f91722252c215804906720a5c16081c101a229740b3812b0e3a1c941f6899514ce038c08982cd03060d4401288110766036c0084017800a0ce402c8159007625bc045803507ea007200accc700a1001600a82e10002005400b82eb000a0064001801b021e010411080ab0ca2010a00bc01505c2005417580010036010400280150032000c08780ab0086194441387e31062208420a84810066008419480168037005400c82eb005e2c6c020801505d600bc0158005003219440218036800b000400a800500ca006c175817d05c2005200dc001000a068c00a801b00060ef417583c904c2027417081d708e210cc03580fe800b0054175801505c200040028041002a006c53d80ab0682005c0274005802a0b840208015003629ec002883d000e0d040278285025230f40bc4005800200bc0188415008e09fc00a801b14f6166c00c8003077a123402480c10e4a) (ReplayFast.packedGroup 4 0x8c40058017001e00845348a630d4a1c7438f872503ea1c5c53380e9007a07fa005c00100120c4c0018005077a056419b80350016004c0068b530f22059422680e48023001419c801105ce0062008c0050266123403180011776001419c81ab02ee080c01181f90d3e00241de80030116252c00883130042045c00a81c1030a03440e482c70e3a0d444ca87490596038c23c89ed069e047c29782f7071e085c0378190802b000c0d582c10cba2d4c0bd806d0526005200dc0011776252c2158009062601244848005077a1c2c11a879f01c61c9c23c81d306b6056406f814d00f9006641d804908721a7c002808b0356004408b8086802f000402487430e8a1ba453381d30225002600d8005184a005c0048005003200741738074803b082400240198002180c00286d500320b9c000800506761b540fc86031076015c0b6893d00b609fc0a9873c803300042ce81f912ea20f402c804904fe084c404873c802f0024002819f024a018a004c00505ca00146128001001216743688603000a005c0e081590b9a09fc31787c30e4e072412f4017800200240fc86d10c4e005c002801900b2098c1b98b4f172200844a580a104ea00040028059077a123c69b80d9020a232c02281490c9a050c0d84019800207e42ce86d10c0600142e6827f0c5e)) (q (ReplayFast.packedGroup 2 0x2a001c0050006001e1738001000a002441d89751776001c092897f14a2252c04b831300e1000e00280030017199413b40038002004426980030b3a1b5c20a80270002000c20a86d70c4e0044002805904c610e41b9801a800700140318001002204cc0c5848d1776089407c84d3086e002400280031296) (ReplayFast.packedGroup 1 0xfc00282db000a0b940028c25000a001c00282e70002000c0028009077a20ec5dd894b031a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h36 h58 h60 h92 h100 h122 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z964 u84 84),(R u37 (R u7 Z1973 7) 37),Z2808⟩,⟨⟨(R u71 Z364 71),Z4017,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1198,(R u36 Z2228 36),(R u121 Z3041 121)⟩,⟨⟨Z544,Z4092,Z544,Z544⟩,Z1494,Z2383,Z3401⟩,⟨(R u71 Z751 71),(R u92 Z1633 92),Z2626,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,Z2053,Z2856⟩,⟨⟨(R u65 Z431 65),Z4034,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1277 121),(R Z2271 u100 100),(R Z3182 u61 61)⟩,⟨⟨Z602,Z4123,Z602,Z602⟩,Z1520,Z2430,Z3510⟩,⟨Z799,(R u36 Z1726 36),(R u36 Z2659 36),Z3775⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3961,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z1097,Z2147,(R Z2906 u128 128)⟩,⟨⟨Z469,Z4054,Z469,Z469⟩,(R Z1339 u122 122),Z2329,(R Z3236 u59 59)⟩,⟨⟨Z653,Z4139,Z653,Z653⟩,Z1542,(R Z2482 u128 128),Z3575⟩,⟨Z864,(R u36 Z1830 36),Z2753,Z3831⟩⟩,⟨⟨⟨Z290,Z3999,Z290,Z290⟩,(R u71 Z1161 71),(R (R Z2194 u41 41) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z492,(R Z4071 u32 32),Z492,Z492⟩,(R u92 Z1427 92),Z2365,Z3328⟩,⟨⟨(R u7 Z714 7),(R Z4155 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1577 u32 32),Z2573,Z3651⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),Z2790,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z977 20),(R u101 (R u71 Z1999 71) 101),Z2817⟩,⟨⟨(R u71 Z370 71),Z4021,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1217,Z2236,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z548,(R Z4097 u60 60),Z548,Z548⟩,Z1498,Z2394,Z3436⟩,⟨Z769,(R u92 Z1643 92),Z2641,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,(R Z2060 u100 100),Z2863⟩,⟨⟨Z443,Z4040,Z443,Z443⟩,Z1288,Z2276,Z3204⟩,⟨⟨Z628,(R Z4127 u60 60),Z628,Z628⟩,Z1530,Z2444,Z3524⟩,⟨Z805,Z1755,Z2674,Z3787⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z3965 u32 32),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z1113,Z2154,(R Z2910 u128 128)⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2340,(R Z3260 u128 128)⟩,⟨⟨Z675,Z4143,Z675,Z675⟩,Z1546,(R Z2486 u128 128),Z3589⟩,⟨Z871,(R u36 Z1843 36),Z2766,Z3868⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4003,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2205,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z499,(R Z4075 u32 32),Z499,Z499⟩,(R u92 Z1436 92),Z2369,Z3335⟩,⟨⟨(R u7 Z723 7),(R Z4159 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1582,Z2586,Z3656⟩,⟨(R Z912 u84 84),(R u101 Z1932 101),Z2794,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3932,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u20 Z994 20) u28 28),Z2025,Z2834⟩,⟨⟨(R u65 Z415 65),Z4026,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1228,Z2252,(R u121 Z3138 121)⟩,⟨⟨(R Z570 u28 28),Z4114,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1506,Z2411,Z3446⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2645,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),(R u121 Z2102 121),Z2882⟩,⟨⟨Z452,Z4044,Z452,Z452⟩,(R u92 Z1317 92),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨⟨Z637,Z4131,Z637,Z637⟩,Z1534,Z2460,Z3534⟩,⟨(R u65 Z840 65),(R Z1760 u100 100),(R (R Z2696 u84 84) u100 100),Z3820⟩⟩,⟨⟨⟨Z259,Z3972,Z259,Z259⟩,Z1123,(R Z2164 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z482,(R Z4062 u60 60),Z482,Z482⟩,(R u92 Z1369 92),Z2344,Z3266⟩,⟨⟨Z690,Z4147,Z690,Z690⟩,Z1553,(R u121 Z2523 121),Z3596⟩,⟨(R u20 Z878 20),(R u101 Z1890 101),Z2772,Z3878⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),Z2218,(R u121 Z3027 121)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1461,Z2373,Z3384⟩,⟨⟨(R u71 Z736 71),Z4163,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1589,(R Z2592 u122 122),Z3665⟩,⟨Z917,(R u101 Z1936 101),Z2798,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3938,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1025,(R u36 Z2030 36),Z2843⟩,⟨⟨(R u65 Z424 65),Z4030,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),Z2261,(R u121 Z3149 121)⟩,⟨⟨(R u92 Z584 92),Z4118,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1510,Z2418,Z3463⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R u20 Z2651 20),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1077,Z2135,Z2888⟩,⟨⟨Z456,Z4048,Z456,Z456⟩,(R u92 Z1325 92),(R u101 Z2317 101),Z3231⟩,⟨⟨(R Z646 u69 69),Z4135,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1538,Z2465,Z3569⟩,⟨(R u65 Z849 65),Z1791,(R u101 Z2734 101),Z3827⟩⟩,⟨⟨⟨Z266,Z3976,Z266,Z266⟩,Z1128,(R Z2169 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z486,(R Z4066 u32 32),Z486,Z486⟩,Z1393,Z2358,Z3319⟩,⟨⟨Z702,Z4151,Z702,Z702⟩,Z1568,Z2541,Z3620⟩,⟨Z895,(R u101 Z1896 101),Z2783,Z3882⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4013,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1186,Z2222,(R u121 Z3037 121)⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,(R (R Z1473 u25 25) u61 61),Z2377,Z3390⟩,⟨⟨(R u71 Z745 71),Z4167,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,(R (R Z2616 u49 49) u59 59),Z3707⟩,⟨(R u20 Z926 20),(R u101 Z1940 101),Z2803,(R Z3910 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z967 u84 84),(R u37 (R u7 Z1974 7) 37),Z2811⟩,⟨⟨(R u71 Z366 71),Z4018,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u20 Z1201 20),Z2230,(R u92 Z3087 92)⟩,⟨⟨Z545,Z4094,Z545,Z545⟩,Z1495,Z2385,Z3432⟩,⟨Z758,Z1634,Z2627,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,Z2057,Z2857⟩,⟨⟨Z436,(R Z4035 u32 32),Z436,Z436⟩,(R u121 Z1279 121),(R Z2273 u100 100),Z3192⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,Z1527,Z2432,Z3512⟩,⟨Z800,(R u36 Z1727 36),(R u20 Z2660 20),Z3776⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3962,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1098,Z2148,(R Z2907 u128 128)⟩,⟨⟨Z470,Z4055,Z470,Z470⟩,Z1341,Z2330,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z656,Z4140,Z656,Z656⟩,Z1543,Z2483,Z3577⟩,⟨(R u20 Z865 20),(R u36 Z1839 36),Z2757,Z3832⟩⟩,⟨⟨⟨Z293,Z4000,Z293,Z293⟩,(R u71 Z1163 71),(R Z2195 u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z493,(R Z4072 u32 32),Z493,Z493⟩,(R u92 Z1430 92),Z2366,Z3330⟩,⟨⟨(R u7 Z716 7),Z4156,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1578 u32 32),Z2579,Z3652⟩,⟨Z909,Z1905,Z2791,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z980 20),(R u101 (R u71 Z2000 71) 101),Z2824⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,Z1222,(R u36 Z2238 36),(R u121 Z3132 121)⟩,⟨⟨Z551,(R Z4098 u60 60),Z551,Z551⟩,Z1499,Z2401,Z3437⟩,⟨Z771,(R u92 Z1644 92),Z2642,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1064,(R u121 Z2093 121),Z2868⟩,⟨⟨Z444,Z4041,Z444,Z444⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2299 u41 41) u61 61),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,Z1531,Z2456,Z3527⟩,⟨Z809,Z1756,Z2675,Z3789⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3967,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1114,Z2156,(R Z2911 u128 128)⟩,⟨⟨Z479,Z4059,Z479,Z479⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2341,(R Z3261 u128 128)⟩,⟨⟨Z678,(R Z4144 u60 60),Z678,Z678⟩,Z1547,(R Z2487 u128 128),Z3591⟩,⟨(R u20 Z875 20),(R u36 Z1844 36),Z2767,Z3873⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2207,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z500,(R (R Z4076 u32 32) u60 60),Z500,Z500⟩,(R u92 Z1439 92),Z2370,Z3338⟩,⟨⟨(R u7 Z725 7),Z4160,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1583,(R Z2588 u122 122),Z3658⟩,⟨(R Z913 u84 84),(R u101 Z1933 101),Z2795,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3933 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u20 Z995 20) u28 28),Z2026,Z2837⟩,⟨⟨(R u65 Z418 65),Z4027,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1231 u84 84),Z2253,(R u121 Z3142 121)⟩,⟨⟨(R Z571 u28 28),Z4115,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1507,Z2412,Z3449⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2646,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1073 u69 69),(R u121 Z2106 121),Z2884⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,Z1319,(R u101 Z2311 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z638,Z4132,Z638,Z638⟩,Z1535,Z2461,Z3563⟩,⟨(R u65 Z843 65),(R Z1761 u100 100),(R (R Z2698 u84 84) u100 100),Z3823⟩⟩,⟨⟨⟨Z261,Z3973,Z261,Z261⟩,Z1124,(R Z2166 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z483,Z4063,Z483,Z483⟩,(R u92 Z1372 92),Z2345,Z3267⟩,⟨⟨Z696,Z4148,Z696,Z696⟩,Z1564,(R u121 Z2525 121),Z3610⟩,⟨(R u20 Z879 20),(R u101 Z1891 101),Z2773,Z3879⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1177,Z2219,(R u121 Z3028 121)⟩,⟨⟨Z523,Z4085,Z523,Z523⟩,(R (R Z1469 u25 25) u61 61),Z2374,Z3385⟩,⟨⟨(R u71 Z739 71),Z4164,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,(R Z2593 u122 122),Z3668⟩,⟨(R u20 Z919 20),(R u101 Z1937 101),Z2799,Z3907⟩⟩⟩,⟨⟨⟨⟨Z61,Z3939,Z61,Z61⟩,Z1028,Z2031,Z2847⟩,⟨⟨(R u65 Z427 65),(R Z4031 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1271 121),Z2262,(R u121 Z3150 121)⟩,⟨⟨(R u92 Z588 92),Z4119,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1517,Z2420,Z3477⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),(R u36 Z2653 36),Z3762⟩⟩,⟨⟨⟨Z141,(R Z3957 u60 60),Z141,Z141⟩,Z1087,(R Z2139 u41 41),Z2889⟩,⟨⟨Z457,Z4049,Z457,Z457⟩,(R u92 Z1326 92),(R u101 Z2320 101),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R Z647 u69 69),Z4136,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1539,Z2466,Z3570⟩,⟨(R u65 Z851 65),(R Z1813 u100 100),(R u101 Z2740 101),Z3828⟩⟩,⟨⟨⟨Z267,(R Z3977 u60 60),Z267,Z267⟩,(R u7 Z1135 7),Z2170,(R u121 Z2942 121)⟩,⟨⟨Z487,(R Z4068 u32 32),Z487,Z487⟩,(R u92 Z1421 92),Z2359,Z3321⟩,⟨⟨Z703,Z4152,Z703,Z703⟩,Z1569,(R Z2564 u49 49),Z3635⟩,⟨Z897,(R u101 Z1898 101),Z2784,Z3883⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4014 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u20 Z1189 20),Z2223,(R u121 Z3038 121)⟩,⟨⟨Z535,Z4089,Z535,Z535⟩,Z1475,Z2378,Z3392⟩,⟨(R u71 Z746 71),Z1595,(R (R Z2618 u49 49) u59 59),Z3708⟩,⟨Z935,(R u101 Z1941 101),Z2804,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z968 u84 84),(R u101 (R u71 Z1988 71) 101),Z2813⟩,⟨⟨(R u71 Z368 71),(R Z4019 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u36 Z2232 36),(R u92 Z3088 92)⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,Z1496,Z2388,Z3433⟩,⟨Z759,(R u92 Z1637 92),Z2629,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3945 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1056,(R Z2058 u100 100),Z2858⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,(R u121 Z1280 121),(R Z2274 u100 100),Z3193⟩,⟨⟨Z609,Z4125,Z609,Z609⟩,Z1528,Z2434,Z3514⟩,⟨Z803,Z1730,(R u36 (R u20 Z2663 20) 36),Z3784⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3963,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1102,Z2150,Z2908⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,Z1358,Z2332,(R Z3258 u128 128)⟩,⟨⟨Z657,Z4141,Z657,Z657⟩,Z1544,(R Z2484 u128 128),Z3578⟩,⟨(R u20 Z866 20),(R u36 Z1840 36),Z2762,Z3854⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2198,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z496,(R Z4073 u32 32),Z496,Z496⟩,(R u92 Z1432 92),Z2367,Z3332⟩,⟨⟨(R u7 Z720 7),Z4157,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1580,Z2580,Z3653⟩,⟨Z910,(R u37 Z1912 37),Z2792,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z986 20),Z2011,Z2829⟩,⟨⟨Z387,Z4024,Z387,Z387⟩,Z1223,(R u36 Z2241 36),(R u121 Z3136 121)⟩,⟨⟨Z568,Z4100,Z568,Z568⟩,Z1500,Z2408,Z3439⟩,⟨Z773,(R u92 Z1649 92),Z2643,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u121 Z2096 121),Z2880⟩,⟨⟨Z446,Z4042,Z446,Z446⟩,(R u92 Z1315 92),(R u101 Z2304 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z632,Z4129,Z632,Z632⟩,Z1532,Z2457,Z3528⟩,⟨Z811,Z1757,Z2678,Z3791⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3970,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1120,Z2158,(R u121 Z2935 121)⟩,⟨⟨Z480,Z4060,Z480,Z480⟩,(R (R Z1366 u28 28) u59 59),Z2342,(R Z3262 u128 128)⟩,⟨⟨Z679,Z4145,Z679,Z679⟩,Z1549,(R u121 Z2516 121),Z3593⟩,⟨(R u20 Z876 20),(R u37 Z1873 37),Z2768,Z3874⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2209,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z503,(R Z4077 u32 32),Z503,Z503⟩,(R u92 (R Z1441 u84 84) 92),Z2371,Z3339⟩,⟨⟨Z728,Z4161,Z728,Z728⟩,Z1586,(R Z2589 u122 122),Z3660⟩,⟨(R Z914 u84 84),(R u101 Z1934 101),Z2796,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3934 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u20 Z996 20) u28 28),(R u36 Z2028 36),Z2839⟩,⟨⟨(R u65 Z421 65),Z4028,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1265 121),Z2255,(R u121 Z3143 121)⟩,⟨⟨(R Z572 u28 28),Z4116,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1508,Z2414,Z3451⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2647,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3954,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R u121 Z2109 121),Z2885⟩,⟨⟨Z454,Z4046,Z454,Z454⟩,Z1320,(R u101 Z2313 101),Z3211⟩,⟨⟨Z641,Z4133,Z641,Z641⟩,Z1536,Z2462,Z3564⟩,⟨(R u65 Z845 65),Z1765,(R (R Z2699 u84 84) u100 100),Z3825⟩⟩,⟨⟨⟨Z263,Z3974,Z263,Z263⟩,Z1126,(R Z2167 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,(R u92 Z1373 92),Z2349,Z3272⟩,⟨⟨Z699,Z4149,Z699,Z699⟩,Z1565,(R u121 Z2529 121),Z3612⟩,⟨(R u20 Z880 20),(R u101 Z1892 101),Z2780,Z3880⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2220,(R u121 Z3029 121)⟩,⟨⟨Z526,Z4086,Z526,Z526⟩,(R (R Z1470 u25 25) u61 61),Z2375,Z3386⟩,⟨⟨(R u71 Z740 71),(R Z4165 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1591,Z2594,Z3670⟩,⟨(R u20 Z921 20),(R u101 Z1938 101),Z2800,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,Z2051,Z2850⟩,⟨⟨(R u65 Z428 65),Z4032,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1274 121),Z2265,Z3155⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,Z1518,Z2424,Z3508⟩,⟨Z797,Z1712,(R u20 Z2654 20),Z3763⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3958,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1089,Z2144,Z2897⟩,⟨⟨Z458,(R Z4050 u32 32),Z458,Z458⟩,(R u92 Z1328 92),(R u101 Z2322 101),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z651 u69 69),(R Z4137 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1540,Z2472,Z3572⟩,⟨(R u65 Z854 65),(R Z1814 u100 100),(R u101 Z2742 101),Z3829⟩⟩,⟨⟨⟨Z284,Z3978,Z284,Z284⟩,(R u7 Z1137 7),(R (R Z2191 u41 41) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z489,(R Z4069 u32 32),Z489,Z489⟩,(R u92 Z1424 92),Z2361,Z3322⟩,⟨⟨Z704,Z4153,Z704,Z704⟩,Z1571,Z2568,Z3641⟩,⟨Z899,(R u101 Z1899 101),Z2786,Z3884⟩⟩,⟨⟨⟨Z360,Z4015,Z360,Z360⟩,(R u20 Z1194 20),(R u36 Z2225 36),(R u121 Z3039 121)⟩,⟨⟨Z538,Z4090,Z538,Z538⟩,Z1489,Z2381,Z3395⟩,⟨(R u71 Z748 71),Z1603,(R Z2619 u59 59),Z3712⟩,⟨Z956,(R u37 (R u7 Z1962 7) 37),Z2806,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z974 20),(R u101 (R u71 Z1997 71) 101),Z2815⟩,⟨⟨(R u71 Z369 71),Z4020,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R u36 Z2234 36),(R u92 Z3098 92)⟩,⟨⟨Z547,Z4096,Z547,Z547⟩,Z1497,Z2392,Z3434⟩,⟨Z765,(R u92 Z1638 92),Z2630,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R Z2059 u100 100),Z2859⟩,⟨⟨Z441,Z4039,Z441,Z441⟩,Z1282,(R Z2275 u100 100),Z3194⟩,⟨⟨(R Z621 u5 5),(R Z4126 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1529,Z2435,Z3515⟩,⟨Z804,Z1737,(R u36 (R u20 Z2666 20) 36),Z3786⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3964,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z1107,Z2152,(R Z2909 u128 128)⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2333,(R Z3259 u128 128)⟩,⟨⟨Z665,Z4142,Z665,Z665⟩,Z1545,(R Z2485 u128 128),Z3579⟩,⟨(R u20 Z868 20),(R u36 Z1842 36),Z2764,Z3861⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4002 u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2201,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z497,(R Z4074 u32 32),Z497,Z497⟩,(R u92 Z1433 92),Z2368,Z3333⟩,⟨⟨(R u7 Z722 7),Z4158,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1581,Z2583,Z3654⟩,⟨(R Z911 u84 84),Z1931,Z2793,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u20 Z992 20) u28 28),(R u36 Z2022 36),Z2833⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4025,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1224,Z2250,(R u121 Z3137 121)⟩,⟨⟨(R Z569 u28 28),Z4102,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1505,Z2409,Z3445⟩,⟨Z776,(R Z1656 u128 128),Z2644,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1070 u69 69),(R u121 Z2100 121),Z2881⟩,⟨⟨Z451,Z4043,Z451,Z451⟩,(R u92 Z1316 92),(R u101 Z2307 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z635,Z4130,Z635,Z635⟩,Z1533,Z2458,Z3531⟩,⟨(R (R Z833 u25 25) u49 49),Z1758,Z2684,Z3792⟩⟩,⟨⟨⟨Z247,Z3971,Z247,Z247⟩,Z1121,Z2161,(R u121 Z2936 121)⟩,⟨⟨Z481,Z4061,Z481,Z481⟩,(R (R Z1367 u25 25) u59 59),Z2343,Z3263⟩,⟨⟨Z685,Z4146,Z685,Z685⟩,Z1552,(R u121 Z2519 121),Z3595⟩,⟨(R u20 Z877 20),(R u37 (R Z1888 u5 5) 37),Z2769,Z3875⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),Z2217,(R u121 Z3026 121)⟩,⟨⟨Z509,(R Z4078 u32 32),Z509,Z509⟩,(R u92 (R Z1444 u84 84) 92),Z2372,Z3341⟩,⟨⟨(R u71 Z733 71),(R Z4162 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1588,(R Z2591 u122 122),Z3663⟩,⟨(R Z916 u84 84),(R u101 Z1935 101),Z2797,Z3904⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,Z1023,(R u36 Z2029 36),Z2841⟩,⟨⟨(R u65 Z422 65),Z4029,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1268 121),Z2259,(R u121 Z3144 121)⟩,⟨⟨Z573,Z4117,Z573,Z573⟩,Z1509,Z2415,Z3452⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u36 Z2650 36),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z2117,Z2886⟩,⟨⟨Z455,(R Z4047 u60 60),Z455,Z455⟩,Z1322,(R u101 Z2316 101),Z3220⟩,⟨⟨Z644,Z4134,Z644,Z644⟩,Z1537,Z2463,Z3568⟩,⟨(R u65 Z847 65),(R u36 Z1773 36),(R u101 Z2729 101),Z3826⟩⟩,⟨⟨⟨Z264,Z3975,Z264,Z264⟩,Z1127,(R Z2168 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z485,(R Z4065 u32 32),Z485,Z485⟩,Z1378,Z2356,Z3278⟩,⟨⟨Z701,(R Z4150 u60 60),Z701,Z701⟩,Z1566,(R u121 Z2532 121),Z3613⟩,⟨Z882,(R u101 Z1895 101),Z2781,Z3881⟩⟩,⟨⟨⟨Z334,Z4012,Z334,Z334⟩,(R u20 Z1183 20),Z2221,(R u121 Z3036 121)⟩,⟨⟨Z529,Z4087,Z529,Z529⟩,(R (R Z1472 u25 25) u61 61),Z2376,Z3388⟩,⟨⟨(R u71 Z742 71),(R Z4166 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,(R (R Z2615 u49 49) u59 59),Z3674⟩,⟨(R u20 Z922 20),(R u101 Z1939 101),Z2802,(R Z3909 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3942,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1046 u5 5),Z2052,Z2855⟩,⟨⟨(R u65 Z430 65),Z4033,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1276 121),Z2268,Z3158⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,Z1519,Z2427,Z3509⟩,⟨Z798,(R u36 Z1723 36),(R u36 (R u20 Z2657 20) 36),Z3764⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3959,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1095,Z2145,Z2901⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,Z1331,Z2325,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z652,Z4138,Z652,Z652⟩,Z1541,Z2479,Z3574⟩,⟨Z859,Z1817,Z2748,Z3830⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,(R u7 Z1139 7),(R (R Z2193 u41 41) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z490,(R Z4070 u32 32),Z490,Z490⟩,(R u92 Z1426 92),Z2362,Z3327⟩,⟨⟨(R u7 Z713 7),Z4154,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1572,Z2570,Z3644⟩,⟨Z907,(R u101 Z1901 101),Z2788,Z3885⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4016,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u20 Z1195 20),Z2227,(R u121 Z3040 121)⟩,⟨⟨Z540,Z4091,Z540,Z540⟩,Z1493,Z2382,Z3397⟩,⟨(R u71 Z749 71),Z1604,Z2623,Z3716⟩,⟨Z958,(R u37 (R u7 Z1971 7) 37),Z2807,Z3920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
