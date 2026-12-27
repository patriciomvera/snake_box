import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2425680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 57727112241189) (lf 122610110881991) (lf 8389615707)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 12416639129) (lf 139103053717661) (lf 3547567)) (node (node (lf 118209782210711) (lf 139653010145376) (lf 118209782210711) (lf 118209782210711)) (lf 55530505183301) (lf 1892455) (lf 3178821)) (node (lf 14966579351) (lf 14832771277) (lf 17114718439) (lf 3359103))) (node (node (node (lf 1089541) (lf 14362001448) (lf 1089541) (lf 1089541)) (lf 15704875170) (lf 119311441666201) (lf 2072701)) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (lf 33539064504349) (lf 123710025162911) (lf 3375385)) (node (lf 1269787) (lf 125908377182341) (lf 57731273498697) (lf 3178833)) (node (lf 15100813465) (lf 1827023) (lf 974899) (lf 1597575))) (node (node (node (lf 13221666949) (lf 15033172012) (lf 13221666949) (lf 13221666949)) (lf 3691405347) (lf 14832853203) (lf 8523735103)) (node (node (lf 46732801155093) (lf 125357748158536) (lf 46732801155093) (lf 46732801155093)) (lf 34638576148511) (lf 8302034753247350751392) (lf 3260711)) (node (lf 981886983952621714) (lf 12101532530700077023240) (lf 7315742819) (lf 3375461)) (node (lf 55528088969251) (lf 5839151123) (lf 2023603) (lf 16912539772))) (node (node (node (lf 40133852209157) (lf 15435874356) (lf 40133852209157) (lf 40133852209157)) (lf 1499191) (lf 68725718556701) (lf 3162371)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 12819341473) (lf 15772442787) (lf 3473717)) (node (lf 1302559) (lf 1695949) (lf 13429788191944845590604) (lf 3359091)) (node (lf 15302172834) (lf 1531274456545656852) (lf 974903) (lf 123155503644696)))) (node (node (node (node (lf 286739) (lf 138548935098396) (lf 286739) (lf 286739)) (lf 1333122667058085924) (lf 122609976533143) (lf 8523833403)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 94905178124558541550665770) (lf 9298167940976811344028) (lf 3162383)) (node (node (lf 1261025489527685140) (lf 138553901154406) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 18144022470681) (lf 15906480325) (lf 16040960209) (lf 10201653272))) (node (node (node (lf 4630585349) (lf 16912449576) (lf 4630585349) (lf 4630585349)) (lf 11068532857727317475340) (lf 123709622395033) (lf 139105067180221)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 33538661785629) (lf 140202699579551) (lf 3522841)) (node (lf 10404224882845128286226) (lf 1630279) (lf 57731273269289) (lf 3473749)) (node (lf 6644080675) (lf 53331750363153) (lf 811091) (lf 1695751))) (node (node (node (lf 188423) (lf 17046683692) (lf 188423) (lf 188423)) (lf 12550856883) (lf 16846151899) (lf 115457101795695841518534718)) (node (node (lf 46732801122309) (lf 14227767375) (lf 46732801122309) (lf 46732801122309)) (lf 11732696719070832476190) (lf 1013430876934635680) (lf 3457321)) (node (lf 85835946946058649289785356) (lf 114912455598217) (lf 7449960491) (lf 3539301)) (node (lf 29140078370853) (lf 14698602707) (lf 1859795) (lf 10200875032))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 11437512784544503578662) (lf 123709890977949) (lf 3227907)) (node (node (lf 30238650343447) (lf 125358553464916) (lf 30238650343447) (lf 30238650343447)) (lf 1548449) (lf 59930162274341) (lf 3408183)) (node (lf 4228112411) (lf 1794255) (lf 16980484331) (lf 3408249)) (node (lf 30239321546787) (lf 8117540287063797563540) (lf 7986798647) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 12214255656) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 9076770979996205891734) (lf 16980599019)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 7010609527555859234970) (lf 1826911) (lf 3293455)) (node (lf 119307280507029) (lf 97926681115943859833552900) (lf 9076870068535266394310) (lf 3490121)) (node (lf 10625756950164884652048) (lf 8707854109071898083468) (lf 15906709713) (lf 1105960))) (node (node (node (lf 78582687194285503361908741) (lf 12482723884) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468967) (lf 1008925627905540248) (lf 1139548161054703836)) (node (node (lf 29139004465171) (lf 16913031292) (lf 29139004465171) (lf 29139004465171)) (lf 11658900734477227884572) (lf 1843297) (lf 3440925)) (node (lf 120407194837147) (lf 127008023060679) (lf 7047028777) (lf 3408215)) (node (lf 12013838499) (lf 15101206733) (lf 2023669) (lf 14362001415))) (node (node (node (lf 1237127) (lf 1597492) (lf 1237127) (lf 1237127)) (lf 12550824083) (lf 53332555817045) (lf 1148555360443678910)) (node (node (lf 117108525670547) (lf 15033172047) (lf 117108525670547) (lf 117108525670547)) (lf 12819292319) (lf 6778806307) (lf 3260715)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 9224444023324234498218) (lf 3178861)) (node (lf 55528894308389) (lf 1744981) (lf 16980549861) (lf 102264782405656))) (node (node (node (lf 83572078723204) (lf 13893025846) (lf 83572078723204) (lf 83572078723204)) (lf 105015777091751) (lf 123709890928845) (lf 3293443)) (node (node (lf 84022336846697872777953286) (lf 123159664394326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 581699) (lf 13134568226422339960868) (lf 3522871)) (node (lf 10805829787) (lf 1053962173398220994) (lf 16980484301) (lf 3506553)) (node (lf 56628540137507) (lf 9003002018649834291348) (lf 17114783927) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 13422362664) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 119311441764553) (lf 17114816731)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 9224218816401005428890) (lf 123710025195735) (lf 3178773)) (node (lf 7969822190145161576596) (lf 117111478853765) (lf 9076870068535266164902) (lf 3244363)) (node (lf 15100813471) (lf 778319) (lf 130857723298000) (lf 1105972))) (node (node (node (lf 10000375941) (lf 647212) (lf 10000375941) (lf 10000375941)) (lf 3959857203) (lf 6376087579) (lf 9335178535360133824700)) (node (node (lf 29139004497941) (lf 13893173320) (lf 29139004497941) (lf 29139004497941)) (lf 16980091037) (lf 123710025212113) (lf 3457315)) (node (lf 120409073901723) (lf 1646665) (lf 15638241481) (lf 3359067)) (node (lf 8338730055520019054755) (lf 5839167571) (lf 2007219) (lf 15301927012))) (node (node (node (lf 13745036271621) (lf 14227767348) (lf 13745036271621) (lf 13745036271621)) (lf 1387141674136125460) (lf 68725987057749) (lf 1040509)) (node (node (lf 117108525670533) (lf 15435874383) (lf 117108525670533) (lf 117108525670533)) (lf 140200551866527) (lf 15772459235) (lf 3522861)) (node (lf 8117288054694580748428) (lf 876621) (lf 68726792429645) (lf 3285391)) (node (lf 55528357404677) (lf 1531274456545771588) (lf 2023543) (lf 10201194520))) (node (node (node (lf 42334217805837) (lf 125356540198966) (lf 42334217805837) (lf 42334217805837)) (lf 9076653869361651925142) (lf 123709890863261) (lf 3416479)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 1630403) (lf 8707908163813707907236) (lf 3244349)) (node (lf 10671579287) (lf 6241755205) (lf 13503516619794991923246) (lf 3391869)) (node (lf 127005875298467) (lf 12618104419007622332438) (lf 974953) (lf 109961632350236))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 57727112241161) (lf 135804653084887) (lf 8389615675)) (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 12416630936) (lf 139103053652125) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 126459138850916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 55531042054213) (lf 108203214782563847118798918) (lf 3342661)) (node (lf 14966841503) (lf 15906513101) (lf 140203773485287) (lf 3383707))) (node (node (node (lf 872488965) (lf 15033172008) (lf 872488965) (lf 872488965)) (lf 59926403964965) (lf 123709622493385) (lf 8389501021)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 140202833862815) (lf 3408153)) (node (lf 32437673631771) (lf 7822338331541218279556) (lf 57731273498665) (lf 3375445)) (node (lf 1008894837821505688) (lf 1958095) (lf 1007715) (lf 13422362631))) (node (node (node (lf 13221798021) (lf 15301640236) (lf 13221798021) (lf 13221798021)) (lf 3691405331) (lf 16846135515) (lf 8523604031)) (node (node (lf 29139004465157) (lf 126457259802696) (lf 29139004465157) (lf 29139004465157)) (lf 69823216705591) (lf 1013431976714764448) (lf 3309863)) (node (lf 1286173) (lf 12101532530700077006856) (lf 8255283307) (lf 3391845)) (node (lf 29140078338083) (lf 14430150867) (lf 2056419) (lf 17046683655))) (node (node (node (lf 40134925950981) (lf 16912449588) (lf 40134925950981) (lf 40134925950981)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3187075)) (node (node (lf 17044108140563) (lf 17047347326) (lf 17044108140563) (lf 17044108140563)) (lf 1564857) (lf 1876069) (lf 3506485)) (node (lf 4228128799) (lf 1679555) (lf 13429720636300764741676) (lf 3391859)) (node (lf 15302172804) (lf 119311307415701) (lf 8523800663) (lf 125354526933016)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 9076798002144061571270) (lf 8255266875)) (node (node (lf 13825720454) (lf 117660227125306) (lf 13825720454) (lf 13825720454)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3211535)) (node (node (lf 1261021641035644936) (lf 139653412798566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 55531042021381) (lf 131407277777063) (lf 3408201)) (node (lf 18143888220177) (lf 13758931085) (lf 1958125) (lf 10469212167))) (node (node (node (lf 2483200005) (lf 17046683688) (lf 2483200005) (lf 2483200005)) (lf 11068532865973856010252) (lf 1008925627905638600) (lf 139105067049149)) (node (node (lf 15944596496403) (lf 15435874371) (lf 15944596496403) (lf 15944596496403)) (lf 68723570810925) (lf 8265145767599913156766) (lf 3195163)) (node (lf 10404368998033204142098) (lf 56630687899719) (lf 7047258185) (lf 3490133)) (node (lf 87650737709102135901454371) (lf 12396644407632502292496) (lf 811059) (lf 1105999))) (node (node (node (lf 319495) (lf 12214255668) (lf 319495) (lf 319495)) (lf 12282388643) (lf 14967070875) (lf 140204578693311)) (node (node (lf 83418980732527781374738436) (lf 14228774996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819325111) (lf 1859683) (lf 3522857)) (node (lf 85837127537679366701088780) (lf 8560262142083443769540) (lf 16040960235) (lf 3359079)) (node (lf 24741763391493) (lf 14430134419) (lf 1859763) (lf 10200907800))) (node (node (node (lf 79790579942186610048679940) (lf 13087719478) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11437512784544503578646) (lf 139103053766869) (lf 3252619)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 1515681) (lf 13134568226422340206660) (lf 3424567)) (node (lf 4228112407) (lf 1925327) (lf 139104127639781) (lf 3424633)) (node (lf 56627600613411) (lf 9003002018649834406036) (lf 7986667575) (lf 10469310492)))) (node (node (node (node (lf 1597573) (lf 12482723880) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 9076798002144061472918) (lf 16980599003)) (node (node (lf 10035389081661512712200) (lf 138550948364346) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 9224227824150620029098) (lf 53332690034775) (lf 3326223)) (node (lf 119309428007061) (lf 117111747322053) (lf 9076870068535266394278) (lf 3539273)) (node (lf 10805829789) (lf 1695823) (lf 1941737) (lf 360455))) (node (node (node (lf 10000343173) (lf 548908) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 1794139) (lf 1139548161054703804)) (node (node (lf 46731190509587) (lf 17046683715) (lf 46731190509587) (lf 46731190509587)) (lf 12685107357) (lf 6510338081) (lf 3490077)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 15638257893) (lf 3473751)) (node (lf 11476983971) (lf 15101206729) (lf 2056437) (lf 14362402902))) (node (node (node (lf 1368199) (lf 13422362676) (lf 1368199) (lf 1368199)) (lf 33538661720085) (lf 68725718605909) (lf 1148555360443547838)) (node (node (lf 86321931657349) (lf 15034081376) (lf 86321931657349) (lf 86321931657349)) (lf 17114325175) (lf 7181492323) (lf 3309867)) (node (lf 103914654638229) (lf 8560262142083443753096) (lf 1941613) (lf 3244397)) (node (lf 55528088969221) (lf 51132995624981) (lf 16980549845) (lf 10201096216))) (node (node (node (lf 109960357789828) (lf 116560447045686) (lf 109960357789828) (lf 109960357789828)) (lf 105015642742935) (lf 139103322218709) (lf 3326211)) (node (node (lf 84023517438318590189256710) (lf 125358687682646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 680003) (lf 130307766132901) (lf 3359035)) (node (lf 10805829783) (lf 1679437) (lf 139104127590605) (lf 3539321)) (node (lf 56628540203047) (lf 1761367) (lf 16577781975) (lf 102265050841116)))) (node (node (node (node (lf 1597587) (lf 647208) (lf 1597587) (lf 1597587)) (lf 10994736881380318601250) (lf 119311441764505) (lf 17114816699)) (node (node (lf 82814444134824463330082835) (lf 647235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9224227823600260169882) (lf 140202833862875) (lf 3211543)) (node (lf 7969822186296669536392) (lf 125907571875973) (lf 9076870067985174806694) (lf 3260747)) (node (lf 10805813401) (lf 909391) (lf 1007735) (lf 12214255623))) (node (node (node (lf 11074117765) (lf 1695788) (lf 11074117765) (lf 11074117765)) (lf 3557187619) (lf 6107586587) (lf 1139544861982818492)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 138551150198940) (lf 123710025179345) (lf 3522851)) (node (lf 120409073868947) (lf 40136939708425) (lf 128108541542600) (lf 3277149)) (node (lf 1351717) (lf 6107603027) (lf 2056439) (lf 15435874311))) (node (node (node (lf 22541129293829) (lf 14362001460) (lf 22541129293829) (lf 22541129293829)) (lf 1387137825643986964) (lf 53332555767837) (lf 8523849825)) (node (node (lf 702645114753925252) (lf 15436734566) (lf 702645114753925252) (lf 702645114753925252)) (lf 140200551833759) (lf 15369789603) (lf 3375413)) (node (lf 8117414157133615939732) (lf 876611) (lf 68726792429613) (lf 3309935)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 1040503) (lf 13892780056))) (node (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 9076626847213796245654) (lf 139103322218653) (lf 3449251)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 1728707) (lf 9003056068993060733092) (lf 3211583)) (node (lf 12819095707) (lf 7315497029) (lf 13503584176538449985582) (lf 3416479)) (node (lf 100066766635142) (lf 12618104422856248573974) (lf 25233899624) (lf 10469629980))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (lf 57727112224777) (lf 119311441649815) (lf 8523833451)) (node (node (lf 9961593105864873607174) (lf 12482895930) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 9298167940976811344076) (lf 3178761)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 8191210140627843104918) (lf 14027432077) (lf 1144045712696983758) (lf 3441023))) (node (node (node (lf 1409359877) (lf 15301640232) (lf 1409359877) (lf 1409359877)) (lf 11068316684945203691532) (lf 123709622493337) (lf 8389369917)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 33539064438813) (lf 140202699612375) (lf 3473689)) (node (lf 32437539397651) (lf 8412634141899923931268) (lf 7047274569) (lf 3391829)) (node (lf 1335331) (lf 1712209) (lf 1007699) (lf 13422878792))) (node (node (node (lf 1105927) (lf 15435874348) (lf 1105927) (lf 1105927)) (lf 3959840803) (lf 14832853147) (lf 69827243663423)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 69823216672815) (lf 1013431976714698912) (lf 3326247)) (node (lf 18143888236565) (lf 114912455614661) (lf 7315742763) (lf 3457381)) (node (lf 55528357404707) (lf 14698586323) (lf 2056403) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 17046683700) (lf 22541666230281) (lf 22541666230281)) (lf 34638307581975) (lf 123709890978005) (lf 3195139)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (lf 1548473) (lf 57731139264581) (lf 3522869)) (node (lf 6375612447) (lf 1794253) (lf 13429788191944845393964) (lf 3252619)) (node (lf 1368103) (lf 121510330671253) (lf 8523800631) (lf 126454038577176)))) (node (node (node (node (lf 1106053) (lf 360488) (lf 1106053) (lf 1106053)) (lf 1333122667058085896) (lf 8191327264458147414166) (lf 8255135803)) (node (node (lf 1140957193) (lf 123157785346106) (lf 1140957193) (lf 1140957193)) (lf 94905178115550791936065562) (lf 9298154428528259072156) (lf 3244303)) (node (node (lf 1261025489527685128) (lf 139654889193596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3424585)) (node (lf 53328528777241) (lf 15906611405) (lf 1958121) (lf 10470088732))) (node (node (node (lf 4630683653) (lf 426028) (lf 4630683653) (lf 4630683653)) (lf 3154468903) (lf 1008925627905638552) (lf 139104664527069)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 68723570810909) (lf 9371954918371161129118) (lf 3244315)) (node (lf 10404369013426501148690) (lf 98530627489893313900199942) (lf 7047258153) (lf 3539285)) (node (lf 11208532131) (lf 123709085556937) (lf 679987) (lf 1695879))) (node (node (node (lf 581639) (lf 12482723892) (lf 581639) (lf 581639)) (lf 12282388627) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 86321931657363) (lf 14362001487) (lf 86321931657363) (lf 86321931657363)) (lf 12819325087) (lf 6913040483) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 8560226109437932765320) (lf 15906726059) (lf 3457383)) (node (lf 55528357437477) (lf 14698569875) (lf 1728691) (lf 10200973336))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11437512780695877238806) (lf 121510733455517) (lf 3260675)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 104466222612640) (lf 13134568226422340206628) (lf 3473719)) (node (lf 6375596055) (lf 1794243) (lf 16980484325) (lf 3449251)) (node (lf 30239724216359) (lf 9002984002601856041108) (lf 17114783975) (lf 10469343260)))) (node (node (node (node (lf 1204359) (lf 548904) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 9224227824150620029082) (lf 53332690001951) (lf 3440913)) (node (lf 6789122479188201341064) (lf 125907840344261) (lf 8781695141208057757862) (lf 3162443)) (node (lf 10805829785) (lf 663631) (lf 1941713) (lf 1105964))) (node (node (node (lf 11074084997) (lf 1597484) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 6376104027) (lf 1139548161054572732)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (lf 16980091067) (lf 6510321745) (lf 3178785)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 128108608659657) (lf 3490135)) (node (lf 12013854883) (lf 1008921229322191048) (lf 2007267) (lf 15033171975))) (node (node (node (lf 1630343) (lf 647220) (lf 1630343) (lf 1630343)) (lf 11363464594523139899412) (lf 51133398294557) (lf 1148555359906676926)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 17114325151) (lf 6913024035) (lf 3440941)) (node (lf 121508719730837) (lf 647245) (lf 59930565189677) (lf 3309933)) (node (lf 29140078338053) (lf 46734814781461) (lf 16443547861) (lf 13087473688))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 7010591510958326464662) (lf 123709890928797) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 126458199326806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 811075) (lf 9003074085041039229124) (lf 3440955)) (node (lf 12819112095) (lf 5436448837) (lf 1135037413930598604) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 12618104422856248672326) (lf 16577781943) (lf 10469531676)))) (node (node (node (node (lf 1597603) (lf 1695784) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 123709622509769) (lf 16846250171)) (node (node (lf 10134659219) (lf 1695811) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 123710025195679) (lf 3227927)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 1908841) (lf 3293515)) (node (lf 123705863938201) (lf 1712335) (lf 974947) (lf 12214919222))) (node (node (node (lf 13221601413) (lf 14227767340) (lf 13221601413) (lf 13221601413)) (lf 3557187603) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 29138736029701) (lf 117661166649416) (lf 29138736029701) (lf 29138736029701)) (lf 1564735) (lf 123709890961617) (lf 3178789)) (node (lf 837756402579759250) (lf 12101532530700077023300) (lf 1925227) (lf 3318163)) (node (lf 24741763391523) (lf 5704933395) (lf 2023651) (lf 15436144742))) (node (node (node (lf 40133315338245) (lf 15033172020) (lf 40133315338245) (lf 40133315338245)) (lf 11363464594523139899412) (lf 68725718556749) (lf 1040481)) (node (node (lf 954846693886673028) (lf 16912449615) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819341497) (lf 15772475619) (lf 3391797)) (node (lf 8117414157133615939724) (lf 876635) (lf 59930162339885) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 1531270608053633044) (lf 974951) (lf 116558433779736))) (node (node (node (lf 13691363460) (lf 138550679928886) (lf 13691363460) (lf 13691363460)) (lf 9076653869361651826838) (lf 139103053717709) (lf 3482023)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 1859779) (lf 9003074083391570215076) (lf 3244351)) (node (lf 14966579355) (lf 7315628109) (lf 16040943847) (lf 3441021)) (node (lf 126455045701766) (lf 119311441748167) (lf 2056315) (lf 13892812828))))) (node (node (node (node (node (lf 548869) (lf 126454307012636) (lf 548869) (lf 548869)) (lf 1333088032240467976) (lf 122609976631495) (lf 8523833435)) (node (node (lf 1302663) (lf 13893058618) (lf 1302663) (lf 1302663)) (lf 34638576050203) (lf 8265136760400524181660) (lf 3211529)) (node (node (lf 1253401) (lf 139653278580836) (lf 1253401) (lf 1253401)) (lf 55530236715013) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 1318945) (lf 14832738501) (lf 16040960233) (lf 10200743943))) (node (node (node (lf 2483101701) (lf 15435874344) (lf 2483101701) (lf 2483101701)) (lf 11068532865973856059428) (lf 119311307448473) (lf 14020088513050138345532)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860077) (lf 140202699612319) (lf 3490073)) (node (lf 50031738724379) (lf 8412670172895966150788) (lf 7047274537) (lf 3424597)) (node (lf 2617548835) (lf 53331750395977) (lf 1007667) (lf 647175))) (node (node (node (lf 73735) (lf 16912449580) (lf 73735) (lf 73735)) (lf 3959840787) (lf 14967070931) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 69823216672799) (lf 1013431976446263456) (lf 3408169)) (node (lf 51129505521691) (lf 119311039013063) (lf 7449960547) (lf 3506533)) (node (lf 55528894275619) (lf 14295916691) (lf 2056371) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 102266795671606) (lf 40134926016521) (lf 40134926016521)) (lf 11437260579116744491030) (lf 139103322218715) (lf 3219847)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 12685090977) (lf 59930430971973) (lf 3359031)) (node (lf 2080595991) (lf 1925325) (lf 15906726117) (lf 3375481)) (node (lf 25841275035683) (lf 9003002018649834406084) (lf 7986798679) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 426024) (lf 1204357) (lf 1204357)) (lf 1333122667058069512) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 2214731785) (lf 125356808634426) (lf 2214731785) (lf 2214731785)) (lf 105016045559979) (lf 9298167940976408625308) (lf 3260687)) (node (lf 1261025489527668744) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3457353)) (node (lf 53328528777233) (lf 15906480269) (lf 1958097) (lf 327687))) (node (node (node (lf 4630814725) (lf 12214255660) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 977398781112287384) (lf 139104127525053)) (node (node (lf 46730922074131) (lf 16912449603) (lf 46730922074131) (lf 46730922074131)) (lf 68723570745373) (lf 9371950412022486253726) (lf 3277083)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3359063)) (node (lf 11476967587) (lf 14027432137) (lf 13651140118577370775602) (lf 14228185172))) (node (node (node (lf 1122439) (lf 548916) (lf 1122439) (lf 1122439)) (lf 12550824099) (lf 1810525) (lf 1148555360443678942)) (node (node (lf 117108257235091) (lf 14362992726) (lf 117108257235091) (lf 117108257235091)) (lf 17114325179) (lf 7181475939) (lf 3244331)) (node (lf 85837127663781805736230924) (lf 8560262138234951729288) (lf 16040943787) (lf 3539303)) (node (lf 29139809902597) (lf 8043744303020015894674) (lf 9224480056518695862450) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 12214460470) (lf 110511187370117) (lf 110511187370117)) (lf 11437512784544503480342) (lf 139103053766813) (lf 3285391)) (node (node (lf 47832447049751) (lf 139652204838996) (lf 47832447049751) (lf 47832447049751)) (lf 565315) (lf 13134550210374361710628) (lf 3506487)) (node (lf 6375858207) (lf 1925339) (lf 15906676941) (lf 3473785)) (node (lf 56628540153895) (lf 9003002017000365523092) (lf 17114783959) (lf 10469408796)))) (node (node (node (node (lf 1335431) (lf 1597480) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 123709622509781) (lf 17114816747)) (node (node (lf 1812111379) (lf 13422362691) (lf 1812111379) (lf 1812111379)) (lf 9224227824150619963546) (lf 69825364451415) (lf 3490067)) (node (lf 7969714099905612644488) (lf 125908377215173) (lf 9076843046387410583718) (lf 3195211)) (node (lf 123705863954585) (lf 647239) (lf 1908945) (lf 425991))) (node (node (node (lf 13221568645) (lf 13422362668) (lf 13221568645) (lf 13221568645)) (lf 3691421747) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 15944596496389) (lf 13422420040) (lf 15944596496389) (lf 15944596496389)) (lf 139100906021021) (lf 123710025212121) (lf 3359011)) (node (lf 102815008776339) (lf 8486466157489704943750) (lf 15638257865) (lf 3539287)) (node (lf 12013887651) (lf 1728595) (lf 2007251) (lf 15033491552))) (node (node (node (lf 1122313) (lf 1695796) (lf 1122313) (lf 1122313)) (lf 1387141674136125476) (lf 53332555767885) (lf 1148553160883421374)) (node (node (lf 117108257235077) (lf 15302516836) (lf 117108257235077) (lf 117108257235077)) (lf 140200551866551) (lf 15504023779) (lf 3457325)) (node (lf 6936696433977169445004) (lf 745549) (lf 68726792478765) (lf 3244399)) (node (lf 55528894341157) (lf 51132995510293) (lf 138554908639444) (lf 109961363914776))) (node (node (node (lf 24740957888517) (lf 123157516910646) (lf 24740957888517) (lf 24740957888517)) (lf 9076653869361651925158) (lf 139103322218701) (lf 3391749)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 1614019) (lf 9003074085041039229092) (lf 3522875)) (node (lf 14966595743) (lf 6241787981) (lf 1957999) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 12618104422856248672278) (lf 16577650871) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 14227767336) (lf 873787397950718084) (lf 873787397950718084)) (lf 12483649698) (lf 123709622509721) (lf 16846119099)) (node (node (lf 10403094675) (lf 1597519) (lf 10403094675) (lf 10403094675)) (lf 33539064504365) (lf 140202833862871) (lf 3277079)) (node (lf 7969822190145161560200) (lf 125907840311429) (lf 7047274597) (lf 3342667)) (node (lf 15100813469) (lf 1695943) (lf 974931) (lf 12483354682))) (node (node (node (lf 11074183301) (lf 14362001452) (lf 11074183301) (lf 11074183301)) (lf 3959873587) (lf 14967087323) (lf 8523735135)) (node (node (lf 46730922074117) (lf 123158724870216) (lf 46730922074117) (lf 46730922074117)) (lf 34638576148527) (lf 1013431976714764496) (lf 3211559)) (node (lf 981871590655615122) (lf 12101532526851584983048) (lf 7449976939) (lf 3514795)) (node (lf 29139809902627) (lf 6107619411) (lf 2023635) (lf 16912449543))) (node (node (node (lf 22541666164741) (lf 15301640244) (lf 22541666164741) (lf 22541666164741)) (lf 1387141674136010772) (lf 51132995575837) (lf 1024097)) (node (node (lf 954848892909928580) (lf 16913129596) (lf 954848892909928580) (lf 954848892909928580)) (lf 1564861) (lf 15504007331) (lf 3424565)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 68726792233005) (lf 3482023)) (node (lf 11074289796) (lf 12544200348022960848916) (lf 974935) (lf 117657945423896))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 9076653868811560468630) (lf 121510330736797) (lf 3514795)) (node (node (lf 118209782145171) (lf 138553498501216) (lf 118209782145171) (lf 118209782145171)) (lf 1613893) (lf 9003074085041038983332) (lf 3547567)) (node (lf 12819095703) (lf 14027432133) (lf 17114718443) (lf 3473789)) (node (lf 22542605918217) (lf 119311441748119) (lf 8389615723) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p2425680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c407805b00b21f2400287eb00ba206407080570336275440f84370e5619fc37180f093ab109c06a8116875b0eb426449d38c2227463098370939f183c34ec5d30cd71204094c2b90c6903c6002805900fe009c0128003000226a412d80f104721a74094866b0d591aae23d819d08770ecc21484c8886f001402c807f004a00a40018001131e03cc34d86670d5604ac21d843707bd273648e82ec93970b2c13c49c9924e0f724e3c429033a04724e2c251049e007a4e1c6330b720a52002c05b101e001440649c189ae13d24dfc5f105b609e24dec389070e18c24ddc60f0c6126de2b689b69373160432849b78c1e174431849b58cfa1dba4d9c61b053526c619885f308211d063a084ee935f1c9c3b686b0935b16ec14a477f8ebe1dfa4d5c96d04b526a611b825a934f0b4c2f88650934b096c4d1c94509dd26862f0823704d10b36166808a933f1d143af87289333170413e417582ea022a48fc67d0dc11b5e3af86d68d5f247c3a142878ef61d0a096c65f10c502064c38984800b02040478059010601fc01380250046001c00180010552097c36d86df0d0619ec37386b10daa053c1158225086e0df42a2835f000a1c6c333866f0d361abc07880f3025a17ac1434357859e0a52143c23f050e09a2040c35701011b061e283ea8103016c02c807f01021b041318027004a008c4cc880c933b18cc31d86111271266e0d08116932317542e484db13220fb24ccc989101d262e2f7840e93130aa412a82250dbe1db436a49878d9a17ea1abc35700b620324c2c45b07c122861ee86cd92661da21abc3570552262a002c081000a1b344c489868c47228400f435780fe020402c805b0d82098c0008357011e020c01380250052008c0038005131609544c286df0dc21c5438b867b0cfa198c33386b10daa1d143a886bf029e08ac0fb85450c46265e266851f09dd26563d788cb0115188e311856093270ecc2644991819e007a4c7c3b907b9262e02d880e8da322043cf801e86b3208c4c5842902390d5e047805b010201fc013802500460014001835706b2263c152812d04361abc3ac86d0931f203c12a86df0cf61ac436a814f06fa08aa4c6c53910bd262e0d0882293130d74093821a930f1c5c355808300fe001c001812d042e0d7a4c2c2a904aa1b7c33d86b10daa053c115837d086e15141af46c1800a000c00080f103ea1a7c3ac86c0930705f409f46a18dce1e0c3504981810a0d7c34587770e2d25fe240863492fb183c319497b88e60faa4bcc3c308211bc634086f08f031e0c3c049778eda1daa4bac9510ecd25ce0bc80a302051e1626b85128dd71e143b686ea92e307bc282496f88f211a41b8496d8d021b924b5c3c3081525a608589678dba25963bd86a2924f24fc37144e9924e160449784e8878f033c1e383ea92c71d842d746858b1a162c10481bb09ed01b6042806d0d121dd4342495f825e0a524aec5e90a0a16ac1364693810a19d434944e9924e163427449578392095a3d1c2ab0e97075c12b44e990a6257444182cf0ca616fc4ab84e9118a249c2c088c30afe17bc43688530bd217ec3b386830e960aac41b474b90da16f42d885e90aee1d2c3d185a30a0a07bc40c47a390da214c11b85e90f4525764ab886d046e13a446289270b02230c2f4857f0c060a8c4ae85b10b7a16fc2f787a3917a1e9445c85fb0ece1da434186790ec21b7412b82590376257c3d189618332022a3d1c7a511721e8c045495f8cbe22fa3d1c8b911321e8c45d80c707721fe42d784cd118213dc2b7858906e211a426247a3917222643d184c3098a10941d887d706e202e422681310ff125763d288b912b7247432949598dca17ec340877292af17c4169865292ab074412b494192421df249fc67f0e5524d611c82588f47119423883708ef31dec3bc44e9926a16c432984e905a621b2274c9350b62194c42985d11182249c2c088c30a3e177415e85d3117616dc3d288b911320cd42bf823709d222f420a80e10cd317ec1358543929e1d9a274c2370a3e177426682bd0c4222e444c88970f460ee42fd87670ed21a0c33c86e70ec21b74392874304d609a42d780ed03e219a42a9854309d2095c12d829d018e18dc48987f889d3075c0ed84e900160f64330837d0cc61d442b246698f4a22e445b88970f4613b427581db0612002c334866b0e32022c16c88830c1618341af4935924e1604461857f126a25042ec85f110da24fc42949538bd213340e681ef09da14143a0c74112a31e0c3a5494f8f061b9a4a6c01f03fa027413d494b8016021433287770d152506329894110a5252600589478cd619a24a0c935124e1604461857f0bba0b4c436893f846e250431886350aa615b449f829d1182095c26684ed128b1b844a1c75f0e89250645c8899122624e43fc88bb018e17ec3b486790dba096c12c893f053a18ca49fc56d106e075c460493d8792105249dc23704b124e6235847d06e124de070826a926b249c2c0892f925e230a499c77b0e4924c6233847706e124be2938818925b0c24495c00b06be19a43b28718925311cc31849278caa1e9445c891c924b19e4491c7690bf5248633d86de8ce7002c33a8672923f1dec3b4491d85aa022a48dc76912331dec36e49178cbe231248ac6170c320dc2489c46f09060dc2488c3f70b5a09aa487c31707cd) (ReplayFast.packedGroup 6 0x1da42fd859d0b3e13bc4cf83dc94b7178443f47198e320d7a3a1c7250e86294a4b2c9650e49296614386c694af13342754a5581fa1042529c4ef0b520f72528c303131d244e18183e08c77244c15c863a949f03f413c4a4d831a0eb2523c2ff07c10eb6034810e81e3183c45a88e30c220eb448982b90c1e16cc45a88e301e128ce2ee890a93fb0ae4001467f81820f721d6c60f10ca185444a8239116a238c4e985c30b66202c15080c704b21b7437186790cfe1da43958a4712160eb446387610bf6167c1ee82ff0606241c2b98a328ec3183c341c53110550eb6307868311f222d447189d30c2618442e285bb06620eb43f484211362102c07d876109590eb630a860f112a0a8406382390d0623e412c86e30cfe1cac36e86790d4614dc198860f116a238c4e983af075a0d2c1a6841d00ae24040c6810e875b238c3e282ff070e2614480841d075a27f425f4a478c1e291c4154a4b8bba292629285fa948f177430788651016185444a82a1018e08e412c86dd0cf21da4522c5270bf51a0e30788b511c6274c30886830152031c060880b0fd2244c498c2b90336000c1c7815e8d07183c45a88e313a615c43078615112a1cec11c86828ec324c40d0842907591a0e1dc85df0bfa170c2d982590db61b7437186830cf219fc3b087690e5616bc2fd898f09ca147417f84f5120d1cee14f88488e4f183c45a88e313a618442e285b30e4d1c6e0e5820e8cdf1cec1af866f0e35199e11f80e501d2178400586650cce1a2c0428a4383da0afc1344a418b8a16cc189841907cd1a9e39f86a6947f17442e184d9126218c233dc6df0dc219ec33e877d0e8a189c2d184ec947b107c51dc65f120128e614f8a378472255a51ac0fd04f528ce29984f49463135c2f983310a6a145a517c5e903de09a2516c5e10bf528ae48d82589453148c513c1ef041128960f785290415288e0788633070e274a510c7fd0f1a196432f880b1006287e16585f10c36194c50ec4a30115286e48d82569433030412f4a178f061cba0f1c24905960a520f0c1e10022078a50ac2ab04ad284e1c6854d06e11a66222813e8197002c06586610eea1a62506c5c51419284618e83e6941f135c18b853509f528361f386110c260c741b84a0b893e193a4fdc4a113ab03ec2074989931227543fc85310fd5275e32c880893ab275440189890ffa1e344fd88090cb2202c4eb8a098b0217b404582d50946195a503c08b14030b5432849fb931227544018a01083a14743fe87f70f1a281c4fd834713fe0cda503c98913aa200c28e87fd0fee24c450388050ba215b431885c30c2613d418a8370940f14b43f54a058ba215b43184a019312275440183b31401280e2bf89f8940314743fe87f70f1a022c3f581990a4e131c26488070946202c32c8809126227fe2b4857d0b3127f60bb808a93f7275440183b31312275c4c4851d09ba15f428885ed1016196440489f98ad216624fbc57d09ba14424fac4990792102a4f9c3c312d6175418b83e709720d2a4f8c0f9011527be24d864e93db159c26c84f493d3035c1f649e38a5a20124eac9d50cbe20224ecc5c30ca127564ea860f13b11c9e49c872693ab26244ea89d98cba202a4eac9d50b02275a4eac9d50ca217b44ebc8070a4e1faa4eac7fd0f1a24724e8c58113730b4c32849898bf617642ed85dd0bc2202c40387f11312200c32f880905a626be30789b8931317ec2f087f10bbe20042ee88070bb6202c2ec849f0b020b4c32b495b8032037a393c31307cd1c5e16f86508e2b24544ad466385a6278a31bc6630e2a0d7a1efc0fd06621042112c4cd09d9052e3bb866481e3000c31a85690ae22742048c3311362172428b40838a7e151c275407f87720fda02ec33f01220cf202dc5ad07b901663048288805313bc011c94504ad001e3be876d0e4d00162f282c304d5000e31b85b30c75000602d880f029620a400082ab10190006014802500b6203c0a5882900ae038402e88190046009c047800500b21f2411280f10fd6066c4ea881f050220444d486e30cfe1cac1ef8001000601fc4c780f30d36199c38b86df0cf61b540418007101a08ac2ab855f06bd03c615680f10502151611b881086b3197c41142258cbe0d620a5c05b101e01643e4805d10321e4440e8817000a03840478027004a00a401180570042052c4c487eb057227a41408813102208e44d486db0dbe1b8c341867b0cfe1bcc36a872b044a0a7c406422580b20004001807f0052009402d805701c2017440c87c90336275440f898f01e61a6c33387171042108401088170f22207415c89e91026001404180270046001c406822b044a154c2a289af05160b0c415897d0bde16dc20789c78952022a4e2c4a1011526263c8881d102e275c4098281138a0b3430a82b510220a4c11b8211131220320a5c791103a052c3f589c71046066c15c89cd0cba20aa0a5c791103a0d640a5881f084e27624f5c31709e90f7e1dd845307bd27a64e282cd0c2a279e14a812f01151ace33f86b28297261422d814a93cb17c413c49e38c1e194a4f0c867053e20ba4efc2d90115277632e889493b7127c2f78652935f169430683df06fa0d7a33ac6750e3d052e4d7814a93b304740ca808a93af08e415080f082e305c4358c175052910de15b863482930b5c13c40f18292095449086b0800b)) (q (ReplayFast.packedGroup 6 0x3e4329843f09550fc606083f1089e0aac341865f138e097c54dc1c91045271e22786591202234c3db88a70dba1b7c371877b0eda1cfc3b4877d0e5617ec1ed85a50772189c47885530bde271c50f871587021c5254bca4b117d287e28e85990b02208c29388fc8d0716842cf8a8487e30304155844f0d461b7436f86e30ef61db439f87690efa1cac1f083db076e167c2d283b90bf6189c32c85530ab6287c47187c511f2271422780c10dc61cfc39583db077223e436e877b0ed2167c2fd83f10d06231a1f8c3b307e1287e17f8a1f152d0fc636e877b0ed20304371873f0e560f6c2cf85fb0a3a10741f84a978a3a2a5c2f78a9b0b320e8c2c08a9d00a2015420a4a9d8bde14744b0808b098e0b5420e86530b8616cc27a8825118214a44814a9b8bde0e741d983b1097a103c205805105f20cd448a85810c9d2a6626b8a8e952f233c3d98a0911ea149c4104a1f8742127c25187b301151a8e155844f04b2097c3bf85a10b4e16b411b81bb03ae072400383db0aa61c943bd87690bf6196428e86a3073a0ec425c882b1102287c32982cf05aa2a563cf808a943f16f42d885f109ee21e2440c61b11022452351c59907461e44409882b143e20421f8c4c7030e030436e86e30ef61cfc351872b07e20f8402b82ff06a5153e2a78220952708e4151825c89270efc24983f48cc31dd4330800a8d9b1b341ec4a91922a17c416d8650951f17b42c08510951b17b426f85ce9427171417d85b70c6a18cc2208a12951716ec2d88a898ae218c2543c41108260f242564a8584b22a0e49383da950302e453f471f8e3e0d7a52cc4cd0a4628a452c84ec94ff043c4b3825894fb08dc1364a7b8b7e0f9a53cc48107d529de150825894eb0ea41a04a7382ea09e2537c61d03c5295e15e827e87e3030408743e987d216dc1f8463b8b4e16ac313863b09d9283626984d51255274e22c83da933b16941ed4939846e2852492c0e901ca252a48fc1d113511dfe15189348ec30c0c52b47458dba1c9439dc25b0e4f16b41ed46c9923e1b22003c627000e0f6a354c1d1120d19f607585eb04d519e619585068c771dfc3a246298c1e238c30888b501e223bc49c89d30c2a22542e185b30c76240431489070ae60c7450684f509fa267420b851d03760a7447c88650bbe08e450d46298c1e18ec48088e30c2222d407888ef1272185444a85c50b66219439d862907d6108c20b88c711f21d842ef892514e518a630780f111de02a435487270cfa231c4328615112a1cec11c87e90c52096436e86790d46043c034882a8d53183c4328615112a1cec11c863b120203c44778423082e231c47c87610bbe29b2340c6810d511a2e345808484ab08e40e88255128b259c087463b8c1e2194307867d0fd2238c30888b501e223bc4e985b3128a0c4c1c488c70ec229bc05c863b101525163078945120e238c30888b501e223bc49c85c50b660fbc0548a6f0a5a20aa537c60f0cfa1fa430a8895047216cc30888b511c6274c39d82590dba19e4351876901e223bc49c85fb0bbe23e42b8863b1482202c4638a4d1055251630788e3116a03c447789d30c2a22542e185b30ae60c7427a899d09fa147414e81bb10ca08e450d85dd0a66242a33ec60f11c6184445a80f111de24e44e98615112a29dc46388650e761d8433e8907063a251233ec60f116a238c07888ef109229dc463861112721d8430a889510ca1cec11c81d70cf928ae2668502928b17142d983e707de02a45158a6e8cfb17142d982570dc219f43a28a1b0b3a177c27788f905fe106c1f346298c1e219430786290fd229dc46387610c2a225439d8a75015228ac4a24a778c1e03c447784270e4d28ae11c8a2a928b183c45a88e301e223bc30889390c521fa453a80a90b66185444a873b0472171453783e7109225145068906928b075c53b894504b929be20d8a6e94ef0bfc277859d0bf529d630780f111de18a43f485b30c22185444a88b511c6274c39d8239127217141f583ef084e106c18e88c711f2241c3b085df109229a60eb8a1b943617ea314c60f0b6618443098615116a238c4e980f111de24e45348a751202061c533841711f2177c21188c7112a18a44ce863b053a202c43280b90472096436e86790ed21d842fd46298c1e22d447189d301e223bc3088939030e299c20b8a690c2618a41c182ed098a060c2574a75830e238c45a818d101618ec15c82ed071e05740bd815f013e0502534c60f14d220aa539c2390dba095c538c1d7109129b64ac825894d3183c4718611116a03c4477893913a6185444a85c50b6629a443f82810fd2219411c873b14e20f9c1f780a904b21b7433c876914da24040c6880b0ae218ea536c423082e231c47c853114d929c630a860f112a08e40c388e30c2222d407888ef1272274c2d9831307120c74463863b120e14c440581d1031a02e412d89010dba299c33c84170ed229be47c8a6d8bbe17ea533c5c50b66299a534c60f11c6184445a80f111de24e44e98615112a098453487e914d60c4c18e88c7120e14bc4328849145a246c51c4a6b8b8a16cc1f3811307dd29a6083828294cf13241bf83e694cb05f40a049b5936a1b2208dc0fd0235298e33e86c894c3150c2fd494d8b8e16ec00c894c8ccf043c08480650ccd297e2ef83b90bf61b341ed4a5d8a6613da3a1c7430cf2) (ReplayFast.packedGroup 6 0x1f1236ec88715291a8e3e481d10fc515162d984fc89cf05442278545147a20bc41b82370e561fb415680c709ce196412c884310921b74351877b155a2112550c61d0a96153455086508e5728f40a8883b106a25bc3ca86590e562122558c52b0bf52abe32c8848955b1da45254aab855a0a8c3f94aa18b820a4a541c2cf09fd296e1ea83d8947b054432f88409467186c16782b3011604bc14882950b82093c2a786508d6b021434487750d691a3e2c1865088270e841ce84c6881b10342df8412852f1d643474291852e171c1484a278bb6296a4e2c1d1108524de11b8a2e922b110c22282948b4b177c2f08874864f0bdc193454582a220bc32c865f02a2113c11b8849106a1e5441d884112c2151441f83b9122a16943f6491590761e5441a896f0e5715fc48a46df828612322d2c2ad018e2a12273c2ad018e139a2a2c41d0a89139e11b85e104b21b7436f86e30ef61db439f87690efa1cac2fd83db07c2169427386268e8b08dc2f0852d03a2286a397c3310815121615e893687e31b2410443d58b520f54277415187e2054424244f987720f6a242c485089e19643f488c71056196432f890103420aac0e485310e5e13e42fd823704721da443f88950ef60a04165874505da031c159880a8e5f196432f89010342177c2f0868311f221fc0548a3d050203f408c44858556113c1e88621090a197c32c890111c61f143f481a108520ecc2638491144e022c4e2882b09420a040e488f910fe0ee449c86db0dc61e0c39f872f0e560fd41ec8329096d289e155851d0a72241c3d18aa0938b06843e288e3011620ac2508181039223e408c83b901522a0c12f44858bb2176c2ef85e1138e238c3e287e911f221fc29b8421090a0cc407e89c50825279e01f80de890b10842f983310e2a1214220c441087e102a4e3c5db14651c561c38381069515d6168808a8a8b17bc24f8715098d13e62988a1a896f0bfc1a5415182a212dc1f88545076613e42ba82370f9e21c43ce81a10852287426346e785661fc227cc3b303921e8c40e87c90a7213e22bac62102a20fc425b85450aea0aac4e3844f04ae1b6c36e87830ef61b9c3638769144e14e44f38903154b17742fd4a27953e0ecc27c87c90f9e289c3f24a9f87460e84438881d11b613fc3b5c2bd145d15d62f685810a6e1dac2ba8a0909ae0e7c54745458556271c22785450d461e8c54f88791543156c31d867b04ad2a7e1558a1f8bc208dc50d49e78ab619ea3d1c1d7039220922bac5810bda1dac5048361073a0dac2ba85988ed7014c02a85188d4716042f6853309ae144c5478053073e28222a2c9c7154a2a843b3876b0ee61e0c3b686ff0de61df437286a3018e1e8c29d89e7046e15124f3c2ab12ae20743c88a9f0c2e159c26c85510422287427f82bd059e204c30182888a8b0aac438879d10221fc42a28a3912ae185c4338235059e0acc4f347a38556113c3d185a7046e08e431388670aa60b3c2cc84b909fd1e8e15589570f4620743c88a9f104a159c2cc84b9143d2aa611b8956954f17143274aa5874615fc2a286dd0ef61da4550caa1145a21b2550ca4b0bf6178443d454585562a84063825f04b207242a24aa185562a7c0e48a3912ae24e4433823510d61fc4167861b05660a5409a847906e12a7e40b896f0fd5271e28e8aa1138e160454f892f925e14c42928826953f0e8c54f4aa18f921e243ed852714121f9254fc3b309f1271e4e3839d076612e432a8a1f923a13fa4e3c1a1138e0e8440e84c70a6210a445c49c78a3a13e432a891581161e1648e84a309fd19563c885310f4913e60d08429098e128c045804f00aa0d4225bc1510f0a17c40d0828105a60bb425b85c704f203e427c83a3074213fa27cc62109f21e8404544b785a60a040d085f10ca612e425b86548f0b17c40a883f10556113c3ea87c90fb60b4c3c284ff0ca6170c2d985fd0c3624543e88387071a28e436f876d0efa189c2ad87e30b1a13d23c2c7db0f12287236ac0c70f8d195e50b87668cab131c1d084a301160144027811c89ff195c2dd865489f3186c48a84790575123e2d8864e82a3197c0a8434789fe16d427c427d87720fe20a8c3f10fc2208c0e4827d050221dc49c86df0eda1b543be844f138e18841e8848905560d1c2ad815111f50d1e46987b70c4e17f4301888d0566022c113812f04220a5a0a8c82304fa0a0443b81c912721b6c3c186e70dba1dec363844f138e188446987b70556154c04585e1046e123c13680e107a212240cd8785030a05441a3478587a210fc2428381143e286a247c1e503de1e121a3caa1068e07940f788fd0bda123a1a3caa10bc2234c103826d0412015c070851d143e149c08b8381076a23f41a385ed09ae144213ec44f1046271c0e4862107a212240cd88d30f6e0aac17682b302aa22343018a390dba1b7c3bd876d0d8e1da43be86270aa6156c47d808b153e21dc13e80f903ca0454551c057040d2a7e46987b70116229c1e885e115422a7c2f68a4511f92a862c78581143e289c47e4a9f8cae19440c084a90b8616cc48a811908560e1c54ec53909e91e1647e85ed0f09271e15582bd059e0b4c4468877047e180c51c85e10db61b7c3c1876d0dce1df41348a2f0c4e079447e855b0bda23ec3c2c581091f14cc3c24489891e0d94244427d8be209dc13e85c701fa))) (q (q (ReplayFast.packedGroup 6 0x83a596c20f034e0832595c0c110c50b06160826a9653237c00e801300361d7a182c8cb06092b5630986110fb6004c56a4b278c22184c56ec56d15b92c961d884c4831701940c5810e95bb235c2b8801d00262b72591c56d10bd2c860f2850480ff177c03f4b1f8766131258ec56d10852c6e2b68804963308e43524b178bc2212a58ac2c7058a1a2a589c1c109d92b563ed86110c262b52588c209004e0832587c2fb05fa173a35ac3db06f20f7221ec3bb024e115435a843c961b0bcc17783dc8d6b0eec21a83da82970ee41de814b01e9064635a8190961709140e084d107aa139a584c81d0026007400d870e960f004406e4b05877611441ed4a9d862a2a72581c3150a6a13d2349c4ed0412132c0f28512860b004c182422b89de1d243a3896d127e096c2d6867e80ef072450c86e10dae1b8c570822b044e01e403b809a81c71334448409b818208e410a8213042e1c6438f89490d260ef409280e301352c0628d88da8eeb004c3ba49c583922712023c049008e042a578caf108212bfe4938aee95fb1a543704afb899a148c27647298e52250c2774af98ae615ac369c8570da52bde0e684ec95eb03840854af390e20074009801b0e992bc608084ad08152bbe05d845b07b52bb618184ee95d717a40f78523099a141a574c52f0606294a569c01315a52b9e451825a95cb154c0014ae3842a13543464ae180ea08aa56fc83b0ae22b5e0098ad695bb006c38e4adb877a0f6a56cc857000618d42b485710c261b4e00e801b00261cfa352c0c104b1086634886a48017002c369821895af006c00e870c95ab007400d875895a7007400d86d08eeb007400d8734860b00743ba4031818a01dc1828063039600c2492c1ed12492b1633e8763057a124432949b38426252a492c1e9124926b649281ed041925360f481bd0415243e0e6820e916b179413448b191f614b441148ad8b6617141f548a98b0613742a848a78b660a52451c9190dd1227e206840f0be60cd244cc5d509b2173a435c24905ae26ca428c251049e0db241ac5d5121d205e11d823d12911fde1c6838907dd1f562ed89c703f21c423d7c61b05250d5e30d83568f5b17044d647a18baa13f23c6c2cd011604bc14847838b6617141f6477b8fd607444024777846e09aa28ac5150b7a146209dc13b06d91dd600d86228edb0bdc1f74765802a2532044c08701111d8e2f58ac4803f1edc00f475f8f821d7a3acc7890eb11d363ce874c8e7f1e6439f46238f5e188a39ec7b30e791ce63de87388e6b1e3439a471d8f721c72388c7c50e211c3e3c8870e8e1b1e5438647078f4a1c1a1b8c7ad06e11bfe3d586fe85f3015417c4337873e0cda199c39f06650cd61cf8334865f0e5c197432d872e0cb2197c2f1065d0cb6178832c86e31e841b8401d803a0dc2009c01306e1006e00d8370803f229c00f475f9162007a3acc7d5003d1d36435801e8e7f214400f473d9146007a39cc8ad003d1cd63fb801e8e3b22a400f4711916a007a387c817003d1c3641a801e8e0f226400f46ff913e007a1b6c36d003d0be617c801e85f70bec00f436386c6007a17bc2f7003d0bf617e801e86bf1cf41af40858e7a0212005c73d001519b63ac866c8db31d9438346658eee199233bc7750ced06ae37f81aa8d971bfc36546bb8dfe1b6235cc76d0e1916be3bd85ae80631dec018409b8e7e026a35bc73f0e691a5e39f87108d131d7c34446958ebe1d32348c75f0e1d10f63c1843c8d1b1e0c34645af8ec616ba21ec73908790d7e38e835e83571aec0d5468d8d6e06aa344c6b90355026e34b809a81271a5404940858d22021233bc689010919c63468084806319dc018400b8ce2002a336c66d0015288e1d08a1c929b006c4a6492580922492506c2f5141927ce17b8a2282e310744f94089811205c24c8c2fd1321254e291895280db011c0364a6788e2299a51fc2fd147d02462f980909263120c4984ad1834210ea112c51f0449001611f800483eb012c0fa41f7809607da2bdc39b0af50c3e177830e8af30e6c2bc431185de0c42186c2ef061901ae023806a865f0134197432d809a0cb21d5c395075503d602480f481e701240794acf8746022a507c5d5141d0c8e17b832280e7013c0394071809e01c21dac39d0769041602881048207014408141fd80a607f20fdc05303f512b61d084ac879f0bec1e7432585ee0c92257c3a1095d12ae1d084aa866f0be419b433385f20cca2c2c3a30b090cd617c833492e701444b94acd899a1412565c8910a4a220a564c49f09852b1e2f983310a212b161dc80eb07ed0a5e14b80848297002c0a5869a958716f42d884fc8ccb19940054ac183de082a55fc30306791bde3b7894309e11b1637f86f68ceb0d7c33a86c48de71e0c3794a918b5613b24b7c0ff04f1258e29885fa928f128c26286ad8b1e13fa273c78312c5122630e8292825704ac00589470d5905460a884e712de1fb406382ad0c420f44244883b0f2a113c34186590dca17ec4248a09101a149c422496f90761e5441a865f0cb22104424847912de022c2bf8a90957b17dc08082789577171c3294ab98dca17ea392c443087e194a372c7730ed21bfc3bd86e50e4a1c9e3938258956f014402987c50be209fa55ac5c704ed2ace2e38278955b0054028800d009e2a5606f8114947b03f4206472b8cb2) (ReplayFast.packedGroup 6 0x22543cf886717e21d123cfc5ed0f3e171c4e8479f910e1e7c4f84ab5841227fe4da85fa81c7038c4418ab51112138c443879f0cba19644468893034211cc5f88b750e8a219c4f8c5f513e126e640980e311062ad444481d10a5a138c4438501099a14ec4dc88950cba19644468893034227fc212892917e22fbc5b683c5172d2ad60e8852d018e2a96181874293ff221c309861115a60ec42b885849373038c3cf8501066a13342ee888303a214b44ff888d154a1d9c3b9876912a21b2c499828717d2265c4458bbd0656219c2818507050217c42bb81e505a62ad44dc49ff8c7a13342ee80e311060744296865f0bf6224c3b387730ed218a44a886cb050e265c5de886717e20a042f88b21046a286a071c1d10a5a221c3cf89ff111a197432f88951126183c07189af112217742fd876917ea0a1c44485d317e22e7c3a28b8510ce2fde2bf89a6935f183c500808a81c727fc446865f1126197444a860f03a214b4443844f08b6222421385d317e218c43a285710ad2219c56985f105a60f144d780e317d92fd63b489330ee625b4063873a861b1984380830c97e71abc27649ff93fe2fc6154883093ff221c3c2889317e2224429b83b315a211dc23389fe97e31e1444981a117e22224239843a97e317740e8852d018e256412f4bef8ba611cc5f6c3eb07ce02a417f89a304bd2fae3c288929253174c4944be9883e2fa424f85ef08152fa61db83c31112031c5f3c30307b92f962f689ae93ff27fc5694be3816209625f0c2570b5613ba5efc53317bb135c5ebc5d109e92f562fd865d0bc222544e88866979f15f426e8ac6976715f426e851297230ca45d54b8b8ba62e420c9c19301152d4e0fd8a30959f17445c54acb8cba18a255dc2d30be20bb45d98ace953317443194a7b8a662a624f5c5d513d528062c085ed140128765a383f4910304c422647858cb2225432f888d110e1e7c3c28891123a1604443879f143a13fa3c2cbcf111214045eb8acb0bba17ec409876712a2285c3cf88870cbe223432c88950a022f54445888306562b2c2ee87850aee140c28485a903ca07bc1fa83f910ce124407085f105a62aec13f47858ee21a5c3cf88870cbe223432c88950a022f54445888306562b2c5ee888f0baa1e141d283b1067a247444082ff09fe194425c84bb14f51e16443879f17be2d4c3c2859896a7221c5a94bdf893611944b084c497bb1da41438501159613345ad883097b707345eccbcd04492f5e32f888d07662f3c44484230f3e221c32c889512c2288c2634bd58bde127c20b896b066a0ecc4b084c6979f197c4468659112a221c3cf808b0332128c48e84ff0b1e2f3a5e9c76714952f3e5e784c497a325d42844bcf82a221325e6c28712451e16045858d0f09252e0f681e912952f2e0ff810a979306ec27d47338bd203ac195873307f216b42d4826d16ee141a399c5e90e6e1ccc378869504da16ac2834bc7893e102c20685c50796040c0bf86528a331604547851909be07ea5e2c5ad07f12f0e195827c978302bc05f8664848309041364bbf8b7e0fb25dec5e903de289419d8506977725442844bb9969615ea4a2c94504bd2a465488256976f0b4c045858d137213fc2e38181137d2ece0b98177176508ae181822a96430b4c4dc82770aee2c825dac0a907d52ece55d82789763092c2fa81f904fd27662f6858113b2146a5d7c4110816060404e8102975b07241074a87881a104454385cd03062af25cecb9d09e92eae1dc83f497530f0c1f34ba78b52140a5d2c4dd0b9d2e8e18c89e89743254428145858b0a1662526c0b914992e7e5028631111e154c57dc1d115f509ae2d6859f04d52e76021832297370cac2814b938ce61c0a4aac23712a92e464438b910ad215c45c28b9315a51a8613686a102152e661dc83db07ea24cc3984b978ad22b4a4cfc4eb133e0f62115c0c104552e5601f84fa9727184c31a4b918c66000c3088b84971f1dcc3408a4c970b221c2358b84971b06340844b8b8ada18cc4f985c309e92e262e683ea970f18a45024b8588fa2b4a5c1c26d04d219b40b5869f01e52e06493825896ff1994382832c96fb0ebc1c84b7b83b6096a5bcc1b30441272e12489ca8457074411585ab0b52272412d422b83a208aa4fdc5cd0b8227ea5bbc6950dd92dd62128b6d0b9a16e421d8b7387ce2dc61f58b6f80820c925b6c47116d70ec42644b69836a07ea5b3ca1d09852d96232849b098502de02f80b7021d29de05c8a7693e30a042ba89f104f12d3e2aa8b4e96c70efc1e0892a96c308740dc4b5f8496093417b42418482090c3324b5d8b6a17241f64b59953216045ac4b5b8ab62bda5acc40109fd2d5e27585a907b12d5607f83cb13612d4e2b7856715a52d461d9841d09912d3e2678af6969b091426885ae848f091c1de85ae969708c41044b49899e13aa521c23f14850b0611f80e905812d1e2d48506968b15fc30b864e96871c6426889489673127c59c4b418a6e2cfe2fa84df03f2144a59ec28712660c2c0e98a528cdf08fc51744638cde118a4f2c2d313c92c4e17982ef07b10c3e1d6810f07c2017c1874b0d89a22c4a023c047161a260259dc2d313b52ce620e84c2966f0f242e74b35924a252438dc05f0e35251e4a3808a924b06f40f4820884d709a4492826a9667127c2624b318a720c8a597c05f03a6)) (q (ReplayFast.packedGroup 6 0x298454f4c7b8ece17ea209c1a108251d86143876098f3256453b4c7787420e8c32c88e318eb0b4c27f4c73812a09b2638c39f0bb617744718a7b11b531be3078bf898db17c45fc4385870a1b82635ca5f018e215a57dcafb10ad2a0e1d083a31505039612180e504d931a62f68bf898cf1964471402383a2008c57d4c65833e11ec2624c6390be14b44074c6182d6042262fc8e901821f8a137c90303a22182133c26f0b42099a62ec81f0a5a23a262dc9670211178e2f1885a98b316ac2ce826898af2c4c05a866498ab1abc4cb4c538c2a31462e9897e989b08dc33e4c3f81d630fa623c31308fe0f9a622c31901b20fb260bc633071a18d253ac06714e922d616188b4967b11ac23e8af28187030c40b49e192ce097a4e6ca6904b526ae06083da92ef02fc59e40af815e2b6a3d7c2cf0f5d257e23d80f10c6900e63ce8871032600e23c6c65f10f915164bb85fa870b250c112429786062d0a113c9ab0ee500e641782970f3a21c462680a9044e219c1c282bd123a21fc304854510fa000c2b6857110f2212c4f0823903ae096c36d86f3051604840ae803900f91516438879d070a24746234385852e1e74438808b070a00442a2887d0f1a251c623478d870a0a5c438879d011600442a2874d988a21f232dc0d5050515160018a930ae22bcc03e813102b90e1662683850a8a1d3406982828a8b03341414227989a20bc14b879d10e20b3432d887d044e21e4166808b025e1e340ae803900fa0d9c1c5838f0442093c26d81af0a8a0a5232dc2970f3a21c40018615182e022c127895e844f21c43ce80a91096156c15581d704be1b8436b822704221e321c2c8710f3a2734626829701160bb40bd818302ba00e403e838f070a3024262887d10fe196c43b4c4d989a0a5c0af838f181221f414b815f189a0e140ad8c4f02fa13146224c4f8f3a21c40454c4d8f3a21c4045829702b605f4098817b15e6281c6268a938ad2000a503c57f09fd0a5e14b884a939b064c4e6475b810a1d6a14bca0715260a5a620c5c30ca5281e23a88770cbe0a5e43e847b10ee0a5c237848315e616cc2d88c410f3a21c42bf8a06989b21f4623c65910fd0a5e2378483052e311c3194c4b8ee61da44b68c4992661cea598c4fd09ee0e1c5984c478c222bca622c65f10ed310e2b384f6952705444394297871a0a5a4a0c60315262504313454d8c3e04d414a44898a9a1222620c65d10fd305e30a85710ad22bcc23781350c6a16e460b429788de15a457940f5852e1a7c07a4c3f80d2043261ec1cf037e252261dc5ed0a2a14442e184df134e07ea61cc56f0ace2ca261bc28104f130d624f841f0985243e297890e98671bc43a44c3188b6031c1dc8a8496bb17545ae84f4985f27ac18b842716b930b631485d3181711ac3184bb78aa629c42764b618be22eda179c5b51815052e179814a87bf17dc1ef497b878625ea270c4e116c130ae30d86170c322b4a614c05300aa1452602c39f0746145203bc2a900ed2d9e1778c04922317ac488494b8096252a135c2f304d518362098b66887b183421e4ba78bce2e9a605c5c918150c36177830c8a3317b428c4b598a662d625b1c2f316c5052e024814a95e317dc578478d85661e32539cc0114e50f7e21083de94ef08e453b4ae3848a2b8a3b2c00f0ec91d86290876092f7174c4bd4a0b8bde282a52ac5f714a9297626b8a5c96c3093c5b04b0389ae2c0a54ec56f15391f563ea8a26980f17dc6034bcf8a6e2f3a5efc56d17bd27ee20f89fa9153185c4544ad790762b5a569c88715a51436029850c977b18745de433780aa0cda19ac0550669306647180131831309e2dd85b10b7a28142b68c25889e291c27a4c23836607f2573c23701822b9c1364c21887e12ba60fc6c904ad08661a082190219307618b83ec971b03ac5c64c1b88ca11c400e4c1991c6007400d8710982f088414c4ba7942e25445d383f8982b16f42d884f698270b2c124827698230364068873e981f15ac3194c0d889e244a199c0550665302e1f383eb0082027417e4c098572120c0014c07879603fc20a46798a42133433c4c0586020c1c4954bff86ce2ffa601c6510c9e060c2554c0180a2014c13d4b47968e0fe2082c10510c60a7c423410585460a9c41640a3814604125ffc36f090d2ff6198834e97f715341104bf987460e8432749f38ba215b44f986330b8613f2082c179020925ee20b897a97eb126c30c865297e313742be851a97df01cc08e4033823200cc08e450d8a1a0cd2193c037064d2fa623084f897ab092c17c422b8a5e08aa3fec0c701721f723bac7fd0ee9266614e844f150909d64cc827497970f0c20b85d308e62dca5dec6150c3e2ca259bc6190bde2cda553c39f07420e8c2f78aa7082924f6152828a86db0db439e82f900a217bc49e43cd86e2006c00e82fb05f21cf424f85ef082a102c20f8102813f0f3404f844c973f006c00980da972f07244084b85818e297a4c9c42313252dd65e5826c96870f742d484ea94d316842d58bf30bf527462f08237055229a24dcc4cf16851e7e2a98b2081c7204c29681d101c61f4405c8785112626e444689d10f3e17ea590c44f000527462ef85e10bb6222c43388950c522cea4dcc7851126197431489b90bf617642ee8bd5112126e605c879f8ee625b45f8825e81c7204c4dc889101c6) (ReplayFast.packedGroup 6 0x175447e88f110ee135c1e182d3134e173c3298583049a092c2528013003d144e2ea85df0bba30ac1e185131186201c034856d07260a744be45138bb2144a629c5d508fa31162b989ba987f160c4d34c3b81721fb25aec5e10bbe17742ed8107062e2da443d88f5134e15b45028539083215fc616847d14b22d725b4c31717bd2d862ea85df0bba17643358b55921223dc1e1851285e7176c48088ef05e618a44bf4af18d5e13ba179c5db12020bcc4bfc65f12190bce2ed85df11f224044e38a270bb2174c17988c700d225fc1c9866b101525fe2e9829d12fe2d82179c5d307860bcc20c83310b9e2d54578824b08d60104388451389ae160429985cf0a26269c5b44a0b8662160429b8c3a93331604505414984920522397c41d0e5d1c2e3858c39183d25ee2cf85a10c1e17442b68b87133218ca04ec5d30139054e2c088ea813b183c24f83c3082e11cc4bd898b008218d4261809d02a6036a615c33314f623d260fc5810a6629ec2cc8329074a0d0260dc5810a6e1662609c51d151d30161e185d5062e14d420c8331069e31140384707803a1c1a5fcc41d06622f3c438831318312f26028805508212f1e32984a9011508ae414822b11892dbe5b788c695772aec4d3422b920a08ac4764b9f80a22e7a1c9c5a107252e7e0298274913b176c41588ef1092072444e4b6f9056241c11588ee96c3202c580c2a910912b96314897e959f239c23d87fe83f706b40fd4a9f8b02144a543c5e910f92a063d189c5101929ce1e187a884d709ac60d49f384d627ca52cc26b173d0f3613583cc949f09ac5434a3f84d62d820c9c26b032526be13589ae946709ac56749f184d627c24a3c26b128d004e1358012803709ac00d401d84d600722bac26b0ae905d6135817493bf09ac4ef491d84d62472509c26b146528261358a7293a709ac50949a584d628fa4b0c26b12c1259e1358a088d6309ac35842cd84d60b32045c26b0115238e42488df855624320abc15702be11140a048db856e314a020c3e700820faa46bc3e707d626f45b7489d8b42030444e859f1355234e14e8ae4919f16742d083e707d602a417f89a49197042c19f80e1065225e23d4c41910691c2e060859f0b421c2a389c8b912091c2e389870b12da24cc3d448b983a2167c2d080c10456096c46288bf0dc624fc4e9489d924e096a443c5330ace2ecc1a381e50376081a438c53707660d2a42bc5a1183e083a41dc3eb00822d7a40ecb1d108d11fe087896704b511b6476880908fe11b459447db890211ac23e877485e7137c2e48331083226c44b58af100a210fc17947a98cfe096c17f8bc88e770ad43194709855224ea333c6730e11104e05680bd0ce50e8e19583f48743031c48f439f83a22732061c0c304bd0e760d981fa87270634540436b8392097a135c26b11720e741d1859886d317dc527436188f60adc00142738172097a135c81d0a3a22e41b4836b073a0e841b0873b10e230fc469883b10ae0e7c46f8c65178e304c3ba88e3089e11cc46582730ece1dcc3b4894f0d021b2c4998925082609ac3ed841f18d6233a135c925113a1ea41c9871b017602bc0c583db0cca2c541354413982611cc465836106d20dac1d0839d18ca1dd444e87a90726131c209818705d21f6c05b8633017618543338886873f21c42f0851d07420d841d188d7073e196447184ff18560af411f8bf904d10e7e2dd85c3073e0e8c0f281ef1601235e41d8871153e235c2ad81cd14b2236c6348c66953f1474299865911c62a7c5fcc94f0ece09ca42bc5b10b662fe44718857180931be0e4893890af0da41b5839d07420d8463285d10eea215c46b8c6d85521d1261fc65f11be2f1c32e88e2978f22e41d183a109fe31bc16f85b112f922d611f88b48e771cec5e3427384e617ea553c25f089e0a74001473b873a22e441d8273154e1f6c28e836906d60e841b085fb0ee61da44b6893318ee237c63287751826113c23988cb0176215c0e4873a98270e741d0800305d21312553c51d04e631c42fd88e30ee625b45538c058cb2237a5e3c8d30cba31c44714aa7917220ec139828106d20dac1b08857039228e455a8ad303ca185415a8c130b6218ca541c2cb05d922e6602851d117215b429988df04e6196463b88e314c22a7a139c39f07420e8c2ec85db0bba17842ef88e311b621c446784ff18da2a9c2e182730a3522e646b8c050a3a20742a9836906d62a0c56f88b918e2238c5e388db039a176c2fa839f074617ec3b987690d960a1c57b84cb0a3630ce0f28208978f31c447185db17b522e646b81cd0a3a21c42f08bc711c630fc61988b90a6e2f6c46d4c338bc2235c37b88cb18661a9c3b885fa8def0c0c37b85fa987f19744694c3388e630fa5e3cc6f0bda236c54f8c3304492a0e602851d11be31dc43885e1150617ea57dc5ef178d2a0e2a9881d11be31dc43885e1073e0e841d18767129e2bec32c88e3150613fc2f68887057a2fe411f82690b86079428d4c3f873a0e8425f84c5082e10940c388cf187e1f6a57dc8d70ed20a1c57d88da953f21c45418a9f047e221a638c3a1074631d2602c81d18e2235c29685531076073460288db17b317745ec4c0591ae14b41cf83a31876301447181e50bb62ad2638c81d0ada237c638839f07420e8c32c88e314f62a0c46d84ff110e149c1698871047e)))) (q (q (q (ReplayFast.packedGroup 6 0x27411588ef138e167c2d088b905e61a94371893f0a6615bc33f82ff1381233e0cf88ef02a22daa45cc255033e176c04e822b11de05442ef88f90f8a1cbc20e88c7113a306424c83c902631134098808a913b01a42ed89c70b3e16842ec82f30d4a1b8c370893f14c619fc17f88868e5f176c2ef88f90f8a130c389c4a101150bce31088e28457176c2ef88f9138e135c51385d90baa0f0c20b85cf049a092c299871106422e541f6409d84aa176404e82f30bba177c2f0871310fa242447b87c105a6127c4ed8bf50b8a185c594896110e21cbc1154871882e299a389c5e10c1e1c4c4ed883b85a61e7e16a8c4e8e7b107426347138c1e177c2ee86a998d223d2179c255013a176c4e3890d120e177c0e8852d11f20bcc341c8ef16de03043a18331083a0bfc43842f388e6174c1e18417119d0276083859f0b4217642ee85df0bc20bcc04e80c10d06171c2d9860f0c36185c30c887d121223dc3e0889316520b4c24f84ff12c2142c599844f08f22a1415088088a170e0c1bf808b13820404285827e8d0717842ef86830bc217742ec85d102521aa4389849f13b6193c16982d5059e21ec26b858315e6119c1e48b37089a029409e47138bbe17742ec85a511ea0b4c4d38bf50b0611fa354c5d108ee311204ec5df013a16cc2e2860f0c2e186447688f71652319420b847107cd02762f085df013a1a0e43e8b3b11ed02762f08683013a276c16988728d07177c2ec88e50b4a314c49482d30ad62fd423fc0130036007439e412988f604a2179c5df0bb617643e28a27138e23e448684d70c52174423f88ef01820bcc4058b010d06113c5c3447f88e60f0c20b85cf10762ea2179c2b912bd09562cf85a105e6030423f82550cbe200c1c9c461055a2a1212ac5e10bba0e4c12a88fd10ee2d5447f4255872611fc17980c10b3e168438985dd05e611fc3cf889d07260f442f086a904aa08aa44ec0c10b3e1684137880715fe096a3cfc39305e603042f085df0bba17643cf88fd11e221dc47f82d30c1e17444d386530b0612943d48c170ae60a744dd844f0d051ea600d8013003a007a3cfc39308fe0bcc060859f0b421e7c389c60f0c361c4c404479f913a17843d480c10bb625ea389c8930e17116c1508a848d5325041c9c47f05e603042ed859f0b422404486880b08b62bbc542872d053a25b41c986a904b511fe179847f0c421c2c38988b90cbe23ea385c2f308fe1c2c06085e10bba167c389879f0b8616cc30d86170c32197c47e8877117e223429880690efe1b8c34b893f0cfe16042998c1f05fe2cfc2b78c0509f51e7e38585e10bba319a389c47f0e16177c2ee871311fa282c47847138cbe11fa385c5db147511fe17985df08fe1c2c3cf8aab0c1e1c4c50588f695570bcc23f870b0f3e0f442f08aab04560ae433580388f3f03042ee859f0b3a1684484890304de0ae42fc879e955711fc4a0ca0b18d11e7e12d86e30dc224fc4a189ab0f3e13b2385c47f05e6177c2ee89410b8616cc3078619121223dc50588c50a6201a4299870a928311fc17985e1113a1ea427182b90ba225f431a856b08de2b7244ec0c10bba176c4bd89088f5319ac43e447f85e603042ed859f0b3a168448682b90726241c0e8852d04b61b8c370893f12862edc59089aa87270bcc2ed80f107a2174431a844f11390bce179847f0c1e0e4c47387838cbe23b21c9c2f308fe186c30785df0bba1e0c4a087a907262aac32f88f111f622c40e88a0b117e25a6034885687271774179847f0c1e1e0c4a0861b0bbe23fc47b889310120a841c98069141623123d4c2f308fe185c30c8c650f06186c30785c50b66171c2e185e10bbe17644b4865f11e221dc401888d05a602e453b86e30dc21a9c53187a9117e31c4034810b01c209fc29981e509f606ec10547a98a6a1ea420c83310e2a122a4b4c5df11fe23dc449880905420e4c02b8069118a14d420c8bfc8f070bcc23f860f0bba25043c182f308fe186c2ce85a112d2197c47d88b1111a074415182570dc2250c5ad8840948314c429688c092d31e0c0a182f308fe186430b861b0c1e17142d985c30bc2177c2ec887d11ee224c594846d120a0b4c52081d10a5a2314467858100d213fc200851b03ca082c36389191472211a3c1c2f308fe183c2ee8783128331ac484478385e611fc30b861918ca186c30785c50b66170c2f085df12d2197c4788877111a0b4c151853316b213ec27a8783175206ec2a980a9089e2502638c51d09f613d42c0856f167e301600981de92d331940a1810710fa23dc449846d05a630141f788c50152036406880690ebe2ec442380e112d228e223fc2f30bc2177423f88eb0cd621ca635c65f11f931a633585a498cf197c633447f85e617842ee847f18cf23f4335887698cb0c8418e8b5d86e2144e00d801d05ed11fe32f82f30bc21774289847f10fa2424335c581134d11fe2f085dd08fe23f45aa887688ff174c33585e10bba16845ae8255118609bc40380690172063423f425598ca02e40c6858117ca269c167887910da219c03482a104a931965aa87f096bb174c2f085df0bba17645ae887b120609bc47a82d3134e14b41e184190ca6233c252847d0afe2d8600d801d00261ce25aeca0b0b4a2d561698be48a270bcc2ef85dd0bb217545b08b550bc2177c2ee85d918ca2d742894c6598a6) (ReplayFast.packedGroup 6 0x25ea04ec0290bc62192014c5dd0052178443d809d0fca20ec07e85d9138e0b4c61b8281049607f413a40298bc200a440883590052054c2ef809d0f92208407e849f083e12d21acc50b00520d64414406b867e0174035450b805217844af881087fb11f43ea402982a6177c04e802907fa0b4c2858281173e26fa285c8870fbd0ff61fe81530052178404e85d90b4a1f3c43e849f083e0684564815110e62d9428543fd82a600a42f0809d0bb2257c2d287cf093e107c0d088cb098e130c2c1838108ce2bca014c5e100521d342ef80290b3602741fe81530bb20b4c1408b9f01fa30dc2e38bc68b3723c432f88f687fb1f8432f87e68053054c2f0809d0b3a166c2d0860f0bf2262c44c8c6912be16045f28a0b057a0b3c436886707fa21e40e8802904ae21cc36d841b0786174c5f686f3167a0a242b4821111510ff62e883fc92bf2d540a94899853a257c44c498b8cd61f3a4afc2d305022e7c44e47d58026007451d474785fe0172014c53100511c2e1d884be8a5f185c30c801c896b262c2e2899887fb15b455543dd8baa27a20a9c5db013a1fa43e28aed0bb620ac2ed809d0fd2177c47c83fd083e240421088c7083623bc513828101fa14c40a9890703a20c0c2978747127e0f7425a895e82a7176c04e87e90bbe23e451385d907fa106c477841f1202197c48680f102a50ff651385db013a1fa42ef88f901fa0a04019811907fa1c2c3e2808a8e170a0416889fb15790ff605485db013a1fa42ef88f9144e03f42ec8281139622542cf85a11202293c098827b0faa033c06688ef0e16202a0a9c4d70a6617440a9824b03f2173c1fe851682a7135c3e2856d17be17443148a5d00861c445af815293d30c844f449bf8cd6022c2e380f9137d1a3e30b868e87bb167c34b893f06860f7402b80a902292bb60ca808a958f03f44e54aab89ae14cc5ef8ac70b3226f41da4a3b80361d624fac0130036007438e43cd80260f32325c5c70b8a09e4325840e868b29ec2b68bdf06660d1460d49c18c3231924bdc1f90a2d25a615e8577092213fa4b3c7df0bce1f92014c1d1060616742d0802892bf167c18183d88a5f16742974941953a004a297c52f15d9233e20b819f08ea2b22465c60f0c9d09ae232826a9173160c26e851a913b183c55d489997ca0b3c43382a1007300e43f8487191da0a8c44448578ad613f241dc5dd0bbe23d23cfc61711311cbe23e87a88d530de419e468385ae092413f446d87a21f6c236460d98ca13ea1c9c2b7052909561e18419188d054e1e585ce826309345ea409d8bb6027441585dd0bbe1784413882110220b4c443809d1046197c04e85db1056178440882d30bba209c5f28828813b176412a809d02620e4c2ee85e102a2054c16985a510f621cc24f84650a1709ac30b85830c9d054e0a885dd0bb22fd4306849f13b613fc30b815304d711c420b826b0026006c17c896a872704c41c982d30bc21e7a1c9c25502621774285839301821a0c475439384aa027409885dd0a1618344ed861b0b8a176434188eb07261cba341c2550262221c306450b8bb22fd4083860d13b60f0c20b861715922f24456819f0a162962306c5db0bbe177447a85a518d2171c55b89668a17258443842198c2e30fa098c131013a09542ed89c7120e177c0e8852d11f2142c10c847508ca202c1568bf912d2231a285c5db0bbe23e409889070a5a07444e3868304a908662ed85df11f214b44e385d90786105c285860d093227d42078329066203844638069098612fc0c383a5043118362ed85df11f2105c60c860d015202e41f4880b06fe067c264460d8bb6177c47c841703a2271c2d0825b0dc62db45fc86a7030e0eb4463450b8bb6177c47c852d03a2271c2d0850b04b61b845e78a63118e01a4107450b8bb616742d080a907d20bfc1798028826304c42f0883b02621aa430c86170b8a16cc2ee809d04aa041c306850b02a2215c4758887893e160427f485788e211d420b8c6514b20fb2285c2550262183424f84ff0d52186430b861b0b8a16cc2e385e10bba02742ed85d90a1603041c985810e5f127c4038891033e1dfc59c86e3066a230c353872e8a17215c24f84ff11d621cc1828ab70a1625842624857882e31945d4460d82621aa430c86170b8e177c04e82550bb6169423f8ab70c1a054442b460d813a177c09886a90c32185c23f85dd0b8a16cc2e18255020e221c47280c1072620040cf860d153a10ba443cc6507ce108c615485788e22392354c5e1026220ec12a81310bbe17744ed86a88e5f01a4115caf5082905c60af815905660502098c09d0c4209542ed813102e223bc06081510726202c0cf822b118e14c403488e31092072442b422b8bb6177c47c841d0e5d05c62d985db02e208ac40541718bb617644e385df11f205c446380690a62105c2d080b9055a096437186e10d4e1a5c53188cb14fe0bfc0c38b6d1752221c2328c1882e314d419881708457176c2ef88f9082e067c23a872e8263176c2ef88f9138e289c04e82550b3e168411588ef018205441c9880b033e250417988b90d4a16dc37186a7127e19fc17f8131119e1074463806902160384299856f07622ec41c883470076077a098c5db045623bc06083931016177c47c87c50e5e1074463889d1832126409849418f8a15d21c9c59f0b420e4a45cc5db04aa)) (q (ReplayFast.packedGroup 6 0x72411b81ef07e22852362c23f0d8a1bc4134828903ca2bfa672c7c9053a1f2c3e68ce3847233860e48a1a896b0ad425a43fd88d60ff24f7c61913dd337e11c81d7053e095a66ec0290f99087610e8292851f0a3c10f4cdb88e633664a28a04953f17b454f49c18d9628a236cc4171751125e1dc89c1092e1c6449586d901da0cbc1fc49c1877201fc1fa80ed0ccd142e2958a1a87af00a4181852b0bf61d0c3b480b501920a1c1eb850a8f3f07bc55a473987de1e7c4e085ce8e3b1ce428f871c974b185c5d2470f8e721c743af870f0e1a156c29141b1835a06c413b4cd782da1dda66ac5df065614942834cd383a2083a668c5dd12ea19e23adc39b0eb615ea4b7c24d12dd316e62d893a993702e449d488181c212441fd44ef98ca326a22bc5cb09b22c3a228c4a711010f5e22b845107ae13ba667c5fb0a8619f256fc56915bd103e1e484a5081d3096502856d134a14e46124449889212ba5c8ca171721313e6278862999b21f42e8887892eb25d42fd4ca999522e32665c0bb17d1291e5c3856d068e113c5234cc98ad222a2635c57118d5307e22b8c1e90cf08dc11c88668cef0f242528676998f15a43d44cc58ad22b725e2c5eb17891a2629c8a028a93283428285490d11330e25386529983185c369473d8766127c39e4b77945e2ddc5754cbf85ae09da65ec56f0a72166265dcb1f085e130a592c479164932e611c8a848d5f14ac2fd86af052d26f64de857317b932de11a85b9150a113c6464cb594d2286a4edc9db0c69152e32886350e4a305c319854b161f0dc45874cb387760f6a4edc9db0bde305c3928486961f006c5874cb1837a07ac5714caf901211e447f4ca789f62412435c86b02fa112c2554c618732329a0b1c16318c132b636d8cab942e1d8a654c96509f1329e1cb8bab1199260e225898289df0bd42774ca5848a085402c4ca3943220b2650c56d0c65327e2a98b1d0a5a0e7a64ec5c3153a2ef20a2c147028a0f6a5cecb9d09ed2e8630984671409205e4a48817038628522afc3150abd2d0e37b825316851d6600a800d0eb12bc62d58af096bb2e843b3404180820f9c1898b5c992b02b404c8108928b1714308861319291c8605c89448cef10544b9844c8abf15bc1a345578abe155c38f43ab8cee1c841d54c9b8ade13d264cc61f0b9d2f16075894f142e2f1433e4435886a0efc1fa4c4389b2310a0a9c4d70a66297427a8153192f010c17b4c9598ca0f9a5fec06317f9324e4aa88a3126d324626c856713d5323e61e825698af18d42b88ad497b7149428f88c0809b013402585068ab315642754b0f802600745874acd856e1fb2563c0c918ad1bde29586f68a47177429145e98bd22b324dcc5f7158d0e0e1c0838300050a662f3829891af174c46b45238a462f6a17ac2f51371286e0148a1a978f236c5e34acd8a462b32191c5d10645192e2f8864a95cf00a45734c558bce31525d1c427174522662e888988cf3179c33c4c8d8c1e18d21c9c61507252b1e1408ac695cb174c572477780521dda07fc5f701fd1cbe239872e90af174442b46838be21a0a0a4c5f102911a3e2f6868e917317b445c41538bea054a40ec4e3103930e62b68c3896b70e2c5ad4c8b847a0962644c0510202022a643c0e104f928d62fb8a34990b24ec4938a50990708dc3524c818ae62b5a63fc01b00261c1a63ec6110c261dd263bc47b086d31c6034820c98d711dc3184c6988be1ae618483d881271ae40494a3d883e28f2633c2f105ea140a62ac3b90745313e2e8885e81eb012407a4c2f817e30ba07fc3cb01fe103a624c0690a62083a623c635188b185441844b7896e0f6261fc571000524b60e3892c886f185421b4c2f80be043a5e3c615056e2f1a2f1ca050bc62f7a615c44f06f9307e18483e0983b120c23787d486fb2464624437986f20df25b5c5c50c3e18745b5499193d630bc06b899097fb019c4a5485789b2215a5b8cb71175128ae28f8a2a97f314ac2854bed834e07da4e4c0c90616272450e4be381920c2c50e8b7b924e0f8250ec0c916f50a66294832b143904fe149813f05312f562358c6495b70ee41de80f282f702d456d413f82f604fa5e4c0fb08192f1e31a8c170c6611bc5dbc56906092b360f78acc967b07bc45a41d383a62cf25cac5d1066217cc29a84d716aa2262397c46b0e5d2dbe063893a96d731941f74b5f8c2a18d25adc03d06492d6632f88288ccf199c197437d86fa13c25aac1fb0a2d2cfe1c7807c967b0c2c2774b3b90860c0c41b4b3994960c0c62a4b3383ae097a590c33f0d231a443b74a798ba6035453c4b01876e0fd257fc2110371030e061823d17c52bd6266852316b52af618b8539069528262fb80fd14120462186c37b06192aae30a85d30b9d296e2ea8c1c8fb71f6c3ff47b184921ec2527c5cd0262295251dc3c1012a0fe24fdc65707f51db617d876c93d3197c4844727923224cc39349bf8cb223b24c5c45b1709221e2418c188f63221c3d8497b86561fe24afc04f0115232e2b886d2913315b429c84f6910f09fc0d982928f6307f413f474d81c6223a061cc3d018517e6024804d04fa1ec2061c0c304ad178e1c38322819b035406644ad895a10522cdc1e51569142e18182871266296c489432397be15b4191804314b912d630a8632819b0334069862286b3249c12f415389be) (ReplayFast.packedGroup 6 0x19ec31d895683b7186c328865303b6153c149829104a2260a0edc019049e260c14a417b878a2d820b2c17b11d605944858911135905960b282e300be23f43de827312c2076a139c05f11fa05ec47587bd08e211945b0826f9446281a0edc05f11fa1ef44a3417b82ca218402f88fd0f7a05ec48481510cb2242c17182eb128d05ee13787e510c205ec0ed85d116d6299a0edc17b04de1f9443080c1120621140eb8a19053a000c41385530a5a27320bdc26f00be23f43f28861018200a446c88ab0f76113c23b846708f62d84403853d14ee224415a8273120605ec3b48c410bf505ee499837d07c232cc0bd81db125909ce02f88fd0ba22fba137c861005224643b485fb02ca09bc620890284df017c47e85d105ca2e920b2c8610fca017c47e8029104e059447580c104e609bc2fd852d125e240c42281c90bae24242b68b6b134a286454e86e316ce24fc61245d7904e21843f2816511d600a413785fb125e017c47e884503920ecc06087bd02a21964155890b14321cf437188f5127e2fa4403819f14461312137c7e502ca23ac43080c10ee61da44b6826f19762422137c77312da1da413987e502ca23ac43080c1104e3254137837d15de2862139c7e502ca23ac43080c1104e00a4139890304de175c469c52d0bf61dcc3b4896d06fa273450c844f11a509ce3f2816511d6218406085d1121209cc3b9876912da32ee6488cf3100d324615684610e4d09ce0b288eb10c21744484815100be23f401487bd0bf61964497890b0e7a25845118cba82cb33c42ea8cf100be23f41398cef0a3a24bc0b28317066e1b64238846519222d82139c77312da21844888a65104e1f941398cf3904e21843de8193112228e44224cf190c224445328909104e1f943de890304de14b4677877312da097c4d980b91122064c4034cef90c232de01485fa9223209c4308029122224643b48cb718e2240a65bc827122224643b4805f11fa11cc2e98861005228144a285fb084624ba488c5d300be23f423989910fca21844888273908a201c0e48272992b17445b587e510c203043b986e512da113c533cb1913be22424b4c05f11fa299c4b44c8b99de21825b5c05f11fa0a745f7899095df113c4c846638be2198a53fc2cf1541291e14189fd8596092414949e992620ae45b3863493bf0ad42e88b5e93b7218415482ab100e24242e884369323218414e8b5f132222424d9c2390546095a0a7c52d1435017e413805f0a5a21840a788910472074450d8991853e2112488c2b90902244462841938566064c48ac2cd05d9053e48a87bd1426053a1c9c2cd011604bc1c94915922a0ad44f449158f7a197448589910c36245432f89090c6a305c5b58632922b27a4430880711d6031c30d82cf0962276c31a8c17108a23d424382a9077232dc48a49918c3616e42d889de8e0311ac56f46b38a5629a4285468d847210260eb850a829f1974485405f9206017c430830f121215b42e8814f096a201c1508890861f26cc430405f9206017c40389e9029f15b42e88c0905722d9c319414d8786106c1f5409b84720a3203cc4810ada27f202fc90310c2236445587bb19e6230c29c882708121f9405c865f031a33c4484856d0ba212d44488845047229dc53f86db0dc6197402f806504061a9c359890b170e113c0a6814f192a049c03c809b11d627ac6168c531915026e49f86a7039208e40c680b915de0c3c04d85a90e021a343304409904e218467988c30a721ef44c888eb018e197c32e8909121615b42e88a33096a21144488239147230c437188f5127e10844c28a4705fe2bb427a84db03be00fc037811f069e045c16e840917d9264667988c30a721ef4213831713d215b44c84cf3904e21840148cf311d6031c22d86e512c533ce19c88610052175449785fb0ee625b46798957108933ce43082390cbe2244484856d096933c643080290bf61dcc4b6825f19df0724422472180d21c82645c4d916c1313629c89ea988314b44134bef88ee119c5b38c0f16c1244661f8b6682cb0ecc2118abc82c703a43b986810ece285c4a7810902c605944884bed8b7a310257dc41715f51cf64b0873c974b15b4319800308ee2d9a5b5c46b0ad22d825b3c6130c222d825b1c5ef0ca1299648489b3855621124d6c659121125a630c861716c125364a689ac8ccf127c674826a892b0fdc1fa80e70ccd124e2ee8525065625a21d3c5310bbe07bc195829919aa124c28484950b5613542698c5904da08cc07683a68e4717b45d246c38baa2daa117c0ad191502162258a64804f03ac060823700521c8c396894f142e25b43408c4d04da09f412d810b0212058c1178b75004e023c036808506561b0c5f6468b805208e430484e681ef0f2c07b8410874f29d44c0868b074e19940318340824718241458059024604944d946ef80662fba35bc6ed0dde1a5435b82988ab3228c49d43bf87820efc5b18b670ab1144e136826902d603ca18cc86704ad0c4e18c83130a2533b61b8801d0026006c17b82fb07cd33ae2e286130c220fbc3fb801306492fb60ff8bec971b02e45c64ce9893e2d12673c5e10a5a256448f4cbf8a7228ca638c52d0bf52f162948c708c8b191427349df93be022c329817d0529294604781908e531ca4528496981d6285c5e28ba712d20fea4d1c9a304b92bfe2f88cbe942b))) (q (q (ReplayFast.packedGroup 6 0x3400a8045003e197c3e082b90cba1c4428e8a3302271c742c08c2881bb159c2cc4045808a003423d87c1002e005423a862302a21e62066c49317a50116022819f010e003400a80cd01ba0504089815d06ce01f206ec0dd0f82005c00680150cb21c443ca80cd0da20a9c3018045033e0d9424d830f00fa131458f805f02ba1e94090852502ae0af43564157825208fc2f0828b0a8a1bd2089c0dd0f82005c00680150cb21c443ca80cd0da20a9c094823f008a067c043837102820ec4592815d071e044c32685990a3a1e4467087988227067c2648129008a055c13082ed02260a0a06ec0450006154c0668795033e04a42f08017001a005454985710ada0dc403e87b90c26057434e80850f32188c58f81d70dee1e92066c795008a067c0ab81290bc2005c0068015019a1f0400188db16be154c31180dd0ba21e643dc81d70dee1aac3d240cd8f2a04a402a8053002e003400a86590e220b3c4ec805f0f22149c50a8798808b0acc14e819f02ae02a42588143025217841308055002e003400a86d1047e0ae43e086590e221e6449d86db0dc624644a786a70ed203343ac80dd05822bec0b287b3057e03ac02240cd8252067c0ab80a900aa005c0668c3508761ecc3d28c8514961ee453d87bc82af055c1b78367010e003400a807d02e1055e1708087001a005417587c10572000c59f815685d70b841758794861f17b42c089ee85d7005c00680150cb21c4436882a702521e6417587b90e8a1e42175c12900aa29ec02f879105cf07242938a1e85c3005c110800d0566057c03e838f07160b841b082eb0f890b86159805500a6005c00680150c361ebc16785cb0b7217043288c7713b2163427a870e808b1eac022810914a2042a028c0a9010e013c02880c7017226543c48425133509be02a8051076e0ee43d985ef082905ee0348ac082531e641378017001a0054094877312da05ec3c8412982520b842ec85fa85c31e7409485f5061e017a16ec46f06e10a8e23e837082530a8c00b800d002a09bc3ce8799005204a438887910cd6017c29385fb0ee625b40bdca390e1904a600b8015001a04a40bd42a3802e003400a8129003e2b2c151412985461e7402980510252171c309861104fe30041b882dd08ee30fa094c79d054604a400b800d002a1c444d382d30afe2adc5fa85b918d60dc2094c2e105461e74029805105ce1e2414081a104f62ab42dc812885cf0a8c17085db04de1e4400b8015001a188c3cc80c104720b9c3dc852d03a2089e11385fa85cf005c00685d1140a15b44d281df16610b86151826f0f3a005c006801505c2007c32e87110c520b4c4e7866b0f322e7c39a805f00520a043c887590a4e31e2170c2a308e6174c137879d00a601443cc823905ce09ec13a85c70c6a0a741708795140a264c3dc84090f490b9e3cc8029054611cc137879d00a601443c88795147224643b482e70b8e184c308827f06e20b7461f42e788e6174c31a8a0505ce1ee44c98ab10f490a8e137879d00aa014c00b800d002a1f043cc82390546196438882d313b2017c3c8852714360724386430f8a4e1e42137c79d010e1b74137805100a60924165827e84df1e7404386dd05961e742dd85b100a2014c04386dd0d061f1400a826f0cb21f0415a86350d321eb2137c79d010e1b7413785b100a2014c34187c518ee0bae32c87c084df1e740288053010e1b7434187c5002e003400a817b8cba007a0b2c94f0cfa1ecc467872a80bf2114430817b11d6017c484815110c2017c48482ab05d605ec47580c7100e1ef432c890b1426224411c830e80bf09bc43082eb02f623ac06388070152059402f88fd08f617444f4426f90c2240c0eb826f12120aac2ad854f10c109be43081d705d605ec47580c7100e02a402f88fd02ca068401482b908f6000c0ad855304de10a433d426f80be23f40b281a10f7a130c0be808a82f709bc484863b02f5153e6208cb485d7153c33388f502f623ac0b2805f11fa175c56882eb1185175e2a789030cce310447a817b11d6113c52f417b9206175c02f88fd08e6059421281a116da2b445b3892911ae15a40bd45d782ca017c47e842510c2075c0d0890914ca1964485896918822d945b68b610afe269c2eb46678a9e017c47e81650342107c38988eb0cce059402f88fd083e06842e9847309921b641bf843b17951c4e0b2805f11fa107c430854f1206075c0d0873d12121c4c26184c708f60ecc4038335055228f462085d68e27017c47e87bd0e2519ee37b88c28a9f153c47a867b11d6017c47e81650e7a24242e88b6b083e21843de856d096a224411c825912321da4389805f11fa05940d088610052131c1d988c312c6209a39ec05f11fa05940d088610cb2054461a890a8cf7059402f88fd083e068431d86679212196448585ef0cce2b222a7c54f11d618ec13789088c7717540b2805f11fa109466d426f82ca017c47e842503421ef432c890b16ca2db45b0891d04dd175e50f887a8a9f218417588c3104e072402f88fd0a9e28e412f889105560aa44ed890908f6201a2a7c16500be23f4371893f09f2113c56842eb867221840148827125e07244b18a5f0ee6113c4b682eb04bd0c3e02f88fd02ca0684430843b104e24bc67042eb861e2424430829d0052264400185d10aa6322c37b890285c70a0454142738ab6) (ReplayFast.packedGroup 6 0x601486db129e23fc021885110c222345218841053e1b8436b8a630de608dc0e487b5114a23440c988b5000a0b0c30481e900b20a2c10882170132059c43d87a906e630244018127125618dc4c0875115c200042b0852d041d21ee3088053058215420c9c5d3120218a44dd82a700aa1cbc6018053070a064c0db821e90c3174c30a82b5096a305c6634851846e21040e488ff0086149c0f782090d8e2464403ca3912ae223415488068247329409148458ba618d241dc2390542095a413c5d30c26302a403c8db10051f963b9896d0ed22a9c1be47c5859a0a523e0c6570bf5010e0218822899f0aa4599404391fe00a402188b1099e17ea3dec55309691ede14087b38aea0bb23d2c6e114c628a2267c043116223ec4738769050e1dcc4b687b30f6a229446887b710061e942a985690ae22c3427884ed139a1ea40168309099e02d4219892a8f6f1dcc4b680c706d621023d2c77312da1e944468cdf10811e9615c8c09000611bc3d486110c660e4e2dc839280871ecc47380290ba215b425a888d04721e9412b86e3123224fc3b487b714660ae440180c70f7a145428782ff0086263c0ef88f1035a0cd44b188be8f7b1ecc2e8856d096a22343d282390f77149c50d47b9953a1ea23dbc0150a722a5a3d9c1c910811ec62e88c0e8f5f1cac32947ab945217b213ac0f904e91e9614f884081cf039c085479d942e25445a3417385da05cc045479983fa09fa0c9c3c30546173a006c00d03251e560068914872700341c94313801a0c4a3c8c00d192d054e00681528edb00343b64789801a22723bec00d15d91d960068aba8eb3003451f44dd801a1372221c00d088504ee006813a8e7b003442842f7801a0bda17ec00d05f90bee00682fa86c700341b14735801a227a2bac00d0ae905d600681748e57003448e4723801a284a38ec00d12c11ac600686b0859b0034166408b801a022a091c2a502451c4e0e686f68e1f293c07e828100651b662e984730db10dae154836a8deb1b2c340818b00d2253408546dd8572120434e8b2700051a3614f868c8da30a7c356c2390d57072434cc53114351a4e20c840a8b4f00a439f44ad8bee295407e841f09590c3e05c82ad1275001e23080c7055a001c12e86e3124224fc3be899d0c4d001e2d385ad000d017e187805e8d1f1c8c02f4683953e017a33dccc900bd19ae4de805e8ccf27dc02f415382a6017a2f1c5e300bd140628087b08cab2d5402f464d972a017a191c32300bd18ee280883a8c472da402f45f58a02259a2f9c501138d17b6347805e8433086402f45d79836017a2c2c8b900bd0d161a2805e8b07282c02f45819332017a2bec66b00bd153e609805e8a8b140461143df87be017a29dcbf100bd14de28085848a6b2f7402f45339762017a28dcb5300bd14665e7805e8a2f2ecc02f451594ba017a288cbe500bd143e5ef805e89bf280402f44dd935e017a26bca7b00bd110e4f8805e88772c0c02f44099682017a1d0c69300bd0e16454805e86e31404497436d951a017a1b0c5010ec90d5e547805e866f283c02f40918122017a19aca3100bd0cc64d8805e85d7143c02f41f983f2017a170c33100bd0b762c1805e858315f402f42bf89be017a153c5ed00bd0a8e2f9805e84df140429d41fd8bea017a0b8c53500bd059629b805e82af14040fe41418a36017a094c51500bd044e28b805e810f144402f40558b02017a029c4dd00bd011626b805e803f140419b40178a020cd200ac53300bd003600a8017001a1c3400f87c1002e003400a86590e2201540228a7b0f72156c0298790808b017c0068015002e011439a801f0f820abc094879105ce1e62029c01f0f82005c00680150cb21c4409485e104c201540298a7b0bda160428c85370f72044c28d87a5039a132c5f9896280a308dc3a581d70709007e0a08017002a003400f87b708e6188c22780450e6a04a42f0879900a2021c2fd86e505521c32043c01f02ae1eda00fc01f0c2201140948017001a0054258865d17fe1c442e985690afe25f425a8795053a087c3cc855109b21ee4089804f83ae287a00fc017002a00340a081710c46113c027837108ce10fc00f865d0e220db4043856d02ca1ee2089c017001a005428e811282cb003400a8017008a1cd43cc81651709021e00b8015001a05040b88623087e119c00f865d0e2209bc2218087008a1a64227873502521e6411b80c7150a0a7415086330dba16e41ab404f802e0054006814102e2188c1c0838708ee007c32e8629009e1e440068015002e011439a81290bc217ec3b9896d0546305c2e8879907421ee2151c129053a2dbc3cc404f80aa013c28e834d0ca905c623582a2828305043e2865d0f6e003400a8017008a1cd43ca87990552014409485e102ae256449d41578a3a1e540ab8017001a05943dc856d134a077c27b41658a5a1e420abc00d002a005c02287350252015402985b50b6217443cc87b90552075c50f851d0a2e1c720a0c79102521e644db87b90f2a003400a8017008a31b439a40458252178400b800d002a011400f865f0cba1f043888629057205040ab805f0f3217ec3b4828702e205944db80030f2a1ee42a981d7044905c600b85690afe25f42da85b10aa21944167821e82cb11bc241837082af015402988b90bda160428d85b5191a305c16e4141802e)) (q (ReplayFast.packedGroup 6 0x1a3e23a808a8cf707fc420465787861a3c02287b48b030ecc135849905c21464189834a8a93068408c452187862dc2277c3b107ea12721cdc39b10a913b62f784c988462d12020c04100c615a431844c787ce000a262c355093a0ecc2b6858911ae16fc32741ff83fe2152261c06309830d5431a4177893a126c0bb808a87af10a40d0849a801300242a44123854a048a139c1c904e5017e02f83d6897f179c32b417b8a5205ea25ec36509dd12ee16784ec808309ac02043a38bce0e8a25cc5e714910b662908cd081130b640444489884212221d7c3af1979018e135806289630d54567442b896210aa216c4b10859068e25881a2891712c424544878962121a218c4b108610ed625883b4895712c42554001898e0002251c4c1000112862628000893f130c000449d897e000224dc4c90001065e0cb800083330664000449989320002234c4690001119e233800088cb119400041a18342000220bc4170001107e20f8000883b107400044298852000223dc4bb000111e625e800087670ecc00044778972000223ac4a1000111ce251800088e31274000442589360002211c49f00010ec61d8800087eb11c400043ed88f200021f3c47700010f3623a8000833b0674000439988f600021cbc42500010d562398000833f067c000426b884600020ffc05f116e0e6c0b2839b00be22dc0ff800106aa206c01483b3072a1c741cb826b0ae230241a087fb11aa2a04063852d0fca17ea1cbc46717422d4446a8c610a5a1f021cac2c113f10d5602f88b7073623240ff8345800211cc38e8992868317442b9843a84d7007400d80130dfd07fe26e865d11c1018e2e286110c26010202fc81b06720e6c1cb8395005214c434887d910720d042fd833d00ae018c3b3877305fe253c50b896d00be23241818c6111aa07fc000850f108107fe1cd850f073623743dc88e103fe26cc442861b0b0107fe24f841f073600a40ff826b0e6a038407e8a7d10dd09ae2e2858080bf00a42fd8767142e0bfc44d83550f4e0e641cb83d104d60004212805f07ea0fec2d683c101c20d140e881bf10450d1601485fb0ee625b412d80a9133509ae01485fb0ece285c3b9896d04d623841cd83cd0cbe23741a28511139e235416787fb03a21eea1e6c8410786106c47085d30c522ea41f6847d08d6033c06b86ff06da00740db867a84d700a43dc826b0cba0002135c5d307320e5c21286d908e6233458083e680bf0e6c46683c304d6238424f805f01fa1cd2135c65911ba06842e9847316da33645e5405f919a0f0c151849f0e6a03ec02f8ce9079a09ac385483980521a5c3b889628d2314c403483410d2217ea411cb9306211f864aa8afd0bd11eee41d888487371f84470839b0b56133441180010f7622dc01485250bf61dcc4b6865f11ba183c46a85d1194220e414e895710351eee411800110820e6c26688d50a7216ac26588991466206c0dd829d0f75210632f88dc90470e6c26688d51072208c2d5881b0a4e338232bc3a30cae2922411c83905560a7c15488dd110a1fec2e88c768fc30e6c26688d50f721744014856d1036149c25a88850bf61dcc4b68a3910711d2e154874a87370e6c40d47b98cb223721cdc0290a4e25d41cb839b0a051d4616786e88e93289419d8aea8daf006400880da8d9316c45df40898c3602220b3c61902cd02260bb80890b82194a358c6b102b50006000885c8afb01146264545966a0834032867089db1c8c0ed44df82ca0cca0a4c4df0115000600081490ea1047608e811900ae02a410386c904bd05263dc86d710ee064c0a487b90dae21dc2f8828105a62acc2be41498f721b5c43b800110821f842a280fd104623ec2ad81d70a3e133427682810e9205244b68cdf1119208e2f8842101fa103c1698c3710a2172c2dc8941149d151636b88770f72000442082ab05020b4c41181c90a4e151444688038472286a2a2c5f10492186c57f86530a8a21aa3f0c7b90dae21dc14086d710ee1ee442088bf0a4a000415587e101fa052444682391536286a3f0c8bf0a4a000415588f106562a6c01480010bf61dcc4b6876712a2286c4d982350b56223428381e515fd1ee63f086d710ee000401488411046196448082d3100624643b485fb12c622c429388bf008a1ee42be4803839200041558a3904be223405c872310051b5e36b88228af708cc2bd485180021964480857f0c2e2d8a3dacb3718c91b5e42086d711621ed236bc8410dae0af400082ab155224643b4802910a201144b188bf0cb2240437487b98bda16cc30c87b890a30004403c52714291ed601480010556256455447a989b60bf2028c2ab0ab601423a8c65912011b5e36b89a103ca08dc00088410556208c517865912021cbc3a288fa8e5f005402286828dd30a9c02a86508daf000442082ab046e1ba448c8957104518de02285ce8ac303e4377400180022172244c2e101ed083e2b68514813322842fd404388362822000c8ff0086000404c882282cf1cac661808a813311ac30988410ba6072431a8631140a0a742a988fb116232d2020c5d30e5e0102000c84111fe010c01488230002026448c876902cd064e07c808a82cf208c2fd89630a4e22c431188be8133174c51c8807111a08d415a82cb096a2d7c244872e8003210447f8043104621dc11b880711fe208c0008571198d) (ReplayFast.packedGroup 6 0xe460148864807713ec32c88ef020e0ecc2d2867b0be6128401d834788e2022a01dc49111f205c406e8c19095e15bc18a818303020d1c1c8884903760d0c432803b05561c4450c85330db632ac43f45d98766176424d45f391de17660a888648b4b05c41d9841d05c21c2c1a8831b00e116062ea8c430c1915ce1e284651069155e18b8a7313da0fd42328c188a8b1a3c1d985358cf60002286c3c305460b8434981650b0113ee29385f30bf513ce4868865099223bc2e9862909e6202c5e38c510902212444a829d170e072411c814f120d13ce01484c911de13cc48c876912c617ec463851d0a4e14b448383170ada14d2279c0b906d62122264c84910ca030427985310992231a279c0c1039200a42fd81110ed21f942d582870aa615b457b8906899303c428e85270a5a241c2b68a05197e0114227829d06b112b606389850e5a25b42e88029010214742b68a33096a0a7449a889481bb0b0406e449787ea27ac23285671831123e5fd813e88c7123c31944498bb2289c26485a4885725240a34191811e06421acc5d117ae13dc17f81bb06b20f820ffc1ff0a89048e0ff8122874f07fc1d343bf83fe0efa1d5c1ff092d009e0ff8026801307fc004436383fe155a1b0c1ff12550d7e0ff8bfc81eb07fc07a42f583fe0bd213dc1ff129506460ff8190845b07fc58a407783fe01da113c1ff08c5011e0ff8046842707fc1af41f783fe1c7a0a9c1ff0e31051e0ff8670814f07fc506406d83fe01b2002c0050c26184405387c08223030411340a7814e051c3088613000a1f042e185d1153a07dc0ff86110c2600143e0821310a614c4088885905721fbc4168797109e185442686290bb60d0c2dd85c312c61d9c3b487710de600c434b822d02a6212c10882c3002a143c32a812305fe0ca402e41538c22184c00287c10426171c2dd862903761854426811110b220b415c87ef10a614c42ed89630ee61d9c379876900620d0c116827b0f9a285c05385d10502166c0a9427b83fe1b2c3408797109e01a405d818b0216082c37a812301c2079452b884a845b18a400281bb0c2a213442985db12c61dcc365823f109608b462487cc845b214c08888590c52176c4b187730d961d9c50b8531014e00140dd85bb0b8e17441408c3302a7214c13d8a3501c20ccc0a9885a84270ae430a8111000a06ec14e821312321da44c486290bb608b41b080c70dc624fc4b183630472220a1b1c62b053a029c00281bb0c52170c50d851d0cba2f5c1d882ff131e0ba404588bd08ea12821b0c96311750c7e1d8849a845b170c2e88a9c8427095c12f823909f507de2e185d1063e084c54e81ff000a203c30a8813047206ec14e8111103e0ae43f580c704ba1b8c49f86db0de6253c40688150c560dcc05386290bfa206421e8361034a0d8c50d88110a4a0b0c45a8289045a07dc10b867486c700142dd82e505be06c20a9cbc302a50d861a181df0f2200ec1c8865d07610d0e007801903bd0c7e30986111611084e05381479596131a087c575186d029e309861109c62b72002c1ff022218a430786130c2218542fe85c30ba2176c0028797109a216457c86d309fa13dc1b982ff062a0dfc1c3831f0a3a214c32e800318120a743f7820f105a203c108884b0bf61d9c3b987690ee21bcc34089330d2e029c3e680690176043c1a1809907c2062c0c48147075616b4109828c814f0a040d080a706c2037a108c5db14c22cf2002c5c30ba2001414e86a50c26184430a8ad3053e2b5a002c6130c22170c2e884e3000a006c00e801305ee2b7427e40058b8617442b984f70a3a13f417f81110c52176c30a800514da16b411c8099111100162b981110c2a001411c8c0909f500162e885c30ae613f418f831509ee0444314860f0c26185436b82b9000a06e63fe8989123613ca002c0050cba0682002c4fb015214741c3837f0bb617f42e285c70b86029c0dc800518f506e63f880c710e5029e14080a701f203f422484a1085601cc08f40a7850216ec2e285c704f209ec08c82d10a1a12b4224842b09410016379894f000a0b0c45a80e105160a240f28121042206e405383628daf170c2e886a58ae613f41c3800289f7222406387f289e71ffc35287c68223184c30885c30ba2319427984fd02222be2279c4fb09e61e8423e80030c520ae436b47a18c22184c3d044fb8c22184c63284fa8f6f11f41f747a18da60446308861309c62b7463285c30ba213d428e8111020e01e43db46d78cba17441aa86d7072e251236bc6110c2631942e285c30ba20d541f78a590dae15cc3d0803f03bd1ede308861318ca0f4431486150b8a170c2e8856d0f4206ec3db83ef007e1b5c0ef41118c22184c63286290b8615b43d087d902221eec0d6c65d06a904460dd86110c26319427d851d0c2a16ec2e285c70ba20a74315894507de29ac088803f03be06b413d87db90ce286a3ecc6110c26319427d851d0c2a1f441fe8ce50f7513ee30986110b8617445eb84fb0ae61f0600e8c048f7715b400147b981762e3c2fd47b78c2618443ed87b715a608e41508a1a8f6f19741f347b58efa1eda131c5ab04c6141a251c47109451b162f78423083e102a1cdc5fb0d8a1dca0ffc39b03fd19ee0cc808a83ff19ec0ff87b911c201543d3c08b05aa1c7623984fe8e170b8420e834a8dff000436cc4730115))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c1e68ba90a420dfc24d43cf8cb631521c2c4e3150228a21b6c46b0c260f1446b428f8c5e18441b782a70bda0b741c2864f03060a3c0db801906da06cc2c2840709a20d541e74549872e1522396c19d072e0f3424f471f85a6269c27f861909551ae620b89788cb71244000464588e21282321c42508ce1282302c333028116be1948c868b271964431454786060202168c4c1111d09d616882748a7f19741cb44d1887e12aa06bc8ed01ae1d7a260c0e30fe512c658e86328757174c26043a1929e24da1bcc02906b2147455c433b884a127a0c8c4a1093e0ecc217410d84d60ecc24d40ad86ca0ec42508183095d023e1d884a080cb098432e829d00ca2e2c32c889280cb00341e6819f011604bc32d815a805f19743c582510f8e03ac4c487670ee6253c34087ef0eee0b1c1628191015a02f401780650fd501b630a84b1108901963f782370f8e26243b9896d04ae0a743b3894f0eee0af42a086810fea098413d828300ca04340c382ec805f1fbc12887c70cba1e2c07589890ee61a043b3894f0eee0b1c1628191142e25b43b48933005e1ffc12987eb0e8a1344402402f846e03ac2f083b90cfe030413e89a9021604240178b750676023c03643098cf61282128c7ef0fd626243b3894f04a226840f489370cb2202429f8379061226243b9896d0e6a20143bd87ed19be0e843f94309877226243b489330ece285c3c587f50cba178422783e708ce13e41ec877501920bfc29e850f100a0c0c18483aa84a31964404853f06f226243b986cb12da1d9c50b865d05861fcc12886150cf20e841f384670eea190c2b4807f0c6609942e889e304110e864c4877312da09443b482870d961d9c4a889df16be000c40285b10aa6162c2c9852d0bd20e8229fc65d0ffe1e944eb85d509c61c7a268c9890ee625b432c880906aa1cd21bcc9890ece253c11b83790c8228ba1bcc9890ed20a1c49987730d9625b43b38a17046e1e2c3fa865d0bc21cb4402877b0a5a247c5a587a50ffe0ee44e480b50a8e134429f83790d7113464a781e909a21914134453f8bc20eac4a486f70eae14fa2a3c6050a8e16ba3d2c9890ee625b44028955123e02a414e839713ae0d542e988ad0c691cb632e872d0aee275c2718b1b002a13ec3d0c3b30b311cd64ef87ed14721fca396c4e30cba17544eb871f800a0d5458d863087ef0f0407683f6891f006c00e848e8e3b2c8c3194679856a06ec4f98a808a7f14fc2bc45fd856a1f7425a8b5f0ad20ff2128c29d0fde2aa43f6419182120644085413784a21f1409b808a8a8300a453e445f8f8618a422f88650a821a7415c88ef000618cc1cc85d1120e29c402f454190ca117c2a9856d120e21240eb82b900522b9437b88ee88bf20ac463845f0c520ae44328cbf120e2124014869d15260e641b783670a5a17ec3b9896d19be17f444a451985722a4a275c3b309d513ce31084f3105513ae0ce84290935117e415845f10ca21245c3890703ae13ac44a8239053e053a275c45f10ca00a45c38907056e10dc00185b90aa615c42968c190bf614643b980a912da0e7a22fc46f110d11562a0853f0d2505b61958a3b0195020e19584cd06061d9c3b48771142e2544143869718aa09f433c850300ba05b411880830eb50d4e1d98352838b15742aa81c4852f14ac18184eb052e13c45a485a909a200ac05983d90ce6115422f81f68e3324cc14383d907c20eec1de80c507aa07160e283608e2324cc1438b56805b00bc016825e8deb13641ac46b18a4e14b435889068daf174c1aa86308d6318a42e88b87002a19ac1aa8467064630641d98394830b154c477818511da18a435888590dae222414f883c8daf0a7431985b10975061642c88ef0c420614358c85903a221cc352c7a512a91a4e29284b906562d7233ac4f506fe166216cc41d05b10a4e16682928ce3022c16f871c8a6b119c1f38304891b066423a800085b30ecc2118534824f07bc16c4125824a049c1b04387870e123216dc2db08e6194a32ac499093918ae0028a048c1b15c45db45fd856a15a454986330726121a1f8c1ef0a4e177445d83f111d2258c3b986cb0412073441e45f381f610321f8c3f10ba22164476880710790fc61f8885889a707bc5e243f183de149c41e81c907e2072411b8257147224e4154888911da2f1c3ff418591da21c415687230ffd002e4a78a4304722544379847309fe15dc02a81ef04da141407084d3030a002c090809a8bb317bc21186528b4b12c431a45198c3e04d435844fb800a17442f14497808a0b0462189ed0ace18742a88343035e1e420cbc1970852125a251c03b0fd2197c2f985a50a4e14c418a88c6892f03f4170868f08190cde02285d5062e15cc19b8a9d13da1f0218ac42903420c521b4c28103421c3c2ba836884e713ec139439187860e42139ca2704e6258c46344418d1e127a1c8c4770e6a03ee07d808a84e7197c01d87e90c420ecc21481a10936113c4248315120e14b443288e304e50c561d9849b02ca011424b85d911dd065e0b284290766146415182e10e16146c1a88315003a257c2208197094500ee32f803b0cb219ec1c884fb0bf6258c28e852d118e241c13583b3008a125c24d403b8cb200ec2f9c9070a5a16961c885fa8a670ecc0b2841d05c219ec385849b06a21c54193403b8cbe196401d88c712c6) (ReplayFast.packedGroup 6 0x201c56b400b942e1c8c4188603014e20f432f8835106e067c01a882f046e17844198793101a04543a289631436210c3b9802b0baa25b408487cb045e002a084c83d079a02a40a18035105e17844198793020e1cb40a680cb09220fdc41f40a78c4200d441785e110661e4c08480a9105a08dc06080c7019202d43e587ed014e197c32c8151033a2124391815b00fe13ac4188121106e180c4068963022a1d9c50d86f3037e0a2c15e800b8016022a03fc10500fd029e406829d0212082c22783d308ba1164229882d006a20bc3a28109018e1fb406087cb016a032411b88330f2608643b980a712da323c0b94219806a20bc2f0896309d620da053c8430f9600d441782370bc220cc3c987670ee6253c273896d014e095c0df86650d36196427588490e5e135c0f2833307e6144a105c29d105a042406387ed0cb2212432f82b31062180c10580550ce1082e4198035105e20b43c985e1046e042406387ed01821f2c32f815109d620dc3a280b503de149c2fd8a1b0ece1da40df8c3d129e24cc3bc8ac70ea624dc2a0869b0c4e05ac56d851308aa158c1bd83d882e717fc3008152804b0094015820a82e3090c639411b88462122041c0830971042601a882f0bc2203432f8659109204243f681150bf61da4648882c822b147429685310a4e210c41b82a700aa0ecc1d780dd02ce2b5a084c82d0cb2212439188310cbe00d4417880d0bc2339c3bf815110861b6c48c894f0ed217ec4b18527106e1cbc2c184eb03ca20fc3e580eb0a8101fe391883080f31784293897500c717842938970806b01e403f88490cb2211c01a881d000a2a6201ac07f109219644238063006a20b414087cb018200a44068843138a234a03fc063006a20b414087cb0182203403f87730ed225b40848843138a14b44e6825f06fa154c31287e5108d042603f877312da17c403c8063006a20b414087cb018212ec41882391632096c08281bb13e501fe169882d005220342fd89630a5a149c41b884304321ba402a8619075e2b5a03cc2e5006b15d401a88370eca06ec0b9829d061a20c4416881b100500d61a9858f00fe1f2c3b280790c960d4c2f881b103be00fc01a811b022a0654084411b8c961d942f881b100fe1f2c03c835301f2042638f863700a901fe416807f00f220fc1a980630cbe211c32e88490f12279414e82b9046a30c43f6407f820e01e441f83530eca06ec07080a3105a018c060865f108e01fc12d825f04720a74418861503c501fe36d86e3142e1a9c03f84b3021101e632583530eca17dc4b781b10e1a1e4401f803502361f2c03c867f04f20b840f081710cbe0d3c42383ff000a18ba33fc7650c9617dc4b781b10e1a00fc01a811b0f9601e43c883530b9616e40f081710cbe207427a411b8842046a03cc5dd101a149c2fd877312da192c1a987650376018c41681e11432197c14e8847000a01e2325c35305a6163e32e884886a715d42c7841d06a621242ec8c890c950d4e3db87650b1e17dc0d8896f0e1a00d43c8841d0376211414e82b5105a20c4401851d06a5163e41187cb0eca06ec031883f0bbe0ee442a876910a20a742ba882d018228642fd830d0b1e1b6c3718831057624fc65c867f089e218434584e510d718ac421486190a215d4186858f0576212442ec6d90cc5215641187cb0eca06ec428891900c60a7465148518aea211633d82ec9047068441187b2907306843d948238852068414e8765037615d418688311046200c4164823901a1d9403183d10a4e110c045824d01f2163c4f381188ecb15d43b2481b8a6220323b2c063105a05cc2c787ed018e1d922c7c82d00c60ae442381510cb2197c424819f0ce2022c2c7847309411d96416802902e60a7418688310472096448c8769057617ec40689630a5a149c41b8843008a2262186c249056a211c32c88490be2279430d86530302022a0b9c0790b8e16ec0b9827880f31d9417688490cba19ea031c82d107a20e4423830d109201e4031853f8ba618ac29c831708fa11ac4f68ad680c7203441e830d109220e4423807910862a04296865d0ba60d5426180630c620a742a98cb480f300a441b880d0a7e0a043e589630ee625b434080791502206c34e87ed0172293464f86d680f300a44b187730d0225b40028079104629343f6453f906e2034014808b0a7e1f2c4b1877312da1b2c6248a811083001432e88228a7f065429f856090730c345574835833e0f3408648238ba60d5434e86350c62277c3f6829d080e20c453b83c504721f2c12c83971769206e308861315ae16ec2e185c50b8e2aac41882390b6620ec12d87ed01521fdc604454b8ba60ad42a547a58ba60ad460b430d907a0c3442387a50fb22b5c32f880787ea0ec43fdc6d906111f6630b8bf68f4b20f418688470be20b4c30c86530cbe1092186c2d30c7a183c2e985110f4a269c14e82b50afe20c4186823910861f646168553004620323ecc5d315be2b5c23e86308f8b17441cc89ba8a07105c5d441f58a06141c11881f48f6f1964423430d909215b46298c2d15ad00b612b8be1152208ec11e802d06190c4e2e286110c260c4c3db8ad68f87183c3d2cc8d0e031c04319473586aa09ac36b86c115bd196e1d9849c8c6f0a040ab8275011518be2e886368b0b07bc2a0456b800a0ae4319863508de101e2b58c8086ff)) (q (ReplayFast.packedGroup 6 0x5b4423411f8fda20b4005829d055a211c3808b5e822b05b43f6400b822a002c3db411b891a022a005c035105e20b40d48035105e20b4005883d1086046c09087728237210c2e88115006a20bc416800b107a17842fd851d0c5619742b5844f07ce119c58e87ed15ae031c37a4115806a20bc4168237001620f42f08849022a20fc1dc80a7108e046c3f680c716de2a1448c844f0ed217ec015886a8237002c41e80a7108e20b401a882f0142046a08ac849001620f408a884701e2047a090c96d0ba215ac5b787ec823f045442381a7101a00d4417882d001620f42f08745108617442b587ed08b6031c37285fb0a4e137208ac00b014e20f2040c4e3006a20bc2f08837167614ac04041098486001431940958852068408f400b801620b202ec61100b90196225817d0955018633d86d9093d002e0058061109201944218035035220ba032c5d5062e14fc423865f04d60c3429c89ed02420ecc56b8abd0ade007c2be402b8a3e1372005c0611092002c0d688470e560422005c035105e178441b85250bf61dcc4b6893b035a211c0308849005601940058c3b0f9500ae0308849006a20bc11b88370a4a286c2f085fb0ee625b449d802b01521dc434b8767142e06b44238163043202541fa84650fda2b5c05c80b10a7a13b42bf87cb107e068419581dd0c2e0bfc364811483bb0cf419f83a500ae00044408116822b00d441785e10a4a17ec3b482870ece253c4198793022a193c328866109220af435e84bf126e07742d483be82c7058c0d6c83700c2212401a882f046e17844e7860f0fda206c2fd87670ee61dc44a78a1712a225b434b893b01721f2c032846b06aa11f456b81ad002e15fc147883f0bde106c4bc848516c50a3e01a882f10661e4c1d3880c835b11ac23e8ad70ba60a3c3e140618cb2211c03081ad103620da0d6c65d0689027e33d810c80c301840d6877312da027a0d6c035145a20ba04fc659108e174c01a882f127602a4189865d0e69018632c8847035a00d441788370bc217ec3b9896d063a196442385d300ca017403087cb0c2220c404f8634863b19644208846824310641d9842309da13bc090849c861b09ac2b94243880e119c3dd41878a3e2f344cb4173830e03540b98065115a20dc0dac69d108e197c41a4187884e20dc032817389020f340b1c65f108d04ee42180db99ce2032052c82d01aa20f4054880d014a210c05380a1108d029601a8ce7105d02862e8856a80bb00d441780650f96178402e884315621dcc4b685d3014220c404f8c468143017441680618ba600d441780650f9617844218ab10ee625b43b3894f067229dc3f68061139e2122030c035105e08fc161865d0cfa20fc20b837e80bb018402e85d5006a20bc03287cb067217844db88470cbe140c41f833309ae2924249876680bb319402e806180c2212204fc29d105a326c56640618cb218ac423405d878a0c8417f85d5006a20bc03287cb0c32029405483e300ba01842e780a10e7a20c441680db08a2040c207883f01d6273c423810518b6061c32f833a80c30f1401a882f00ca1f2c19c85e1008a136c00b870d175e027c41f849101d60cac4fd8a4880bb00d441785e110661e4c15385ef0a4a20fc075832b0e6607c40f9813b0ece1dcc3b88163142e1a0434b83f9021601741e080610855029619085d50d8206d405282a7027608643b3413b806a20bc2f08a48814b00d441780650f9617543608417107e18641e28425089a17840b9870d027602944188739047e090c022894f0ece29220b9c5d5006a20bc03287cb0bc2136c39c82350486253c0b94243806a20bc33e82bd0ca506d630c83c50642175401a8065067210c425285ef089a19dc00b8657014a1c340da872e841716e45c44065867201942e9862b04160a743e188490cba0e5c1b68adf0005082e4168065006a20bc315811b8352210a032c035105e046c421882d00ca06a63a2880c80cb211c01a8065105d046e08d882c829b124425f411b8236211a032c2ad00fe04143f680651091046e08d883f06720ccc0a681a909ae2aba0d4c5d5023620fc25c8767142e046c41f865f072e06841f5849f076e12441d1414d806a20bc05480d50fda0ab449d89190cb21da442484b909ad046e1e1841b023617541ee8ba9078e0c74386862b108e19640d4852f1091046e421852b08360ce408d85210b66053442381a98cbe196442481a78e56176208dc339108614ac0a688470836197c1d8865f0cb2046c24e414d88360f0c01a882f0bc2174c53c814d175214843f680a9071220b42fd877312da24ec14e82a1188a18e20b6c2ad105904862328ad680ff1884156807f0fd904560df880c812b00ac4a78143006a20bc053883d10661e4c1e6820b106a20dc00b8121057a26843bb81a701c2025408a80cb092620fa090c02b12a202a441e821902da22b40d381a90bb204820b6ca17015220f401a882f0bc220cc3c98219115a176441f849302d9086601a882f082e0e5c41f84930f95082e054883d054e082c15e86e90b86171c2d985c50e722a02105c035105e26840f2872f1501002e01a882f014e20f42f0865f106a20dc00581738ece258c406400b814e20f432f8835106e00d4417894f12a21cac005810903e2135400b854101c20454090ccd5107d04562f786b88213197c37485ed0c32) (ReplayFast.packedGroup 6 0x8060f281ef0a6214b41208659045906e608381e503de14b412085310402147419885bd054622f4479885b046e0cdc47b82530c5615b415c8623053a113c47281b906b10cde01d877312da24e4005433183ca07bc298852d048208b432c85310a5a0904116851d0662145c19b833d918a0cee2e8862b0a1e2f540e34337866a23dc2e8862b041e0d043e0865d08cd0cc62968a4111e61974190c50d0a65094e5198252863b03ac085431387660f5a15fc67b068e1282152c04506ce037428b83b30b622e72147c51705820a8c199812884f709ac19b4255803a004c00d82f884a7231419a88f684870aa461842418a62147439788c111e60b8402a8128845b23e44838335118d08765c680b913c1086611c82a11861084610883e7195d084659483990ee907e61d986fe83bb06840004059847e0b0c02c404186aa174c1e183b30caa01020e3c0050bc506d63758648835b1794163822d04f609020d4c66f1099069e2b488ca832b11f45444173839a203a0b6c19503021bba0b4c953001505761d981650e15051e3f78cdf001504fe53b874c827702e426740ef929203bc0a3412b882e25aa092c55d0aaa24cc295830316261c62090c527042103c61528609127a329409240a78052258a02ec2bf03f207f4204860480570ae4053803501e2273c463865d033e0eac46d805d0b8a184430980d901a200ac383411f8cba1fa2078c0f1014d0456291880e81e3048432e8ae4814f00d445d82b9197e002c62e8859005217ec15c88bb197e23a442c877312da337c4448393178d00d6005803510b2207c01489630ee625b451c888907262f1c3688888814b18443d84035857200d204dc23906ba085c305809b051205a40954035806a174c2408ad881430b0c1cd407f853e286a02ec5d309021eec0018ceb0d3900d601a800b00ba1b72036c615000a223a02ec9cf00ba1a344ee406192321da465b405d8ba62f1a01ac00b0ba612040a1819f07561eec03685c50c22184c0158ad3003a006c009876d13ea1a34608402b8902000c2e983830fee0e3c25080d1010a0572005c00b053a00ac41b806100fe02841cc8035107a01741d5403580fe0184050839900160a74001855301e2210c053802b106e00d441785e1014a20b2050c82d00fe0184050883d139e163a050c0a7018201fc030802b106e002c14e8035105e17840508843156202943b48553126630340014109960a0d82053c7cb005601fc0308173107a20b441b800b053a00d441785e10142210c59d852b0bf61da449980a70aa6000c227891304a62fe2053c52b0bf61da4143893316850296558876912660304357407f908e002c416807f155d020630e824f04390186416802b023e20f405388470fda031c00582a11062018404088430ba2185414e84b080c3029c4238035105e03c409d402b8056211c32f802b108e042455780a5107a09ac03041098056211c052883d00160f3408a40a5827e00ae052883f105a05b441e802b0cba04240d4810900561974078816d107a20b41d981a707ae1f2a0d3c035105e178411b8a8102210426015865d01e2210c296880c81e3002c14e81088057002c14e8849034e03c401588430213174408440f1834e029441f816d107a00d4417882d0bc217ec3b380f10353113c1cc8b850fd903c650b894f034e21240b6883d01e200d4417882d046e029441f800b053a18d42d88ac50f9610a403041a7909205b441e80f1014a20fc416800b053a069c2db85d1108600ac4c587ed0352000c56f8451011506a60b6883d006a20bc41680a5107e21240d385d1108600ac4c587ed0bc217ec07887730d96002c14e844f090618b42378a5f15ae094c0d48a29101906a62f682dd05aa134423141a7909205b441e80f1105a002c14e897d0c6a305c0d3846f15bd069e005829d0fda121c1508445087e20c416787ad0ca505b6416800b053a174c090865d1092183c4be89cf0c6a305c3f6846b05422b5c53f88308243174c26140a5905a029420e800b053a04843f682a11062197442485ef02c70b3c0ed4121814a106441e84210f96107409080a7108e197442485ef0c521eba090c0a7108e1004201812106ca058a090c0a7108e02844218035105e08dc2f088330f260484227846f15ae14f40b6851d0a3e199a0b6cbe3018217ec0888769038e24cc65980af183e0d82090c0a7108e002c14e8003024212942c74121814e2b7c42340a5824220f4052813f814e211a06dc6150b9a0f241e589d3027d029605287ed024220f4005829d006a20bc65f8843105a031c06d40a580160a7401a882f02da02942378635000616e40d382bd0a9a20c416188490b162d8a0d3c82d035203840d3880c83530294050800b053a11bc421882d02da18d42d883c9006a20bc11b8331082220341948b76814b02943e58035105e02844218121105a20f406080da814b20b407d819b006a20bc050884300160a742f0880d150202942968931022e2b5c037807d02be0e6432e85fb10921dcc39586cb0f55069e05088430a5a00d441782370bc219a20b6c6110c262b5c0b1cadf18110486005829d023e048462885d30c22184c0b141218016047c0828831024216cc30f861d02c7095456b4121836a047e3f6800b023e20c4150882c823f1fb40908163023d048600585d30241058e00586150243))) (q (q (ReplayFast.packedGroup 6 0x23940b4829d033223cc31587c5089e0f9c233880108fe1364120885a83330a743f0885a82d3154c2b6816911e5018e1cb86d7098a15a42b8842508fd012629381ef04020824024800b053a07241a9404983321d9c4a880630b561dcc4b681a306a6197c0cc876712a217a46278863068206643b3895100c616a4265894f0a4e07bc4ae80e1009217842f48c670ee21a5c3b48933142e022415a884d1646048443280050c62113c1ae81bb09fa0bfc1ec8859062e0f944298331074e216a1aec1ef0a4e178455a43538cbe06643b389510bd2313c1a08863000a1c721a7c65f12090d060cc876712a217a442f820103de149c4e282088663106c1e185ef12f2296c00b431d93560f6c05d87ee84fb08040f78527040700142e8856d0c5614e41d9859907ce119c34285bd08ad080629385e113fd022604485270bc217ec0f785270bc21d9c3b9894f12a21b2c072895d18ce018c284804901d613545e28b1116fd068e4ab800a811302243f387cd02e3149c50a800a823f0aac0054025804a05c406540898a4e178453087cd03321dcc4b6876712a217a43f182010fa208dc51782bd02920984141811f056a17440a480a505da09f404481a2840328e400541998bc229120a7c17117050246048814f0fc61f24296831d0332052419887c90a5a1f7466e82010fd21f642fd87cd0ed20a1c112855300061f9460e86d4840319740a4414f8f9a02443ee856d0ba2001431982b90f8e031c25a87d104720a740a4814f05fe2e044c2414f8ba215b425a87d1000a18cc28787c90a4e3392048c09104021f8c18b8539029d08063e4852d0402080c2e983d10bfa1f44672800284071f240a4855304060a7415a87cd0fa208e401183318cba13743f442038402174c62b420187fa052432e87d90fd102463eb81490122047a0ccc2b5069d053e2e9862b13da0ff207fc499079203fc226849f033204f20a4c1490f9a080415a87d104720a74005862b0fc6075c0a787c8840305243e680290016000c3dd85530ae21f8c56a81d707561f7410083b30dee1f5a100c149000615c454982bf0fa905263e6820306aa1f741cc87c704021ff40a483950a3a00540b287e30d462a943eb414987321f1c1aa87dd0406113c3e48527170a1f7c198832f02910cc61aa87dd07321f1c22787c90a4e2e143ef82030ba21f8c3518b390fae0cbe20e811a84070ecc3eb83550fba0e643e3844f01061fa42ed81490ba21f343f187fd060614ac4c383e0829308042b483e715aa18cc25a87d1029208042b484b50fa20f9c56a86330fae0d5427d87e30a5633920a4c7d70a4a3392041c7870c7a183c101832f07ce0d5410087dd0ad213b450181490fbe17d41d984770fae2d142de85b1173a149404187e2865f0cbc2b885690faa109418485710ad21f5421285890e5613fa197c60f140a1f8c0a4851f0bba1f3400186d70c7a0cba101c60f0c7a14741988a05040615a454984ed0dae1f7c2ef832f0f99080e19882030b622a2c4dd87d50b22109418442038c1e0cc41a0864f0b0e080c4dd43418c1e0cc421287d50ae2000c2c68716865f0a743ee86a314360cbc11c87e50fa2031c15b87c68663147422783990f8e0d543ee820109da1f7c5c287cc865f0cc43eb832f0a3a17ea198c9630f910cbe3f483b30bae280c2fd851f0fc62e1c100c467065d02461a087e70c1e0cc429283390be20b4c33187d9134e15dc42e80910faa111c25287250fbe10c44db832b11ae1f343f1800b04021f74266830303ae1d02048c571012230243e387cd0ffa1f7442e860f0662149466e83530ba2151c3f143538ae2149460b84b5069f33943e843418be2197c16987d90db2194c30c87d507620c241fa87dd067b05443e6433180aa0cc43f38c750cbe1b6219dc015066f15bc33a433180aa183c4d3432f87ce1f5218ec6a30f9909f660e843683b70ad42e9897d0c2a174c16787a503b62a845af85c108d6123a13dc8f310b621d43a28820840716cc2d887ae8403177451541b987660772048c5d308fa26ea025c1ef0a3a080c2968091009629040dc89070cba0ecc33d8201045a094e32c8904845b0f9c1ca846713e9080632e83b30626043425087e318ba12443b187370d020c7462f885e837314740f781e50d06170c0a4404b8372197c32c81ef0a3a080413d804503ca1a0c0dc80910a62178410181e900960984459831504e623bc3f487670ee603ac50b868104fa0c741978bc10e0908060f7804503ca147434181b90a62196446341b983de02441f985310a3a07940dc88c5066604a4160833a837306e40f7804503ca1474341809104060804486865d04f60ecc47680dd0cf608b4227825301762024152c4690421094e27c8965063908b6476810707e6064424887630e6e1a04595831c840307bc02281e50a3a1a0c2878201062e132447741b983de01140f2851d0d0602440dc850f05fe0c5c10088ef0d62117c40584ad10c90806287831b062e18ac1a0856d0ba2083c32e82a508ce00740ef41b98bc21f9c486865d04f6218c1d980dd11da10a433d83130002113c248843f1652084438a80c706522e62048c5310a3a07bc0f281b90122080411688bd11ee188c472856d008a28cc315829d089e0ae442d88010483031c1bc422d85460cd428b833c812314b428e8a410fc623cc21080fb0121) (ReplayFast.packedGroup 6 0x3cc4048659101626243b9896d035a1fc42f887ef001628e40b187f2835b098408fc0f3101226243b9896d0fde002c0e5811f12ad009607988090cb2202c32f802f0ffe26243b986cb12da1d9c4a787f50f1613642b387d909da31343f8844910020ccc3fc84d70a4a03343f587ef023e06fc01240f3805e1ffc2ea84e313121dcc4b6800b163612d43f781d30fe5036e1668844811b12f43ba4025927607bc012407f886a089c1bb86a8805f1fac3f781ff13121dcc4b6802f101226cc3f9811f04ae00bc404823714421fc2017c07f02f218544c4877312da00bc3f881fd04921fbc15a89fd0fd61ed44e987c70c5e0304402877b0fca14b4044c553073d00be3f7807f048a071c128880b005e20040bc82b501b61fac29685e113121da414387730d961aec4b687670f02253c30a82850c421fd43c5823712aa247c50e81d1018202d43e38089057a0b1416380f30a8206b40f489490d9e1be41588b4f0436334c1af808d0ff208a417084890842154c2058983040103ce0e88265041102264d0877703d207b44a4866d0df21d5c34f82b101e62d3c04485790c92168c3038af704cf15741b0425180fe05e430a8750805f01fc0bc8615005e1d444054245854e0a8c405802f1001071e402821304c201fc405802f100219342e883d1038d084e005807f054e1fac4c4877312da05e43f78aa9053a058a0bcc00b0fe605e43f741bf837e08ec50d41c18be20b6a03fc7ef00fe20244c4877312da07043f9800b055628843f88aa90fd5074e51c87ea80ff1fbc03f87f30383002c0bcc29f13121dcc4b68a370fd501fe03f85d109c62c6c25a407f8fde01fc40287eb0ef6070415a89890ed20a1c1128553096a185410085b10ee61b2c3f5808b02f228a428087f0838326243b3894f057a0b2c49b87f080ff1fac3f988050a3e002c40282510fde08e403f4009899a1da414381d312661d9c4a8876f169a2c2c586824503d607041dd8a5306f62b8c004856504261d52128c1d10fdd080e2dc88a6807700ec279897e807713cc4868203120e20ac296803b0ee61da44b6828710ca0bcc0e88a910ab6002a101c2031055090605c80e786d6002a055c0ab01cd080e10188ef03e2231c279890d00761dcc3658865001607246244233995a320a101c4f3121a2194060823305e6080c415423392321da4251882a84630aa4005420384be07fe0e4800a83f325b4143802c83e309ac1d985d50a720c5c55e830d03e227b460c801f0ade10ea0f8c5d50aad073e22f890c839708dc43386e7007106d60e4818d05521c82003c55b000d05b60d0808b0b2e05b400041a98342068e2b0808a830b07c40f58810804721644398237030a008a0ccc529173505c62f08cce82df0ef405983da817f0c2c05f8a5282d30c0c39441538de603c2074c933050e0f6c2d48af681cb17840f785270bf61d9c4a787730d96254450b804909a62ad40f780e5039606f4332870501d23164133850701d60cb2074c1bd03de03940e586650466054c13680e903fd054e11986fb0e0a16ac11f8507065a1d8c323816f059101f60148c78807b0fa401e838b00f9025e12b81c303aa096430182890516085c11180970c4e032c40b845308ba054a08bc23104662682044c16f19ad01e63b986cb0709018e41089b9102500de1cb83cd01aa126c1f48117069200dc039404980f2149c2f08a6102d2217c04480490342018c20f817110ca196459e8863189e213459180050e7505c6211849f00020e040b882bd059e06a20b8c5ef0bb21c9466041698bc2149c0f781710dda1a54284832901120124031841f02d217ca0b8c089009208dc031841f03de178413680e1011611d40dc8017081905a603180490d1d053e11b814f037e095a031c089009206840b4806303de149c2f081a3085219640fc886482d305c4031414f846e095c49d81cf029d018e00f8049011207bc29385e100c623dc4318331118a10a41d98199120a2af40b488ec833317a40e889c10e9d05a61dc83310bf623143b4842907660c4c29c8933089e12da031c1ef0bc2018c0cc81b5040622d41208169117a222c25a86790ba2174c4798b3911c909062938331110619e455a42038a4e178453041b580920ecc04484290c7a06d40b481a1062600041aa83e70732119c25788e5100211fc0c1817d018e1844100888b167a0a842ac41b580920ecc04484290c7a149c2f081a10626000422783550732119c24884af04a2060c0be8b850a6a1834308820111122cf416186090369080615a89c2833301e40f785270bc2217c0cc81a390b60cc44294199809209f2031c06311f201240f785270bc20cc44638079120e0804101406380c60664005856d0aa6012404481ef0a4e17841988953118233142148467084a196a0ccc0490c5207bc29385e10dae01e40cc862b0f8a068c1208535066222ec1d9868886630cac5e884b884830124315844f03de149c2f08b85040217ec101876712f62eea0d1c04903de149c2f082010bf6080c3b389510a120cac429419980921b5c04481ef0a4e178447485fb0ece2544284832b1182217c2f085fb0ee625b40cc800309d60a745b788048333113c1cc8b85100901e6266807880c70124314808900c623940b481990c66000c2e8885b073223cc40085e9018e1d3c4b6891e83330224024862900c6)) (q (ReplayFast.packedGroup 6 0x942b486110dae2094407881f00161e8c07887b500b20522078c9d1102100ae1cc8518803b0ecc0b2839480270074009802b01e20b940014153817610f2078c3e70da500ae005801d0c4200ac14e82a90422000a015c0f103920074041800d0bb6054c015805902c6052202cc5fb01821f92015c02b00b218ac00182b505a1058e0098281003a020c00685db0bf6286c3f280c70395054e67180f080b30d5429a401381e20074041800d0bb6004c1b983e7098e3024545862b03a60a7415a802502a605240b181490c560ad414e81d30016217c42682df010600342ed85fb0ee61b2c0e68b2f00b230cc13b415387ce18ac0058a8b07620dcc041800d0bb60684189831f0942107c1cb84af015a060461b827b01f6217c4278797109a214c42c884b0e260c0c1dc823f0586155404c85fb018a054c3b340fb938a1f6a009c0f1003a004c315800b000627d414e82b5039a2b4c40186d28027073c0d083550732004c00d80df03b6107c07d8118839f0d5429a86210422113c041800d0bb6052436981c7001503c60e7880e80b31e5c42785db109617ec161823f0ece1bcc02c821701e1074e2dc85c70c61073e58483e70c56007426382b5053a002c40987a3100507062ed814902c7256409f40cd853a0ae40b1893a803b020c00685db003a05242b88add0016154c58481cd14d2069c0668a1a803b15c436985710382183400e801300360bdc17c8add0016154c041800d0bb6075c37b8bd918fe0ecc0b28429069507061aa83970ba633b2041c6d901050336088803a8107020c184872b03d1020e066800b0ae2073c2338add003a004c00d82fd05f2070404181d30a3a147c1ab41d388ce0074009801b0b4e0d5429a86210422113c36981c781760aa455c41c1839e03342b884670026007400d82f905f62b741aa86c5161214b40ed40cd839e183c31086d7019a0ec41d982010e56113c23b8467042214d428885d903a613a2066c0cd0342183c36b81cf0c42190c3fd844f07ce084429a801d0026006c36985a705f60bf417c80c70d8a071c27c893316121da42fd85270a9d033604180cd03821fea03ec07d1025070604180cd0cf6190c0e081cf07ce2c22066c60f039e0ec41d9872b0a221764100847708ce071c3318c7f019a2bca100c72b0415070630786d7039e070410083b10e5614442ec837103b6082e36c81e883b718842278467042214d40ed81c684030704041860f0dae073c310867b0c8608041f382110a6a1b4c63f80bb014e07fc3f242018612126c211842e83830ecc2eb867b0c86073c307872b011611cc0e0830905060f9c42286d315e60a740f8c2e7001507b628f8bd883d3183c32984ff0b6216244dd41db970a1b4a0e9c1c7003a004c00d8525170a1cfa0e7c57f0f4d008e011881e838f119c1f3847e837f050c15241ad90c62eb441441a58cba12ec006419d8cb200320b4c029162d04961e1841914b5018e0928296800f001c414878f102a0aa4063814303ae0f44271802900c61f243598a19196a206436d86e30a3a147c50b893f09ba003432e867b076614cc1ca88210772263c27c830b09ca113c34584a10982124415a8615092a1e540d28221148d018e00388290552031c0a181d700c6097401e86e1001a250c11284dc80c708e411b84c110220ad43da400783ae001a01ec2a903ae097401e86e3127e018c32e842906260da422784f91041018e12e86e3127e0f442718a1b0a3e19741898533089e13e413d403d83ae0aa440c852b007a067440885ab047205a4031419d860609744d186e30b5224fc5f34147805231c2079c0c7099d03560ce8024809f126c610800080870354012400d80162194021890d001a0aa422f8024801b0034021890d1056117c0a38024801b219441581c9143e0032021c82b001a2194130827305e61dcc4b68aa9001500f6295804e80770aa40158024806f0f34012400d905621fc00580f3004a003432f81ce801b003401d87e8801b03cc012819f0502003447780d5079a00dc1cb872d041600f402180f9095e112c0ac400d81e621940d688df001906b61408025057220e2006c28101e6009443281ad118e00343568894835b2434432815109d503ce0a1803b0fd206fc07988ef035a14c435885270a5a231c4868315120d03ce3da8281072e071c48682bb094609243b481a9050e07c40798442838f0e5c1408355062606a20dfc86500761fa43da82a90392197c4868147056a200c44a41ad90ca00a40bcc0c702cf25641b54163817200920a3c8650a4e14b429886b1120e231c2b6850f0afa0bfc25688ee823f067c01240f395ea241a046c0e3109900be07181d110750096046880b004a19640174025804a1fcc046880b056a275a017c809005e1ffc2e980f30c6618d42b4846c81e7202401787ff0c2231f42368c3e811b05e401787ff059e186c10987f10be209242a5808c804b009440289890ee625b40a3408d9012197c3f58025100a26243b48287011a2024005808b15ea1cac239805509fd02360468025100a26243b9896d005e1ffc2e9860f0016076c2d281cd053a0c643f7408d85a6009440289890ed20a1c005808b0fd611cc33184ff10122bd402a4025805e1ffc2ea80f31012197c32c880b004a058c08f82d30be2022c172847302ce1d645f6808c823f047c3f541638fd6) (ReplayFast.packedGroup 6 0x13e2038c3b305c210740cb807106a102760038252813311bc0124083837e009203ec2491931011e298803d800e2312015c77303f21da2004c5d507ea2842003c0090c26119c00382b5059a18d410181390115001e33d800908ce184c04c86350b6216d40018553013a011c199802b000e10bc01e802501060034315849b0b22162403e80868133011c003802b0012119c04582e908e20642023c0990b2a011a03ec5db17b617ec0e0876910be21643b08852808f02641d2800908ce0f243098499089a027401e8025010600342ed8007029200ac005862b0c62000c0e985b1053a0ad4023832900fa03fc2ba840505ca09e203ec07d18c629043d18867104a142c40c407d80e617ec3b9877112da1a5c09f807d10be2afc4294047882a011c4b9409d876602660048467057d01f642c8873007624ea039c0bb01722162020c959143100f615c819f0079001e0d08007057200f2003c007004900f600484670006022c2ca8644800f0024233808300e6107c04e83130056002c3158433001a001c42f885910a6010415a880f000607342a986f6800f002423383130056002c3158083001a0aa403e81d7000e038c11c8a1b148214ac45d80c70079001e0eb82a9056a000c2a98cb518ba2904003407d8012119c00582a90c260c4c3158621118201f444782b50c6a1ed44128ccd046e1aaa03ec2a904721aac41240738012119c0d08063868e127a020c84f0f2e217c42c884d10b6214c30483b9060614ac2fd80990ed203140598933050e2d343398c69052e15540fb402b8012119c315802b06260e5c1b6402b8056174c00484670c560d9420b80410a4100ae00484670c56184c041800d0bb6052434e80250dae154c005843300c609ac015879710be214c42d8ab10a561dcc3b48681050e01cc1808307101e2bdc03480ab05e901ce0b984f080570024233862b0c26020c00685db07560ad434e8025027e24643b4802b0bf5018e00484670c56027c1b6404f822a217a023c5f7082a301c080813c806724cc1438062803b07640e2400980121474041802b003a147c29383710026331440f880f076632fc31585d10a6e0a7415a82b9089e310c4f68813004a06ec17f8239018e2dec12e401d801200ac28e80330ba2001433584fb041e00743e04033801200cc1f380470a5a14ac584801d1031011e28e822d104a0ecc5204033801200ac62e808300663314412800303a6290414e83b30cf60074299831310be12844fa80ad11e6052424884af03020b94545823304f221e2019c00900563174041852d0a56206463183b30cf60074299831309422c2405688210292124425781810ae2131c54581d3053a0b9413c8233102100ae1aa862b068a290440c852b1049004e28f8527104900260098033010600340a4804f008e002c15a85db005600942b486110dae14f4310807300fa203c42c884f0f2e213405d85fb01ca18243b38769109624cc0a980a1039a0022050c5690c221b5c42c885f131a136444c8bd7184e0b9416f834303621e42004c5fb0ed20a1c49984cd0a4602fc004824704cd01f6041800d0292176c3fe816700f901ce2ed80250bf61dcc3b4896d00e61ff453b836b102501ce4998681004a18844078859109a214c0908031017601a41d6818b0216062402e8c4f0c62113c18e84f9015e16b42d4814b01ea06f410a81e7035501760e68b38809f011c00582b5010600342ed802b004a15a430886d706ce007419185fb0ee61da44b68933050e04fc407885910a6217c05d81cd15d100ce0098569034200cc43d804f00ba107c1518073073a165c28b40738e1e110a02ec04f003a0ccc02e847900e60a040d44073809e0074199856910f60b041ce859702510176308856903a618c422185b101d1013e023800b0ad218441b386d7003a0c8c0f08053058221ec15a829d010600341ca82e502da087c20f81b700ba058c02788670f46286a027c5db109a182405040338342004c015804700160ad414e85690c221b5c041800d009e107c2a28025002e00cc03980f70327212c436886702f31aac40840f781ee214c44180c7058624ec36d894f126e206207bc0df039e203c06fc0c71276246c525407390e60fc440f40338bee0a0407e80f7023200cc06f404f802605e40c980130ad2184436b802b02f2013c0d0808b050209d40ab8019002201cc54a404f8502068401585690c221b5c04183b30852013c07c8275023200cc4ad815682f3020c00685690c221b5c0158025008e0a7415a800b02f2176c0ed880f018e219c53641db8ad2184436b881e82f3058c0bc885911122aa44518b3c82f301240bc81cf824221320bcc0c706d61b6c32083a082c7212c4338b97143503a62b4887b073a14ea052c0bb09f1011e0b185690c2218cc2d88003089e0294041800d0bb600ac01286d70a7a022c005804702921ed4074817910be212c0e681db083e073a0edcab503ca07bc29d84df0a2d05e6041800d0bb605e20e7c5b70b6211d44ea40e98a7a15a430886d700560094041800d0bb60294001844f02c6011c0a487b500162164474803b0e8a21ca023c08b02c2002c083804710b223a43fe836b12321da40a34047817617ec0e387730ed2217c42787970d021b2c4998977039a03a40c5820907c232cc0b7837b008e079c1b04163814a020c00685db0056)))) (q (q (q (ReplayFast.packedGroup 6 0xce0be81f8803b2d6c05f401b81fa1bba000c01d0342001c414801b0002231402e88ed072e00cc14081a280670e5c271826f000e2314414804710fa0a24093857711ee0e442cc4001803a0ce41d984290236000200ec0070fce014c00387e70036177441488c500ba258c4768773006600da000c00710520734462801d11da0fd42328b2904d600dc1d9801b09c6014c3f381a10002218c0f082a9051607e40c18181019e0a0405240cf905221f41448641192502960038863055206844768549023a211406780d703ca13840ac40538036001c414801d11da00dc28f85dd0bf61dcc019c96d01fe218a00ec0070036147c2ee844f003a10a420e85fb0fce23dc3b483b9126626ac431401d800e0f4400e836706de1b7c00d83b30a3e17744ac80071052073428f85dd00661e7c43e4033800e047c0008863011628e40be8893040629ba017c429083a1f9c05288f6803b020c00d80070a3e17742fd877312da03cc431401b800e138c45787bf089e00bc476801b00aa0b042ed8083003a231419088f7105214b45c28862803b14ac01989228037001c01788ed09c622bc3df8047089e006c2ed8233118a0ac429583030bf61da4499828707b20f841dd83bd003a0f5200dc007005e23b445787bf008e113c11988c50a560c0c15388f702020a940f385c5035606a400d8211070200cc0ba86c7000220a420f81cd18921f9a017c047000e0fd42328b290582014c01781b1035208cc0a08551073a06cc0db821e805f001c4148007006e0fd42328b290bb6011c1608233118a040c558877312da1b2c01741038552218a017c1cd000e14b4462820903ca31243f381030a760ccc0178862820707f443e8aa910c502be09f808a808f02bc1d98007071a011c04f8c390016040c2ed85531052071c01b811f04f61f9c21480010922001c47689050a5a0ecc29185fb02ca0c843b38257172223da13dc09f000e071c01b88ed008e002c61c89051052073429681030bb6154c534811110c5071e023809f0016001c61c890510520734296855310c60aa465a40af800e113c2a98047013e30e41588037120a2314295800b020620a405787730ed225b41438af70b561d2c43140af800e30e448288c50a56176c2fd402f92aa00bc4dc887c813f19640814047820619640238465087e001c476816702061964107800b000e231408185db089e218c06382a90dca258c4144047841e119408185db089e001c04f89bf0cb21f9c431800b038e011c414409f88ca040c00389bf000e027c19e87e6813f040c2278659000e218c10780bb0766119433d80af11ee297c13d809f1051040e2c5810282ff054418241038116073c0ed81e68047008c474401b80360954080819f0816105420f81e702fe06f408142b3839e079a158c8c5120a23b429583030e221da42fd859d0b3e267a153c5df07721b342fd42a58202067c0064297800e20a2095c101033e04aa0dbc19d036d0a4e0f3828b83b6022a144c829009221f2142c00710c509f60ce81bd03ed09ee32c8829120a23dc2968a5e84f307f42dd85c1073a0a4a13bc1b10b8606ac0d48255010d09d618181cd0e8509ce3d189591351099e1238055036218a4131c1e9039f073c045425d8f921f3451c87d084af0d2c193835084a7080404c8002826b04d40f141ff840207fc0014251889e116c1008002848f1974003424584920ad414a405b923224cc02d825a846705943d0422d88c22e12114c65d03d1089e195833e836f06dc0f44225808600dc1f4421b8aee079a0ecc13502b5050602981d9001a05040808332812f08e404b41438286121a10bc143091505660a182ba804b0564012415b82b6009210ac3990049084e1f68024841f11a401240d381a6009206cc0d9004905560aa80248337066c012420b89020092102c2b70049080e159802484030ae401240d181a2009203dc07b004907fe2418024826b04d4012412f825e0092099c133004907e631e84ae801b193c00641f78ca600320f4c6510019079e27f800c83b711cc00641d985ba00320e9c4a70019073e16a800c838b129400641c1895200320dfc2cf001906f6169800c837315fc006405580aa00320dbc2d7001906c6153800c8357186400641a98c2e00320cfc5ef001906762f8800c8333186c006409b86b6026a02cc02900b1065e2f3879c832b179c3494191802a125a0c4c5310f71012e2f5804a82e7179c0cc416d808a0cea0b3c4290371058e140883882bf1684131415d818e32420a9c5d30329037600a80dc829f16cc64e414b8a72157a09fc28104e904f62df85b108ee11ec5b94139805225b4378814e8243109400641158baa0d9c25e40098baa0c341358317076614e455e89ed04aa12f42e480088203108c00640358172030401a802481ff02e41b540f785921bf461e8ab481eb197c0a8819d01ea00a405388c106260b643f188f3009617ea07ac77312da001c4828c6f001503a614e823703fe286a04ec65d0139039e1da859881c70f141cb846507d503162a68024817f057c01240b385020252025c237009603040758ae7040a1a82057c41d09320002050c0070b25027e00385270a3a113c0a880470cf60ecc06e81bf004a031c050843f0002107404f40ad92da039a050c3b301ba06fc01280c7089e001c1c3815d013f002c47b836b124e) (ReplayFast.packedGroup 6 0x197c3f385fb0ee625b466f8893033204ec101808b02ea04bc0f140238bba000c28f802b099a0144314803500461e5c42787cd18e2013c3b387730ed2154c2ae855512a21a04499802d031a02dc0be884b01e615dc0dc850503d600e442c8153104e1b4a01cc45b017605bc084402d8c5208040ff825300721b4c2d88182804700ac001802d0122008c01d402d839a177428f84cd011200b4638403b8056024403c4035800600ac01a880e80732b643198099034d00d62ee851f099a075c3e485fb00b200b63b387730ed200ec4a8896d050e097c02680350059006600c8b06805700ac0288003007204b45ac81cd0bba197c4628147030e1d9c3b989510d961d2404f887c807318a40158051000600e4137805f10a6027c425805d0a46046c42c855302a6039a02fc05f013e008e0288003039a147c07c82a90046174c29187bd01f5017e10087b500f100e64078051000600ac28f803913a2027c408403984021ed440c878f101e072c0eb805f0076286a015c03901e2027c00183390056212c0bec1ef039a177428f8ab48057000c0e685dd0a3e014415480f902fa1e6c015417d82fa000a078c039013e203c001851f01e1060e0dc826282fb075c35240398072027e0ce81bd013d00e60288003007204b40bac1d70bba147c0f685fb0ab61dcc41489c110f900e62ee80030a3e080401c8079101e07343cf4079840200e400181d7040218a42ee851f03da17ec50f855300f20a7c0ff82530c66204c58485b10372009a04fc09f011500ae01585fa82af07040fb413f83a6050a02cc51f03da154c02c408981820222033c0670da503e6063845b189632da028c00700a102fe0cf80be80a3000c028800b051603e413e81ab03522ca400083b1061103e6414887d039e046c0f340518006002c2ad80f900a220440de880f03ae0a2c0f381ed00a90146028800281f3002c00181cf0ab60a2c0f3852300a9027e07c813f02ae092c61b40518bc2203c02881d7127224643b48055013e2ac440c41718b660292057c0af0115059e1fa831e823b066408e4149800e23da09ac1a903720a9204ec5c5054902260e8852d028e1dcc3f2896d011101d60a487e680db07442968303014e2bc450d4053833206da001c053013a01b442f80030052209409a819d037a01d400581410fc605864ac80fe82830a043da808b02b203e44e54135904a000c482885f00da0ab443c81350236002c173809f813e08ca09ac879104a000c482885f046e01b415688c10d56002a057c1db02cd01b604e805300da002c42f8825023e02bc01b810d11821b4444781278332080c08181e2815f01b40de800b10be1e8c4128003120a0aac01488e900ea01043f1859b015d01b643c80530016047c0368037024d03ae0758171065615ec5d3412790be08dc0018905055620943d18699021a2302036c85f0006241403688e881eb047c0df820305d901b607a882480a7000c1a7401d806e0e5c021801c804f06fc0f440138182009a001c85f0052209400181270f4604d43f18013008223a42fd8a1b0ee608e44b6888f00da03fc02940418052010209ac85f024e1e8c0018013026a0ad4401888e826b004c42f81270f46000c09a87b510f104d650f885e8007000c42f8029053a004c093803b0f460aa414f888f00da0504088823710f204d4662414190be049c14f888f0552004c14e800300521f8c0cd82e310f209cc0548cc501320762093cb1d000504760df81f6804f009c27c400390be00a400185d3096a002c4478825147224643b480130bf501960cf82628027004c1334003800e23a408e80650b62000c308885f0052099c00985fb024e1d9c063894f04021ed443c8825009224dc2bb82bd0451049e4748251023a217c01485fb0dca0a743da887904e6002a08ec8e910be1f8c00587a304ce217c009805880cb000c308836f06ce18cc31882010286001a001c06511d2174c00189f508fa18c404e862880cb000c4fa81ff000e116c133801310be031c01485fb0fca1b941508679111d000e123800b000e094c61688e910be000c43c82370c26090c479819f038a073c0fb4003800e184c129885f048e06f413e8c2d038a019421f88e911e6091400180c708b60ee4447829d1971046e2bb804900a9040e097808a8127178407585fb0a8609b203ac52700aa0a4a033c65d06de0d9c10b82670a4e17742b486110286002c0dc80f3109607bc03381cf03d216f4626885f039a2ad2033c36f06ce085c1338611037203cc42581ef0092050c2e98569096a213411f85270bba002c29e885300ce0af4134894f0ece258a033c1ef0f2e07a40f3819f0922134442d86b702c20cac521875b00ce0ea453a818f00ea024a079c1bd033a07a206bc1b100aa073c13b80a481a714c413a40cf883e076c5e440bf820207da04ac087054a0cca037c069156226d4487403f8016110c4318829049609343af803f01a6092444985c7046a15d40fe8281053e255c48c8769014e2314052806f0cba025201fc44310c608c4005803f049609343af88630b9a16e411a8829174602ce35588c4807f218c47680c70462092c126875f0492224c2e685b9046a172c41482590dc6246449f8769014e23141ef806f11ee08644c780b3196e051c17f803f0a3a329a052c05503d1007600e822480a7174c10582050c69)) (q (ReplayFast.packedGroup 6 0x8dc29381ef0bf6024c3b988f712da04940548063001500be2e185cb00da2c3a011c7cf0fbe08dc12140118596080c015400d84ce00440068023037a07f401a80a48047003401f8010802b28e4449400d805e00440118015037a07f40598171001900be011865f0029008e01d865d0bb6008c32c886300ea231441489630ee625b41204023807619742ed80390022196447687bf115e218c03a8829018e008c44982390c120a8458c86db0dc61bcc353893f031610f4005867b02b21ecc01782bd04e2048c49e810d185e23dc1dc8144805f20a40b2803911da002c0e483b305422c643708a630dc624fc36d8a17018e22bc3df80770aa608cc01781e505d6081c02b8351069a107417f898f11ed00be0b281fd008a044c03885b90262021403c4023807223b4063882902ca176c12482cb01e2002c1d9836b01ba1b6c3718a17127e01c45bc829b0046113c2228047005e1b7c11982eb0e29008e1d98177061210740114071807223b40b281fd008a043408987990b5e23da01dc65d002200ec03885930cb2224c46288290da2002a038c5db03fa00e412482cb137e164c32c8075118a20a4060853112c601a43b986810d9601c4085403b8cba00e42ed801103fa01140b2808301b6164c32c8075112620a4060800b076628e40e480dd0db61b8c370803b142e24fc531830902ee124420e88f7131e2eac17f832902260d340f28aa28107092416582030cb203c4015407181c209fc0f2820c80ab092416582030189004606b8007002100b6002805d042a080431a401181ae005402a802d0072035c32c88ed1052031c00888c5014e012e05687728023196443e8237007223b4063882900160aa455481c90dc624fc00888f709f2286c227804b06261f9a008c1650021015606b8593002900ee107821302fe020a016c02d01ae005600a80b300a900b6038803902d2035c08f8593001626fc32c87bf115e21f44628829046e14c405381c901d21aac3b38773022204144a7896d0d96224c4d4802d0152032449286650d36038c1f98333010e0b04041803a81c700543f3811f11ee144c20f82a303ca145c0418440810f0054022808704f204a204ac20f012901c606b80710cb20c4c1d980dd010501c62c9800b02ca05a406b80390cb223b403a887d105208dc0e48111009623dc008c12f002201c204ac2130da5015604a85b3008a01540ba8276812b06c402280550129036e01c89be81af099c06b4099800a017431082010c6a18cc04c80d481af1e3432e81b1025a197c41480b3118a029c298877301d225b40058a39034a224a059c16500aa03e406b4063846e072412d40418242119424f403f8cb200fa01cc0390081013e17782f100c6225a01cc2670071010e3b9896d01fe29dc40940398cba00e4021800b0cb2013c05988c4809f014441481fd008a1b444498015022a013c09e87c1029d010e0218040816705f40ad80d4801b06c40228055002a05b413b80e7001a021c06a81c50665010e123804280c7258c29880691641010e01c80db0cb221f411b865d0016018c02182a910520024059406380c6005402880e3008a04540048b2903f60a3a031c1a1072e011402880150206053c023806281b700e432c800b0cba061c14e829f11260a0c06d4187801200f40c1c87d046e1aac41440018f5200020a5c14b0001045608a800080130024000407180e20002092c125000105b60b6800082fb15f40004005800a00020bac3370001056e1868000806700cc38e414f8b02000206ec0dd0001051e1bc800082830d64000413d8322000209dccbf000101160228000825f146c000410d866a000200ac015000104265eb80008207145400040fb8d86000207cc3af000103c60a7800081df215c00040d598720002069cc15000102ee3158000816f2a7400040b580662c8a050cac3000102362b38000811314e400040858636000203ec033062101e627a800080df13dc000406d89b2000202fc56d000101762e8800080b30c5c00040518baa0002027c0010baa0f1403e404d835606a436940398072218a020c001008a005408a80d6807300040228015022a196406b403389c60002016c23d016a096a012c0ed01dd008e2258032803b034406c875e80030004005400f8cb20a5a001c11f006e0432000c023005a028401186590002003c01680750006008c2ed813b12321da40038c71105100060118659005a003c0d082a90006001c00088290626231403688ed072e059c24d849f027a0504001800710520aa43a2887c801f003c32c8022801f003c011824710c5003e01186590046176c0018039005a003c03a811f0a5a075c0038001003223b4086806f118900660038075023e0f4408880410472072c14e88930596040c537815b05220064110400f807200b406a8003000e000418988c5009a23b41cb8043003a089424f831f04062d6c1928025001e0212026c001000e01b4069829d020a02a4449803b8206056a01cc297005b1974011402b82060a52014c19f035607140fb40278b82009a011c00b00a2008c015812c8047000c01181b103ae00a4154802d0a5a01540138803011900a601580290006008c0d88051005a197c638877312da337c44982030349009e0cc8026806b171c221402d80562d64028402b84ce008e01580510006008c09685dd0a3e) (ReplayFast.packedGroup 6 0xa3200fc19d037a00fa00ec00d0002005c0958101103e047458c881280370034407800b05561f240008003000a17741b885fb0ee625b411787670de620543c78819002e20441418237143e0c3c49d8c8301ea07540e18413103e204c3ae812b013603ac4104019809a073c05f40058006001400c8659000200f4142800b001a001c00e828100361ed447b829d09721d9c3558a1712a216ac2d681730c7e0e8a00ec00d051221f43208937129e1d9c053401b8342000420f801a8033001432c8015801a000c03a852700160054142806101fd00560068003001601d4000803d00d2149c0168863196e1dcc36581ac80271f3c07f81ca801f00342ee804f0fa500160078003801a197400c809f0026006432e80990016001402e800100be12d4319829d0006219c00a817910d90056006805d00be12d443380050c660a740008371020e002c00a8a2d01be1aac50d87730ee21e3c40a881f037607540e1896d0d2e30b40a98709161202c40dc80ef0cca0bfc343806b065601944104015801a0b9c40c4003801a004c05d844f0cba017402f84b5000200641b881070bba0264005884f0f2e214c425884d101e08fc00188590bf61d9c3b48cb1126600c40b78014803300342ee80130cba0264005800500ba000402f80bb096a006404880f304fa06e421f801d06e2010c2fd401d801a02ec2ee800110a61b4c23e88590312203a00cc00d0026001402e800b00be18cc14e84b50002177400c886706e2286c2fd81c9172e1dcc3e4896d01990066009800b005e203c0018858802b199434d800d129e1dac00681ef129e285c4a8851305320cac248821b0a11004e32e8013007619740008015025a002c154865f0306231200ac00d025a002c0008371003200342ee85fb0ee625b432f801510510066013858d0041004e000800b002604b448b865f0fce06d45ac40138cba004c0058001025a245c32f812711261b444144013801a04b400085dd0016245c29285fb0ee61b2c32f87e710fa20a40e4817a8013003450b8951074616a40b94003800a017401980b5040202ec0a9882700cd00060008007001a0024001865d013d000e001800d0002197400585dd01320064154801d08b6031c37285fb0a4e204400982370486208200ec00d0002026400582a910e60b9c40f401980020264425880f0176046c0e7808b01f204fc0f340098002001c00180010cba0264005800901221f743e680130045002600680030002197404c8005001209f405d8089002610fc0a1801f085a1c52004c00d0002197404c800300e6001402f80bb01120024009844f039e0a7400f842d0e2a050c21f81f70b7a034c0dd8019003a051c10e8872803b01cc42c8ca910950066472814110b5004e0cf8001000a0112004c13b0001000e02c80010112001402e805f02a60424413801c8003002400680030032000400f83b3065d000e00180130cb200240068029003e000600c842900020c4c1d980890e2a077421f86de80271964004800d0002006400582af006a118401485dd00721ff437287270bf61cc429385f910421f241dc8013197220443c2819d0516047201cc00d00021f3442d807314be149c4074035801a177400087dd10b2002c40f852702c100a600c841d0202067c0e78029017e17140d4840b00720952004c0090033003432f803511ee18ec00c80010cba00ec00688631052149c65b8767129e22bc3df887d051207bc2c28937022e05ac0768047054203da023c00d1052218c0f8887c806b006432f80470efa00d2023c86310fa0fcc0838001105208c400681ef0a4e22bc3df81390ee632da022c1cf02ae022a00cc65f0007003400087e710c602e44148527009632da000c019001a00040018429023e0c4c1d9808903ba011c2cc857701160a240c0828102c6055408c40198002000c32c80ae80070004001800d10c620a429387e70bba002400588ed039203042fd801918561da2001c00300160114006805103920aac2938a1b046a08e432c8785002306640084051801a072415585270396286a022c0010016002442c802f0cb2022c0ed827d00720132001c001023e203c00181510cb20ecc14584a08007000c40f40218406009c0cc80210b1604dc2e585b9049e01bc3c8807880030034000819b0016197c43180451052149c65b877312da28e4449820305c50116006800b0cbe218c43e882905120b9c2bb829f11261974013403b813e003201ac5f701fa1084387810e804f080c0138021837e06640154001801a008400085dd0cbe1f9c4318893018208e4082825912321da42fd852710510086006800b040600042ee803500aa197c3f388631052030429381c90bf604443b485ad047608f4499837d00b61ad4582844f05fe008406a80f102962df44fe807b035e077a010c8af0f7e01541658203177a2ca40f1853d010204cc1b080210ebd00e62e185b3016d00d60058001001a197c3df88af0fce21f40728828805f0034425884f0f2e1f34072880e800300043c1401d8b7a00ba000c00d00a200d432f88631052177429385fb0ee625b40058a3911260b2c10180550072036400e80d10002020405b8b2880730b2c02c8125007611b430e80390cba067201fc199007100ee165805107de03ec2df8039801a080c0f180a30a0100d6006865f0fce218c43e8a871052))) (q (q (ReplayFast.packedGroup 4 0xcac3b38197129e25440af826919aa0af42d4814d03cd00260018009002a0a5a004c00d0002000c00285dd0036149c2fd87690026002400782ad02ba002c00685dd0a4e17ec3b9896d002e03fc4ab87d704ba1f742d58053025615dc0ca87de801f00240028013003600342ee85270bf61dcc4b6862100160aac51c8957046a00445f54009801a00140018013033a06f400085dd0036149c2fd87710d2e1da449987730d961a0400780170f2e214c3e680690016002400e885b19960cac05582270d220dd438d8b2d0ce61c0c03e4009801a1f340008853000600142ee85270bf61d9c50b811f0032216c1958691074a002442c842f079d002600c885b023e00044298037052612842bb84910011006608f8101026a006404a808e803b04ac08080bf00e617141154013801a00042ee801b0a4e17ec3b986cb12da007400582ab18de004c4ab401d801a214c3e684d31095006e0068001000600142ee880f00160aac1b888190f9217ec3b9896d0036067400e8821003e02e453b8259102616ac02985770329007e006800110320aac3e485dd06e217ec3b9896d033a0074410832b04c208bc3b886970ed21de43b38951142e1bcc40a878f003e204c11c86030efe26cc58c80bd038619cc332809b0d7e01fc0fa86270b520d8c11183a30872) (ReplayFast.packedGroup 3 0x206415581a10bba005c00980df103e04ac1cb81670082208458484b9065602340dc81a90ece1dc450f81e7001e07a450b8697037607540e1849103e602841fd87470049004e006800106e2006400a8012803328540064013801a0dc400b88190026204a00ac1990406022c01581db0b820472009c8150f1e041c00a85770032004c4104019801a0aac2ee84b906561d9c3b987690de625445d3896d0ef214241328096802b003440a878f0556079c2488101104212e400784bf0ee6287c0c283b9078225b40ea80cb0efd004e067808a80230034425800110a6203c0f7811b001e216c08082b2801f003429285dd0972)) (q (ReplayFast.packedGroup 2 0x524080819f083e0274205400b80060024002800d00220684000837100160aac009886d10222e5c00c8875002a072c3554019800204040cf811d0325005600688690f360aac25c822d0ee621cc355896d0d960e5c0b380410b56030c57981950eae14f45dc40138022002c0e7800d00020dc400c88150f1e) (ReplayFast.packedGroup 1 0xa002401d800300120014005800d0002005c01e8297001e001c43e400f801a07bc0248577001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425680 : (runProg 6 (evenMask 217) (s2425680,get4 s2425680 0) p2425680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h88 h90 h96 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3972,(R u1 Z3 1),(R u1 Z3 1)⟩,Z974,Z2201,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1426 96),Z2374,Z3339⟩,⟨⟨Z538,Z4152,Z538,Z538⟩,Z1724,Z2594,Z3632⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),(R u120 Z2837 120),Z3880⟩⟩,⟨⟨⟨Z35,(R Z3991 u84 84),Z35,Z35⟩,(R (R (R Z1072 u69 69) u86 86) u87 87),Z2258,Z3158⟩,⟨⟨(R u65 Z421 65),Z4086,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1506,Z2415,Z3432⟩,⟨Z599,Z1758,Z2650,Z3689⟩,⟨(R u96 Z803 96),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1250 57),(R u101 Z2307 101),(R u64 Z3220 64)⟩,⟨⟨Z456,Z4108,Z456,Z456⟩,Z1565,Z2483,Z3503⟩,⟨(R Z651 u69 69),(R Z1843 u44 44),(R u37 Z2706 37),Z3775⟩,⟨Z868,(R u57 Z2080 57),(R u121 Z2938 121),Z3936⟩⟩,⟨⟨⟨Z156,(R Z4029 u90 90),Z156,Z156⟩,Z1341,Z2348,Z3317⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,(R u96 Z1635 96),(R u121 Z2532 121),Z3568⟩,⟨Z705,(R u101 Z1889 101),(R Z2774 u56 56),Z3833⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z2143 u44 44) u58 58),(R u60 (R u57 Z3003 57) 60),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3978,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z992 u24 24) u28 28),Z2214,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1469,Z2378,Z3382⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4160,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1729,Z2619,Z3651⟩,⟨Z759,(R u101 Z1937 101),(R u120 Z2888 120),Z3896⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3997 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1099 u24 24),Z2267,Z3193⟩,⟨⟨Z440,Z4092,Z440,Z440⟩,Z1517,Z2427,Z3439⟩,⟨(R Z620 u5 5),Z1765,Z2657,Z3712⟩,⟨(R u1 Z821 1),Z2029,(R u57 Z2926 57),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4016 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3237⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R Z1577 u32 32),(R Z2487 u128 128),Z3512⟩,⟨Z673,Z1857,(R u37 Z2716 37),Z3783⟩,⟨Z875,(R u121 Z2102 121),(R u121 Z2942 121),(R Z3940 u84 84)⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,(R Z1363 u28 28),Z2359,Z3321⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,(R u96 (R u88 Z1646 88) 96),Z2560,Z3574⟩,⟨(R u7 Z719 7),(R u101 Z1895 101),(R u120 Z2781 120),Z3859⟩,⟨Z919,Z2165,(R u57 Z3014 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2220,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1494,Z2382,Z3388⟩,⟨Z576,Z1737,Z2641,Z3658⟩,⟨(R Z782 u32 32),Z1957,(R u120 Z2897 120),(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z61,(R Z4001 u86 86),Z61,Z61⟩,(R u7 Z1148 7),(R Z2274 u124 124),(R Z3205 u128 128)⟩,⟨⟨Z446,Z4100,Z446,Z446⟩,(R Z1524 u32 32),Z2435,Z3454⟩,⟨Z629,Z1799,(R u60 Z2667 60),Z3718⟩,⟨(R u65 Z845 65),(R u120 Z2051 120),(R u121 Z2930 121),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4021 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1280 121),Z2330,(R Z3259 u128 128)⟩,⟨⟨Z473,Z4118,Z473,Z473⟩,(R u96 Z1585 96),(R u57 Z2497 57),Z3522⟩,⟨Z685,Z1869,Z2748,Z3810⟩,⟨Z879,Z2117,(R u121 Z2977 121),Z3944⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4040,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1372,Z2366,Z3325⟩,⟨⟨Z514,Z4140,Z514,Z514⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3579⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120),Z3863⟩,⟨Z932,Z2169,(R u121 Z3038 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3987 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),Z2251,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z398 1),Z4080,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1498,Z2409,Z3412⟩,⟨Z595,Z1753,Z2645,Z3665⟩,⟨(R u96 Z794 96),(R u37 (R u7 Z1973 7) 37),(R (R u120 Z2906 120) u128 128),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3209⟩,⟨⟨Z452,Z4104,Z452,Z452⟩,(R u96 Z1542 96),Z2463,Z3483⟩,⟨Z641,Z1818,(R u120 Z2685 120),Z3733⟩,⟨Z859,(R u57 Z2067 57),(R u121 Z2934 121),Z3928⟩⟩,⟨⟨⟨Z152,(R Z4025 u90 90),Z152,Z152⟩,(R (R Z1311 u28 28) u58 58),Z2341,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,Z1595,(R u121 Z2519 121),Z3534⟩,⟨Z700,(R u37 Z1876 37),Z2770,Z3823⟩,⟨Z883,(R (R Z2138 u44 44) u58 58),Z2999,Z3949⟩⟩,⟨⟨⟨Z267,Z4044,Z267,Z267⟩,Z1390,Z2370,Z3331⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R u101 (R u65 Z1698 65) 101),Z2590,Z3601⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),(R Z2829 u56 56),Z3874⟩,⟨Z958,(R Z2194 u44 44),(R u64 (R u60 Z3057 60) 64),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3973,(R u1 Z5 1),(R u1 Z5 1)⟩,Z980,Z2202,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1444 u84 84) u90 90) u124 124),Z2375,Z3341⟩,⟨⟨Z540,Z4153,Z540,Z540⟩,Z1726,Z2615,Z3641⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),Z2843,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3992 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1083,Z2260,(R u64 Z3172 64)⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1507,Z2418,Z3433⟩,⟨Z602,Z1760,Z2651,Z3707⟩,⟨(R Z806 u72 72),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57),Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1251 57),(R u101 Z2310 101),(R u64 Z3221 64)⟩,⟨⟨Z457,Z4109,Z457,Z457⟩,Z1566,(R Z2484 u128 128),Z3505⟩,⟨Z652,(R Z1844 u44 44),(R u37 Z2708 37),Z3776⟩,⟨Z869,(R u121 Z2093 121),(R u121 Z2939 121),Z3937⟩⟩,⟨⟨⟨Z157,(R Z4032 u90 90),Z157,Z157⟩,Z1355,Z2351,Z3318⟩,⟨⟨Z494,Z4131,Z494,Z494⟩,(R u96 (R u88 Z1637 88) 96),Z2541,Z3569⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),(R Z2776 u56 56),Z3835⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z2158,(R u57 Z3011 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z994 u28 28),Z2217,(R u57 Z3123 57)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z4057,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,Z1470,Z2379,Z3384⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4161,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1732,Z2627,Z3653⟩,⟨Z769,(R u101 Z1938 101),(R u120 (R u88 Z2889 88) 120),Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1102 u24 24),(R Z2270 u124 124),Z3194⟩,⟨⟨Z441,Z4093,Z441,Z441⟩,Z1518,Z2430,Z3443⟩,⟨(R Z621 u5 5),Z1773,(R u60 Z2661 60),Z3713⟩,⟨Z833,(R Z2035 u56 56),(R u57 Z2927 57),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4017 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1276 121),(R u101 Z2317 101),Z3253⟩,⟨⟨Z462,Z4115,Z462,Z462⟩,(R u96 Z1580 96),Z2488,Z3515⟩,⟨Z674,Z1865,(R u101 Z2729 101),Z3784⟩,⟨Z876,(R u121 Z2106 121),(R u121 Z2943 121),(R Z3941 u86 86)⟩⟩,⟨⟨⟨Z162,Z4037,Z162,Z162⟩,(R Z1364 u28 28),Z2361,Z3322⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,(R u96 (R u88 Z1649 88) 96),(R Z2562 u58 58),Z3575⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),Z2784,Z3860⟩,⟨Z921,Z2166,(R u57 Z3015 57),(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3983 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,Z2221,(R u121 Z3137 121)⟩,⟨⟨(R Z360 u24 24),Z4063,(R Z360 u24 24),(R Z360 u24 24)⟩,Z1495,Z2383,Z3390⟩,⟨Z588,Z1749,Z2642,Z3660⟩,⟨(R u96 Z787 96),Z1958,(R u120 (R u88 Z2898 88) 120),(R Z3901 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4003 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1149 7),Z2276,(R Z3206 u128 128)⟩,⟨⟨Z447,Z4101,Z447,Z447⟩,(R u96 Z1529 96),(R u64 Z2445 64),Z3456⟩,⟨Z631,Z1813,(R u120 Z2674 120),Z3721⟩,⟨(R u65 Z849 65),(R u120 Z2054 120),(R u121 Z2931 121),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1305,Z2335,(R Z3260 u128 128)⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,(R u96 Z1586 96),(R u57 Z2499 57),Z3524⟩,⟨Z690,Z1870,Z2753,Z3813⟩,⟨Z880,Z2124,(R u121 Z2978 121),Z3946⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4041,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1384,Z2367,Z3327⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,(R u37 (R u1 Z1677 1) 37),Z2580,Z3589⟩,⟨(R u71 Z736 71),Z1905,Z2796,Z3864⟩,⟨Z935,Z2170,(R u121 Z3039 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3988 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1049 u5 5),Z2253,(R u121 Z3144 121)⟩,⟨⟨Z410,Z4081,Z410,Z410⟩,Z1499,Z2411,Z3424⟩,⟨Z596,Z1754,Z2646,Z3666⟩,⟨(R u96 Z796 96),(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4007 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1244 57),(R u37 Z2294 37),(R Z3210 u128 128)⟩,⟨⟨Z453,Z4105,Z453,Z453⟩,(R (R Z1551 u86 86) u90 90),Z2466,Z3486⟩,⟨Z644,Z1822,(R (R Z2697 u84 84) u124 124),Z3746⟩,⟨Z864,(R u57 Z2070 57),(R u121 Z2935 121),Z3929⟩⟩,⟨⟨⟨Z153,(R Z4026 u90 90),Z153,Z153⟩,(R (R Z1312 u28 28) u58 58),Z2342,(R u64 Z3267 64)⟩,⟨⟨(R Z487 u90 90),Z4123,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1598,(R u121 Z2523 121),Z3563⟩,⟨Z701,(R u37 Z1883 37),Z2771,Z3824⟩,⟨Z884,(R (R Z2140 u44 44) u58 58),(R u60 (R u57 Z3000 57) 60),Z3950⟩⟩,⟨⟨⟨Z291,Z4045,Z291,Z291⟩,Z1391,Z2371,Z3333⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,(R u101 (R u65 Z1703 65) 101),Z2591,Z3608⟩,⟨(R u71 Z745 71),(R u37 Z1911 37),(R Z2830 u56 56),Z3875⟩,⟨(R (R Z964 u84 84) u87 87),(R Z2195 u44 44),(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R u1 Z6 1),(R u1 Z6 1)⟩,Z986,Z2205,(R u57 Z3116 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4054,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1447,Z2376,Z3351⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1727,Z2616,Z3644⟩,⟨Z754,(R u101 Z1935 101),(R Z2858 u87 87),Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3993 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1097 u24 24),Z2262,(R u64 Z3174 64)⟩,⟨⟨(R u65 Z430 65),Z4089,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1508,Z2420,Z3436⟩,⟨Z605,Z1761,(R u60 Z2655 60),Z3708⟩,⟨Z811,Z2011,(R u57 Z2924 57),Z3916⟩⟩,⟨⟨⟨Z88,(R Z4012 u86 86),Z88,Z88⟩,(R u57 Z1253 57),(R u101 Z2311 101),Z3226⟩,⟨⟨Z458,Z4112,Z458,Z458⟩,Z1571,(R Z2485 u128 128),Z3506⟩,⟨Z653,Z1845,(R u37 Z2710 37),Z3780⟩,⟨Z871,(R u121 Z2096 121),(R u121 Z2940 121),Z3938⟩⟩,⟨⟨⟨Z158,(R Z4033 u90 90),Z158,Z158⟩,Z1358,Z2356,Z3319⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,(R u96 (R u88 Z1643 88) 96),Z2544,Z3570⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),(R Z2777 u56 56),Z3854⟩,⟨Z917,Z2161,(R u57 Z3012 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u84 84) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z995 u24 24) u28 28),Z2218,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z335 7),Z4058,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1472,Z2380,Z3385⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4167,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1734,Z2630,Z3654⟩,⟨Z771,(R u101 Z1939 101),(R u120 (R u88 Z2892 88) 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3999 u86 86) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1141 7),(R Z2272 u124 124),Z3201⟩,⟨⟨Z443,Z4094,Z443,Z443⟩,Z1519,Z2432,Z3445⟩,⟨(R Z625 u5 5),Z1787,(R u60 Z2662 60),Z3715⟩,⟨(R u65 Z840 65),Z2048,(R u57 Z2928 57),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1277 121),Z2325,Z3257⟩,⟨⟨Z467,Z4116,Z467,Z467⟩,(R u96 Z1582 96),(R u57 Z2490 57),Z3519⟩,⟨Z675,Z1867,(R u101 Z2736 101),Z3789⟩,⟨Z877,(R u121 Z2109 121),(R u121 Z2944 121),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z164,Z4038,Z164,Z164⟩,(R Z1365 u28 28),Z2362,Z3323⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,(R (R u96 Z1655 96) u128 128),(R Z2563 u58 58),Z3577⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),(R u120 Z2790 120),Z3861⟩,⟨Z922,Z2167,(R u121 Z3036 121),(R Z3961 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3985 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z2222,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z389 1),Z4064,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1496,Z2389,Z3394⟩,⟨Z593,Z1750,Z2643,Z3661⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1962 7) 37),(R u120 (R u88 Z2901 88) 120),(R Z3902 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4004 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,(R u37 Z2278 37),(R Z3207 u128 128)⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,(R u96 Z1530 96),(R u64 Z2449 64),Z3469⟩,⟨Z635,Z1814,Z2676,Z3722⟩,⟨(R u65 Z851 65),(R Z2059 u72 72),(R u121 Z2932 121),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4023 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1309 u28 28),Z2336,(R Z3261 u128 128)⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,(R u96 Z1589 96),(R u57 Z2503 57),Z3530⟩,⟨Z697,(R u37 Z1873 37),Z2760,Z3816⟩,⟨Z881,Z2126,(R u121 Z2980 121),Z3947⟩⟩,⟨⟨⟨Z261,Z4042,Z261,Z261⟩,Z1388,Z2368,Z3328⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,(R u37 (R u1 Z1678 1) 37),Z2588,Z3593⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R Z2804 u86 86),Z3866⟩,⟨Z938,(R Z2191 u44 44),(R u121 Z3040 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3989 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1067,Z2254,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z415 65),Z4082,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1500,Z2412,Z3425⟩,⟨Z597,Z1755,Z2647,Z3668⟩,⟨Z797,(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1245 57),Z2299,Z3211⟩,⟨⟨Z454,Z4106,Z454,Z454⟩,Z1553,Z2472,Z3488⟩,⟨(R Z646 u69 69),(R Z1839 u44 44),Z2700,Z3756⟩,⟨Z865,(R u57 Z2074 57),(R u121 Z2936 121),Z3930⟩⟩,⟨⟨⟨Z154,(R Z4027 u90 90),Z154,Z154⟩,(R Z1313 u58 58),Z2346,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R Z490 u90 90),Z4128,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u96 Z1633 96),(R u121 Z2525 121),Z3564⟩,⟨Z702,(R u37 Z1885 37),Z2772,Z3825⟩,⟨Z887,(R (R Z2141 u44 44) u58 58),(R u60 (R u57 Z3001 57) 60),Z3951⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4048,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,Z1392,Z2372,Z3335⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,(R u101 (R u65 Z1704 65) 101),Z2592,Z3609⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),(R u120 Z2833 120),Z3876⟩,⟨(R (R Z966 u84 84) u87 87),Z2198,Z3105,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3975,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z991 u24 24) u28 28),Z2207,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z327 71),Z4055,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1461,Z2377,Z3352⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,Z1728,Z2618,Z3645⟩,⟨Z758,(R u101 Z1936 101),(R u120 Z2886 120),Z3895⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1098 u24 24),Z2264,(R Z3183 u58 58)⟩,⟨⟨Z436,Z4090,Z436,Z436⟩,Z1509,Z2424,Z3437⟩,⟨Z609,Z1763,(R u60 Z2656 60),Z3710⟩,⟨(R u1 Z814 1),Z2022,(R u57 Z2925 57),Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4015 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1254 57),(R u101 Z2313 101),Z3231⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,Z1572,(R Z2486 u128 128),Z3509⟩,⟨Z656,Z1849,(R u37 Z2712 37),Z3782⟩,⟨Z873,(R u121 Z2100 121),(R u121 Z2941 121),Z3939⟩⟩,⟨⟨⟨Z160,Z4034,Z160,Z160⟩,(R Z1362 u28 28),Z2358,Z3320⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R u96 Z1644 96),Z2553,Z3572⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),(R u120 Z2780 120),Z3858⟩,⟨Z918,Z2164,(R u57 Z3013 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3981 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z996 u24 24) u28 28),Z2219,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z339 7),Z4059,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1475,Z2381,Z3386⟩,⟨(R (R Z572 u28 28) u44 44),Z1735,Z2639,Z3656⟩,⟨Z773,(R u101 Z1941 101),(R u120 (R u88 Z2895 88) 120),(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1146 7),(R Z2273 u124 124),Z3204⟩,⟨⟨Z444,Z4099,Z444,Z444⟩,Z1520,Z2434,Z3446⟩,⟨Z628,Z1788,Z2663,Z3716⟩,⟨(R u65 Z843 65),(R u120 Z2049 120),(R (R u57 Z2929 57) u58 58),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4020 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1279 121),Z2329,(R Z3258 u128 128)⟩,⟨⟨Z470,Z4117,Z470,Z470⟩,(R u96 Z1583 96),(R u57 Z2493 57),Z3521⟩,⟨Z678,Z1868,(R u101 Z2742 101),Z3792⟩,⟨Z878,Z2112,(R u121 Z2945 121),Z3943⟩⟩,⟨⟨⟨Z182,Z4039,Z182,Z182⟩,(R Z1366 u28 28),Z2365,Z3324⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58),Z3578⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),(R u120 Z2791 120),Z3862⟩,⟨Z926,Z2168,(R u121 Z3037 121),(R Z3962 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3986 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2250,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z392 1),Z4079,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1497,Z2394,Z3408⟩,⟨Z594,Z1752,Z2644,Z3663⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),(R u120 (R u88 Z2904 88) 120),(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4005 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1239 57),(R u37 Z2285 37),(R Z3208 u128 128)⟩,⟨⟨Z451,Z4103,Z451,Z451⟩,Z1536,Z2462,Z3477⟩,⟨Z637,Z1817,(R u120 Z2679 120),Z3724⟩,⟨(R u65 Z854 65),Z2064,(R u121 Z2933 121),Z3926⟩⟩,⟨⟨⟨Z141,(R Z4024 u90 90),Z141,Z141⟩,(R (R Z1310 u28 28) u58 58),Z2340,(R Z3262 u128 128)⟩,⟨⟨Z481,Z4121,Z481,Z481⟩,Z1592,(R u121 Z2516 121),Z3531⟩,⟨Z699,(R u37 Z1875 37),Z2762,Z3821⟩,⟨Z882,Z2135,(R (R Z2998 u90 90) u124 124),Z3948⟩⟩,⟨⟨⟨Z264,Z4043,Z264,Z264⟩,Z1389,Z2369,Z3330⟩,⟨⟨Z523,Z4145,Z523,Z523⟩,(R u101 (R u65 Z1692 65) 101),Z2589,Z3596⟩,⟨(R u71 Z740 71),(R u37 Z1907 37),Z2806,Z3868⟩,⟨Z940,(R Z2193 u44 44),(R u121 Z3041 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3990 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1070 u69 69) u86 86) u87 87),Z2256,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z418 65),Z4083,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1505,Z2414,Z3427⟩,⟨Z598,Z1757,(R u60 Z2649 60),Z3670⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z1997 71) 101),(R u57 Z2921 57),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4009 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1248 57),(R u101 Z2304 101),(R u64 Z3219 64)⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,Z1564,(R Z2482 u128 128),Z3500⟩,⟨(R Z647 u69 69),(R Z1842 u44 44),(R u37 Z2703 37),Z3763⟩,⟨Z866,(R u57 Z2076 57),(R u121 Z2937 121),Z3935⟩⟩,⟨⟨⟨Z155,(R Z4028 u90 90),Z155,Z155⟩,(R (R Z1314 u28 28) u58 58),Z2347,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z491 u90 90),Z4129,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u96 (R u88 Z1634 88) 96),(R u121 Z2529 121),Z3566⟩,⟨Z704,(R u37 (R Z1888 u5 5) 37),Z2773,Z3830⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z2142 u58 58),(R u60 (R u57 Z3002 57) 60),Z3952⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4049,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1393,Z2373,Z3337⟩,⟨⟨Z535,Z4151,Z535,Z535⟩,Z1712,Z2593,Z3620⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),(R u120 Z2834 120),Z3877⟩,⟨Z973,Z2200,(R u57 Z3110 57),Z3971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425680 ok2425680)
