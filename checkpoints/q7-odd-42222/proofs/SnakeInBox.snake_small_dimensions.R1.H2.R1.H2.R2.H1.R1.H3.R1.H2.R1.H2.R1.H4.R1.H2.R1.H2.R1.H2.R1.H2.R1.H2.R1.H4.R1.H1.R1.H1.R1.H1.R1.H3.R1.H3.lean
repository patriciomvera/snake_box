import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 98966515908636) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 7315529805) (lf 8121147447)) (node (node (lf 1433745) (lf 12214337590) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 123709622509721) (lf 3391763)) (node (node (lf 30238650327059) (lf 136353669906516) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579116744491030) (lf 15504023779) (lf 3457353)) (node (lf 6375858207) (lf 140200551866543) (lf 128108608430249) (lf 3473785))) (node (node (node (lf 78582687194285503361908741) (lf 94569274638376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 5704933395) (lf 8389615725)) (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 1827037) (lf 3211553)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 16711590057) (lf 130307497435301) (lf 3473749)) (node (lf 35736342700049) (lf 46734143692805) (lf 68727060930667) (lf 11543085063))) (node (node (node (lf 1630343) (lf 17047027752) (lf 1630343) (lf 1630343)) (lf 26940786663433) (lf 990910679573217476) (lf 70926889590897)) (node (node (lf 46732801122323) (lf 15435874368) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 14832803997) (lf 3244331)) (node (lf 14563877013) (lf 102816283967642) (lf 131407143526567) (lf 3375461)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 62129856929839) (lf 1835015))) (node (node (node (lf 110511187435657) (lf 17047060524) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 48934106603593) (lf 3490053)) (node (node (lf 99516071190661) (lf 136352864600136) (lf 99516071190661) (lf 99516071190661)) (lf 12282388643) (lf 123710025212113) (lf 3277119)) (node (lf 2214830101) (lf 8389042221) (lf 57731273269289) (lf 3342703)) (node (lf 29139809902597) (lf 99135754527527676485877768) (lf 974947) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 647239) (lf 2039929)) (node (node (lf 95668115996806) (lf 117659958689846) (lf 95668115996806) (lf 95668115996806)) (lf 4228243499) (lf 123709622493385) (lf 3277077)) (node (node (lf 84023517546408279781031942) (lf 125358687682646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512784544503480342) (lf 1876069) (lf 3195211)) (node (lf 14966595743) (lf 1144019320927797406) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 11074183301) (lf 11274813480) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 14295916691) (lf 14020102025499227553884)) (node (node (lf 82814444134824463330082835) (lf 126456320278586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 1826971) (lf 3178789)) (node (node (lf 48929945346057) (lf 17047519332) (lf 48929945346057) (lf 48929945346057)) (lf 136351657132184) (lf 1062977070777794724) (lf 3408215)) (node (lf 123705863954589) (lf 97926681079912863791333380) (lf 62129722662989) (lf 12214255623))) (node (node (node (lf 40134925950981) (lf 11543248940) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 990910679573102740) (lf 3162371)) (node (node (lf 46732801155093) (lf 2080832) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 139103322218653) (lf 3391797)) (node (lf 1270031589472165906) (lf 8389140539) (lf 1071984270166769830) (lf 3506533)) (node (lf 15235063971) (lf 126457260597382) (lf 16040902830) (lf 15436144742))) (node (node (node (lf 7379454317793297612932) (lf 109963242962996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 48934106505241) (lf 3178761)) (node (node (lf 117108525670533) (lf 14362001487) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 1013431976714764448) (lf 3440961)) (node (lf 720662262378037388) (lf 1564735) (lf 66527500738633) (lf 3457393)) (node (lf 55528894275589) (lf 128107668906183) (lf 1007699) (lf 10201194520)))) (node (node (node (node (lf 89070240841860) (lf 117658213859356) (lf 89070240841860) (lf 89070240841860)) (lf 8412490009117514285188) (lf 62127843418185) (lf 1693419988264484952)) (node (node (lf 5435957257) (lf 12214730806) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 119311307448473) (lf 3408153)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 13134568226422340206660) (lf 3342667)) (node (lf 14966579351) (lf 4362477601) (lf 1117020815994978472) (lf 3473789))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 1744981) (lf 16980476124)) (node (node (lf 14161191059) (lf 17047175226) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 68725718556749) (lf 3309863)) (node (node (lf 10330573015638421454868) (lf 17047535718) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 94905178124557991190806554) (lf 108203214782563847118798918) (lf 3277149)) (node (lf 123705863938193) (lf 125908377182341) (lf 68726792429645) (lf 524295))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (lf 15637749925) (lf 103367511405016791359471638) (lf 3252619)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 15101321431) (lf 3359031)) (node (lf 102814874558611) (lf 8389091357) (lf 66527500755045) (lf 3457383)) (node (lf 8338730055520019054755) (lf 44535120453641) (lf 70926084186161) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 15033860148) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125925) (lf 66526426865689) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 917583) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148170917) (lf 1859683) (lf 3178821)) (node (lf 990879889489035404) (lf 35738356211743) (lf 66528037642281) (lf 3391859)) (node (lf 88255274414894044026257412) (lf 8560262138234951729288) (lf 679987) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 10469900316) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 15034097864) (lf 8389615723)) (node (node (lf 11879456909) (lf 12482773050) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 8265118743802991411352) (lf 3522841)) (node (node (lf 7896026202252887867526) (lf 1835120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282306713) (lf 130307766132963) (lf 3342673)) (node (lf 35736342749209) (lf 680003) (lf 7449960491) (lf 10469212167))) (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 12544200349672429731908) (lf 17114710206)) (node (node (lf 1220629) (lf 14227767360) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 15101305045) (lf 3424553)) (node (node (lf 10268893333) (lf 138555109113976) (lf 10268893333) (lf 10268893333)) (lf 855786745484361882) (lf 131407277777123) (lf 3318163)) (node (lf 1008894837821505680) (lf 125358554259588) (lf 15906668716) (lf 1105999))) (node (node (node (lf 110510650499205) (lf 126455380754476) (lf 110510650499205) (lf 110510650499205)) (lf 10994520702001000833058) (lf 972895731106496662) (lf 3326211)) (node (node (lf 117110136283283) (lf 117661166649416) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 123710025162911) (lf 3522871)) (node (lf 12550660251) (lf 4362444829) (lf 62129454243913) (lf 3211631)) (node (lf 55528088969251) (lf 99135754527527676485877828) (lf 111225344864161882050265136) (lf 92369177608216))) (node (node (node (lf 647215) (lf 136351522422836) (lf 647215) (lf 647215)) (lf 1062946280693907596) (lf 136903762043093) (lf 3260687)) (node (node (lf 47830433718291) (lf 117661971955796) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 7181492323) (lf 3227975)) (node (lf 6375612447) (lf 11732412989545260630046) (lf 128108608659657) (lf 3375481)) (node (lf 99517413499043) (lf 876623) (lf 1728691) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 6241755205) (lf 7986798679)) (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 136903762043081) (lf 3490067)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 11437512784544503578662) (lf 15369789603) (lf 3490121)) (node (lf 10805829787) (lf 140200551866527) (lf 136904835899593) (lf 3506553))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 5839151123) (lf 8389615709)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 1810643) (lf 3277089)) (node (node (lf 13745439023113) (lf 15301738596) (lf 13745439023113) (lf 13745439023113)) (lf 16711590041) (lf 1062977070778040484) (lf 3490133)) (node (lf 10625473221738958618640) (lf 55531042086981) (lf 68726792478821) (lf 11543830572))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (lf 57727112241161) (lf 990910679573217428) (lf 70926889590849)) (node (node (lf 46731190542357) (lf 917568) (lf 46731190542357) (lf 46731190542357)) (lf 97318457376912) (lf 16980353181) (lf 3309867)) (node (lf 14563942553) (lf 4362559541) (lf 1071984270166999238) (lf 3391845)) (node (lf 3422904355) (lf 98531217821735768159698950) (lf 62129856897071) (lf 1835143))) (node (node (node (lf 110512261177481) (lf 100067638165556) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431523) (lf 66526426882133) (lf 3514795)) (node (node (lf 117108257235077) (lf 138551887888456) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 123710025179297) (lf 3350935)) (node (lf 6241394717) (lf 8389042205) (lf 66528037642341) (lf 3375473)) (node (lf 55528894308389) (lf 99135754527527676485861384) (lf 974931) (lf 10201071640)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 778319) (lf 13872528070710259417176)) (node (node (lf 1187857) (lf 15033876534) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 136904298930389) (lf 3211543)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 12819292327) (lf 59930162520133) (lf 3244363)) (node (lf 10671579287) (lf 4362592305) (lf 1117020816129425576) (lf 3391869))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 1761491) (lf 16980476124)) (node (node (lf 10134659219) (lf 12483166266) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 1728667) (lf 3195173)) (node (node (lf 18143619751945) (lf 15435956326) (lf 18143619751945) (lf 18143619751945)) (lf 136351657033880) (lf 1892455) (lf 3473751)) (node (lf 123705863954585) (lf 125908377215173) (lf 62129722662957) (lf 12214919222))) (node (node (node (lf 22541666230281) (lf 11543273516) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 1761367) (lf 3187075)) (node (node (lf 46732801122309) (lf 14227767363) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 139103053717661) (lf 3473717)) (node (lf 1270046982769180699) (lf 3959857181) (lf 1071983720075411622) (lf 3539301)) (node (lf 11476983971) (lf 126458200121478) (lf 17047609518) (lf 1106032))) (node (node (node (lf 9887797121271134814221) (lf 12080242740) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 97318390292621) (lf 66526426882073) (lf 3211529)) (node (node (lf 117110136348821) (lf 1835087) (lf 117110136348821) (lf 117110136348821)) (lf 3557187621) (lf 1013431976714698912) (lf 3473729)) (node (lf 990879889489084564) (lf 35738356244535) (lf 66527500738601) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 128107132035209) (lf 1007667) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 15033663516) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 62127843385361) (lf 1693423836756508760)) (node (node (lf 3288604689) (lf 136351656640566) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 136904298930377) (lf 3424537)) (node (node (lf 118209782210711) (lf 17047404630) (lf 118209782210711) (lf 118209782210711)) (lf 12282405033) (lf 13134568226422340206628) (lf 3178833)) (node (lf 8191210140627843104918) (lf 11806492703664705503264) (lf 7449976939) (lf 3383707))) (node (node (node (lf 73735) (lf 117659019165736) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 51132995625029) (lf 16980476124)) (node (node (lf 10403111059) (lf 548928) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 51132995575837) (lf 3326247)) (node (node (lf 10330573011789929414664) (lf 16643981424) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015911276699) (lf 108203214782563847118798886) (lf 3162463)) (node (lf 123705863905425) (lf 116561655931012) (lf 68726792429613) (lf 1105984))) (node (node (node (lf 79791760533807327459983364) (lf 117659287601196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15637815465) (lf 103367511432038939215052822) (lf 3260675)) (node (node (lf 117108257235091) (lf 2080835) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 17114603743) (lf 3408183)) (node (lf 10537361555) (lf 4362510381) (lf 57731273498697) (lf 3539303)) (node (lf 1351717) (lf 44535120437257) (lf 62129722499121) (lf 2080775))) (node (node (node (lf 94567664820356) (lf 125356405981236) (lf 94567664820356) (lf 94567664820356)) (lf 130303739125901) (lf 66526426767385) (lf 3162383)) (node (node (lf 1237015) (lf 16643981391) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 6913040483) (lf 3195205)) (node (lf 2214846491) (lf 34638576148527) (lf 62129453998121) (lf 3506547)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 13651140118577370775602) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 14027391120) (lf 8389615675)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 9150562459341049888920) (lf 3195163)) (node (node (lf 7896026205551489900678) (lf 16644833400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16711606441) (lf 130307497681093) (lf 3375445)) (node (lf 18143888220177) (lf 811075) (lf 109412288176133265261609002) (lf 10470088732))) (node (node (node (lf 1122439) (lf 11275206696) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 12544200349672429731860) (lf 17114579134)) (node (node (lf 29138736029715) (lf 14362001472) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 16980386013) (lf 3457321)) (node (node (lf 14563877015) (lf 17047683192) (lf 14563877015) (lf 14563877015)) (lf 104466155454634) (lf 128108608643271) (lf 3342687)) (node (lf 1008894837821472912) (lf 1630279) (lf 16913375404) (lf 14228185172))) (node (node (node (lf 110511187370117) (lf 11543642156) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 999917878962077846) (lf 3350935)) (node (node (lf 86321931657349) (lf 15034024008) (lf 86321931657349) (lf 86321931657349)) (lf 12148170915) (lf 140202833862815) (lf 3359035)) (node (lf 12550627475) (lf 8389140525) (lf 62129454243881) (lf 3244399)) (node (lf 29140078370853) (lf 99135164195684672269221896) (lf 111225898279995991730552880) (lf 94568200896536))) (node (node (node (lf 9961593105864873607174) (lf 138550545711156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 119311441764505) (lf 3293455)) (node (node (lf 30238650343447) (lf 15034122324) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680295) (lf 6913024035) (lf 3342663)) (node (lf 2080595991) (lf 105015911309487) (lf 128108608659625) (lf 3408249)) (node (lf 125906229436579) (lf 1486246156383649858) (lf 15168323762) (lf 17046896664))))) (node (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 7315628109) (lf 7986798647)) (node (node (lf 1433735) (lf 12214460470) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 119311441666201) (lf 3522835)) (node (node (lf 47832447049751) (lf 17047388244) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578646) (lf 15504007331) (lf 3539273)) (node (lf 10805829783) (lf 140200551833775) (lf 136904835899561) (lf 3539321))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 14430150867) (lf 8658067549)) (node (node (lf 1204243) (lf 15033909306) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 1810587) (lf 3359011)) (node (node (lf 48929945346069) (lf 136354743648356) (lf 48929945346069) (lf 48929945346069)) (lf 16711491737) (lf 1044961022799544484) (lf 3539285)) (node (lf 10625612834976808796176) (lf 55531042021381) (lf 59930565189677) (lf 12080021511))) (node (node (node (lf 22541666164741) (lf 100067101294636) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 972894631594852500) (lf 70926889525313)) (node (node (lf 29138736029701) (lf 16643981376) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 139103322218709) (lf 3309873)) (node (lf 7969714099905612644488) (lf 4362559533) (lf 1071984270166999206) (lf 3424613)) (node (lf 87650737709102135901454371) (lf 127008023060679) (lf 13503516619794991923246) (lf 15301640199))) (node (node (node (lf 110512261243017) (lf 102266661453876) (lf 110512261243017) (lf 110512261243017)) (lf 95669055742114) (lf 48934106603545) (lf 3547567)) (node (node (lf 117110136316053) (lf 17047289928) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 1013431976714764496) (lf 3375425)) (node (lf 86322065875085) (lf 8388976669) (lf 62129454227529) (lf 3408241)) (node (lf 55528088969221) (lf 114912455614661) (lf 974899) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 909391) (lf 1693423836756623464)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 123709622493337) (lf 3227927)) (node (node (lf 118207768879251) (lf 14362214486) (lf 118207768879251) (lf 118207768879251)) (lf 12819292311) (lf 55531981545509) (lf 3260747)) (node (lf 12819095707) (lf 4362592289) (lf 1049465172316979368) (lf 3416479))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 127005338427555) (lf 14430134419) (lf 2072812)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 122060556353690) (lf 3309861)) (node (node (lf 48930482233353) (lf 136354877866086) (lf 48930482233353) (lf 48930482233353)) (lf 136351522816152) (lf 61029808365607) (lf 3490135)) (node (lf 88521223381137) (lf 117111478853765) (lf 68727060930637) (lf 12482723847))) (node (node (node (lf 40133852274697) (lf 109962706092076) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 14362001475) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 1826911) (lf 3506485)) (node (lf 102815008792731) (lf 8389091381) (lf 1908841) (lf 3359079)) (node (lf 15235080355) (lf 1646665) (lf 70926084202605) (lf 16644104312))) (node (node (node (lf 86321394720901) (lf 116560312827956) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577771) (lf 66526426865737) (lf 3227913)) (node (node (lf 117110136283269) (lf 15301640271) (lf 117110136283269) (lf 117110136283269)) (lf 3557072917) (lf 1013431976446263456) (lf 3522881)) (node (lf 990879889489084556) (lf 35738356244511) (lf 57731139051561) (lf 3539313)) (node (lf 88255274414894044227608610) (lf 8560262142083443769540) (lf 811091) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 12396576851988690042896) (lf 16712016089)) (node (node (lf 5436088337) (lf 138550679928886) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 123709622395033) (lf 3473689)) (node (node (lf 6715326495144419672198) (lf 15302656100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405017) (lf 13134550210374361710628) (lf 3211601)) (node (lf 1318945) (lf 565315) (lf 7449960547) (lf 10200743943))) (node (node (node (lf 188423) (lf 15033761832) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 46734814781461) (lf 140203773386943)) (node (node (lf 14161207443) (lf 13422362688) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 68725718556701) (lf 3375401)) (node (node (lf 10330573015638421454856) (lf 16912449648) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015911211163) (lf 108203214755541699262988326) (lf 3211615)) (node (lf 725166411895472272) (lf 125357748953220) (lf 139104127590573) (lf 1105987))) (node (node (node (lf 79791760605864921497911300) (lf 15033794604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 999917878962176198) (lf 3285391)) (node (node (lf 99516339626131) (lf 13422420040) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 15101321375) (lf 3473719)) (node (lf 12550643867) (lf 4362510365) (lf 57731273498665) (lf 3359083)) (node (lf 24741763391523) (lf 57729259970569) (lf 111225898279995991999184976) (lf 2080903))) (node (node (node (lf 647185) (lf 126455917625396) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 123709622509781) (lf 3211535)) (node (node (lf 17044108140563) (lf 16912449615) (lf 17044108140563) (lf 17044108140563)) (lf 12148056213) (lf 7181475939) (lf 3227973)) (node (lf 2214846487) (lf 34638576148511) (lf 66527500509225) (lf 3539315)) (node (lf 99517145063587) (lf 8560262142083443753096) (lf 1859795) (lf 10201464856)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 1728595) (lf 8255266875)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 9150593986187843141784) (lf 3277083)) (node (node (lf 7896026205551422750854) (lf 16913268860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711606425) (lf 125909316706469) (lf 3391829)) (node (lf 35736342732825) (lf 1613893) (lf 1941613) (lf 11274616839))) (node (node (node (lf 1237127) (lf 136350717116456) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 12544182333624451366932) (lf 140203706269886)) (node (node (lf 46730922074131) (lf 1835072) (lf 46730922074131) (lf 46730922074131)) (lf 91882494649641645491191824) (lf 15101304989) (lf 3506473)) (node (node (lf 10805780629) (lf 17047715964) (lf 10805780629) (lf 10805780629)) (lf 104466155454618) (lf 131407277777095) (lf 3514795)) (node (lf 1008894837687255184) (lf 56630687899719) (lf 1957999) (lf 14362001415))) (node (node (node (lf 110512261111941) (lf 136350985551916) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609451) (lf 999917328870719638) (lf 3416479)) (node (node (lf 99516339658901) (lf 125357748158536) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 17114587351) (lf 3326269)) (node (lf 837756402579759250) (lf 8389140509) (lf 66527500755017) (lf 3285391)) (node (lf 24741763391493) (lf 99135754491495030974873608) (lf 111225898279994892218925104) (lf 98966247473176))) (node (node (node (lf 1187975) (lf 17047126068) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 123709622509769) (lf 3326223)) (node (node (lf 47830836387863) (lf 125358553464916) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 7181459491) (lf 3408201)) (node (lf 4228112407) (lf 105015911309471) (lf 136904835915977) (lf 3424633)) (node (lf 99517413531813) (lf 5436448837) (lf 8121147495) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 10469507100) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 663631) (lf 7986667575)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 136903762043033) (lf 3178773)) (node (node (lf 84023517438318590189256710) (lf 15034138710) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437512780695877238806) (lf 126459139874978) (lf 3162443)) (node (lf 12819112095) (lf 140200551833759) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 13221601413) (lf 102265856147496) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 1745107) (lf 8389501021)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 1827027) (lf 3391779)) (node (node (lf 18143619768329) (lf 138553766936676) (lf 18143619768329) (lf 18143619768329)) (lf 100067639099544) (lf 1062975421309026468) (lf 3359063)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 68727060930661) (lf 12080701492))) (node (node (node (lf 40133852209157) (lf 102266124582956) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 990909030104334484) (lf 70926621089857)) (node (node (lf 46730922074117) (lf 16912449600) (lf 46730922074117) (lf 46730922074117)) (lf 3691421747) (lf 123709890928797) (lf 3375413)) (node (lf 1269787) (lf 4362559517) (lf 1044962122311188646) (lf 3457381)) (node (lf 11208532131) (lf 117661167575174) (lf 140203773452463) (lf 15301927012))) (node (node (node (lf 6198790635083801870468) (lf 12080119860) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102266259726498) (lf 66526426882121) (lf 3383707)) (node (node (lf 99516339626117) (lf 14227767375) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 8302034753247350751392) (lf 3408193)) (node (lf 88521223348365) (lf 11658630516849915559964) (lf 62129454227497) (lf 3441009)) (node (lf 55528357404677) (lf 114912455614601) (lf 1007715) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 1712209) (lf 1693423836756623448)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 136903762026697) (lf 3375385)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 59930162274341) (lf 3293515)) (node (lf 12819095703) (lf 35738356162593) (lf 1117020816129196200) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 11274936360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 1728659) (lf 2072796)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 26941055115281) (lf 1810525) (lf 3162407)) (node (node (lf 10330320810210796666888) (lf 138553901154406) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 56631493189671) (lf 3539287)) (node (lf 123705863938201) (lf 125907571875973) (lf 68727060930605) (lf 12483354682))) (node (node (node (lf 40134926016521) (lf 11543371820) (lf 40134926016521) (lf 40134926016521)) (lf 11342766245) (lf 103367511432038939215151126) (lf 3227907)) (node (node (lf 86321931657363) (lf 1835075) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 192420910841886) (lf 3522869)) (node (lf 10671595675) (lf 8389091373) (lf 62129454243941) (lf 3408231)) (node (lf 15235113123) (lf 40136939708425) (lf 62129856946257) (lf 16912449543))) (node (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 48933972287513) (lf 3326217)) (node (node (lf 6641530511650192507012) (lf 15435874383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 1013430876934635680) (lf 3547567)) (node (lf 990878240020267148) (lf 35738356211759) (lf 66528037642313) (lf 3359091)) (node (lf 88255274378863047984037892) (lf 7969930299079227113608) (lf 811059) (lf 15033630744)))) (node (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 123709085524113) (lf 16712007896)) (node (node (lf 10805715085) (lf 17047142454) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 136904298930329) (lf 3490073)) (node (node (lf 7895918115861830975622) (lf 15436873830) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711606453) (lf 13134568226422339960868) (lf 3244369)) (node (lf 35736342749213) (lf 581699) (lf 8255299691) (lf 10201653272))) (node (node (node (lf 319495) (lf 125355600674856) (lf 319495) (lf 319495)) (lf 8486322024707362447494) (lf 51132995510293) (lf 17114710238)) (node (node (lf 7748434236364146507923) (lf 647232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 1567320846287601692) (lf 3408169)) (node (node (lf 10330573015638421438472) (lf 2080880) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 102816351084699) (lf 108203214782563847118569510) (lf 3277151)) (node (lf 1008894837821505688) (lf 1026937276696404100) (lf 16913375460) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 125355869110316) (lf 84122371432581) (lf 84122371432581)) (lf 58827831861283) (lf 999917878962176150) (lf 3293443)) (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 140202833862871) (lf 3506487)) (node (lf 102815008776339) (lf 8389140533) (lf 66528037642343) (lf 3457387)) (node (lf 29139809902627) (lf 48933703852041) (lf 111225898279995991999184944) (lf 85772107743256))) (node (node (node (lf 647199) (lf 12080513076) (lf 647199) (lf 647199)) (lf 1062946280693907620) (lf 119311441764553) (lf 3244303)) (node (node (lf 30238247673875) (lf 2080847) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 6778806307) (lf 3211591)) (node (lf 4228128799) (lf 11732417495893935505438) (lf 136904835916005) (lf 3252619)) (node (lf 125905424130211) (lf 647245) (lf 1859763) (lf 136349643374616)))) (node (node (node (node (lf 4630814725) (lf 17046929436) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 5839167571) (lf 2072701)) (node (node (lf 11879587985) (lf 12482895930) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 9150593986187708924056) (lf 3178785)) (node (node (lf 1253401) (lf 2080992) (lf 1253401) (lf 1253401)) (lf 12148088985) (lf 130307766132933) (lf 3424597)) (node (lf 35736342732817) (lf 55531042054213) (lf 62129722712165) (lf 11275395112))) (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 12544200349672429617172) (lf 140203706269886)) (node (node (lf 46731190509587) (lf 15301640256) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 16980353237) (lf 3522857)) (node (lf 10268876937) (lf 104466155389082) (lf 131407277777063) (lf 3228003)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 62129856929895) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 138550008840236) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664867) (lf 1777753) (lf 3482023)) (node (node (lf 117108525703317) (lf 13422690376) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 17114587295) (lf 3244351)) (node (lf 1286173) (lf 3557138461) (lf 66527500754985) (lf 3309935)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 1007735) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 136904298930391) (lf 3358995)) (node (node (lf 47832447000599) (lf 14227996756) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 6375596055) (lf 140200551866551) (lf 136904835915945) (lf 3449251)) (node (lf 95119098552453) (lf 6241787981) (lf 8121147479) (lf 94568469331996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24fe44685631121 0x22424a0c3ab0881 0x236a4a1c88f0aae 0xc124a2c90708ce) (w 0x14ca4a3c44f0be2 0x2224a4c2210b86 0x1b224a5c1b10352 0x253e3bd894d8f1a)) (q (w 0x1e2c4a8c78d0ef5 0x193c3bb870a92a7 0xbda4aac00307f6 0x1e3438e49578172) (w 0x1bb633286ec92b3 0x1d1a4adc42b08b9 0x257e365895d8ed6 0x193e00186510c9d))) (q (q (w 0x1ec32687890ce9 0x1dfc37446518006 0x141a4b1c77d12c3 0x1e4c36849658392) (w 0x1d363c9874c92cf 0x1de24b4c42f0bf5 0x1e343c5496b92ce 0x198e33187228f17)) (q (w 0x19f2391c39d0879 0x1bec32dc07b0cb6 0x14cc2f783068cfb 0x3ac17b496d8c0a) (w 0x19cc3c3866892df 0x17ca334c07b00aa 0x199c20e876f8ede 0x25c60d980888ccf)))) (q (q (q (w 0x110a4b9c3b30a49 0x1b324bac0d30852 0x1e3434846cd8cc6 0x25e6212845492ef) (w 0x23624bdc6650d9d 0x874299497d88d6 0x260621385fa92ff 0x422e5c2a10b95)) (q (w 0x424c1c0d901da 0x1de24c2c1fb041e 0x15ec2a249878e9a 0x1dfc3be49898a02) (w 0x1b6633286d88efb 0x11624c5c0d90021 0x132c317498d884a 0x264625f862e931f))) (q (q (w 0x1c224c9c4c70885 0x1ec1fd86750f12 0x1b443c9868e932b 0x17ea4cbc1310da3) (w 0x259c35a49998a06 0x26762bb86169337 0x20a24cfc4d70c6d 0x1ebc00849a1863e)) (q (w 0x1d163bf87449347 0x424d2c429016d 0x1eec04449a781a6 0x26ae2ab860c9353) (w 0x183a4d6c3251189 0x26c632389af88c6 0x215a4d9c31f10cd 0x16d431949b583fa))))) (q (q (q (q (w 0x26e64ac877a936f 0x16d431649bb887a 0x1a6e3c4869a937b 0xe4a4dfc4af0c61) (w 0x107c21e496392c6 0x11124e1c4631383 0x269e2fa8503134e 0x110a4e2c3b907e1)) (q (w 0x1e343a149c7884e 0x14924e5c7651393 0x1d0a4d3c3ab134e 0x197c36549cd92a2) (w 0x1d1c3b58720939f 0xbbc4af851493a3 0x13cc2a8851492bf 0x275616382ee93a7))) (q (q (w 0x14924ebc97b05dd 0xdac45249d98756 0x34c214844493b7 0xeac4d381f70022) (w 0xf1422c40d38922 0x269e32388768923 0x18344eec65f0f01 0x277e4e987478e8e)) (q (w 0x148a4dfc59d137d 0x278e10589e18b6a 0x27524f2c1f905ed 0x279e300860d129e) (w 0x2224f4c4d708b5 0xb9400849eb8532 0x134c27449ed85ce 0x27c61b4833c93df)))) (q (q (q (w 0x27ce1a9835710bd 0x1fe24fac26304ed 0x1b3421e49f786ae 0xd4c1a188468d9b) (w 0x27ee323891893f3 0x22f2069c58701a5 0x17fc48349fd835e 0x2806264862e93ff)) (q (w 0x27aa501c7ef0ff2 0x27ae19e8341030e 0x6bc0a24a058306 0x28261318340940f) (w 0x18ca505c4d709d1 0x5340444a0d8986 0x284626b863a941f 0x222509c4d71191))) (q (q (w 0x247a50ac3810706 0x6ac0c481870c76 0x285e1ad88548313 0xd144574a19923a) (w 0x28761bd833a9437 0x148a384c70907f5 0x9840444a1f8a06 0x288e1e2845c9443)) (q (w 0x2872507c261141d 0xdf419e4a1d84c2 0x289650e8089029a 0x281a513c2630675) (w 0x1dfc38f4a07892a 0x15d4309471f8f1e 0x6b40d380889453 0x28b620f844e9457)))))) (q (q (q (q (q (w 0x28be047808d0725 0x6de0db807f0379 0xf1424885f50a8d 0xcf4254863e837b) (w 0x28ce3c4864c9463 0x124251ac4f30a25 0x1c1c1fd4a37821e 0xf144bc464b8c96)) (q (w 0x11cc238880b101e 0x11b4405470788be 0x116c21283c5101e 0x1c1c3eb810f08ae) (w 0x191c403470788be 0x135c38386131473 0x180440b88111006 0x1c1e40f85fd0bfe))) (q (q (w 0x28e63068a391031 0x204c51c87071031 0x38e07184448e0f 0x28e640b85571031) (w 0xeac06982070a49 0x15c440a87fd0a02 0x1f5c40788190ac6 0x15343cd846b08c6)) (q (w 0x13841f640d39472 0x10944bc83ab0882 0x1364216845489c3 0x105c1d780890022) (w 0x1f5c03283f307e2 0x8a4270880f08e2 0x1ff42808547044e 0x1e6c2b18571102a)))) (q (q (q (w 0x1961e2845f0a9a 0x134426cc42b08a9 0x2044032881889c3 0x1964098a3901a6) (w 0x2074069c4bb0c5d 0x180451dc60f0c82 0x14042a3822b1006 0x158c2b888150ffa)) (q (w 0x204c383854d1032 0x1c1c51c870700ca 0x20442ff8a3a9473 0x20642ab8817078a) (w 0x1c1c03288131472 0x81c1d8852480cb 0x202c2b788189473 0x17ea032c70700ca))) (q (q (w 0x15e42924707884a 0x1b8251dc5010756 0xde4370c6790eba 0x1e4c3934a3d80f6) (w 0x155410e82468e4f 0x181410e8302947f 0xf142bc85469483 0x11cc3094a438a02)) (q (w 0x6ae0d58970948b 0xf642de83bb0a95 0x258434949718bb6 0x291e1d7852492c3) (w 0x1e0c34bc73d0d2d 0x292e30981311493 0x11cc5228a490265 0xdcc1814a4980a2))))) (q (q (q (q (w 0x19543864a4d8432 0x28dc44b465587f6 0x1c362fe86011262 0x11b4527c55d0c21) (w 0x32421e4a518bfa 0x29562bd852294a7 0x4da52bc5fd1261 0x296e2378a5980a2)) (q (w 0x10fa52ec5830c2d 0xe7c4e04a5f873a 0x298e2f6843c94c3 0x159428b4a658a2a) (w 0x13cc2884a67873e 0x29ae4e486b694d3 0x1a524bbc9770e39 0x2992536c6bb0ed6))) (q (q (w 0x184a38ec71d0e86 0x191c49b47438c8e 0x1c2e38583fa94df 0x10f2538c601112d) (w 0x17842f1851513a2 0x1c7432e877b0c22 0x1c7610582f68cbb 0x10ea35cc77f0d71)) (q (w 0x17fc20f86111372 0x29d64b5861094e7 0x1ec38987870ce5 0x197e32f86ba94ef) (w 0x185a4eec9dd0d75 0x19d403d4a798afa 0x199633286988ceb 0x1a66177894f0c25)))) (q (q (q (w 0x14d2349c77f0d25 0x181c182494f877a 0x273c35d4a7b81fe 0xbbc2f8843a8d77) (w 0xe742ce8526939f 0x29a61cf8a6894fb 0x194253fc1e313a9 0x10ea540c0fb01ee)) (q (w 0x27442884a838bd2 0x11841cf843d150b 0x32409b4a87883e 0x2a2e1b483109513) (w 0x1114546c5f905ed 0x109423b8442951f 0x2a4e16383069523 0x155451f8a6b0a25))) (q (q (w 0x159c1264a6b89e6 0xb6417b4a9583c6 0x2a662128444952f 0x2322388c71107f5) (w 0xd544644a9b86ae 0x1d3435a4a9d903e 0x10ac22c4a9f8a6a 0x2a8e251862e9543)) (q (w 0x10e2552c5050bf5 0x1ddc33649b99372 0x2a9e07b81328cdb 0x182a554c0ff0265) (w 0x1bd2555c5ff0ac6 0x192400146f58eee 0x6b40b846498f0e 0x5440b54aad80de))))))) (q (q (q (q (q (q (w 0x2ac613181d0955f 0x230a559c26304e9 0x1ebc0444ab58c82 0x2ae6250863a956f) (w 0x190455dc5710c19 0x2afe20f8450957b 0x28a560c5e90871 0x1c9c3bc405f80be)) (q (w 0x2b1620b84ec9587 0xe1e1c283870111 0x2b1e3cf85750f6d 0x2b2625184a108a9) (w 0x1452565c41f0875 0x201a566c5ed086a 0x2b3e45e8363097a 0x1aee17786bb048d))) (q (q (w 0x107c23189b90c1d 0x2b4625e88049373 0x2222569c06f02d1 0xcf256ac5ff0c02) (w 0x283c13c4ad7894a 0x2b6e231890695b3 0x215a56ec2c71481 0x1d7433c4adf83c6)) (q (w 0xddc370807a8cf3 0x1b8615482b906ef 0x84c10e8a4310b1 0x2b8e1e2845a95c3) (w 0x176a355c7890d55 0x1a7a572c40f0b7a 0x236a573c6730f0e 0x2b9c03d4ae988da)))) (q (q (q (w 0x2bae2b4861095cf 0x2bb616f837f15ad 0x2892577c2630021 0x155c3054a2585be) (w 0x254c3144af18bfa 0x2bce1c388c892a7 0x232257ac10f08b5 0xd8c4034af786fe)) (q (w 0x2bee26b863e95f3 0xc4257ec641126d 0x1fb257fc03d007e 0x2322580c46308e2) (w 0x5540b54b03942a 0x5b419a8274960b 0x2e40e989d4960f 0x2c0c0378aad160e))) (q (q (w 0x183c3c286ef0d9e 0x27f430087b3159e 0x13a450988ba9613 0x2262509c45f08c6) (w 0x284c5848b0b869a 0x220456788bd13fa 0x27b41a04a13956a 0x5b413580711613)) (q (w 0x5b20c3c187031a 0x1bc04f8b0d82aa 0x1ecc0c3c1870112 0x284c5678b0b052a) (w 0x2c3e21780b69427 0x440a680cf0216 0x98413189ed0112 0x42e13e827700e2))))) (q (q (q (q (w 0x42a588c0b91609 0x2aca085c27d00de 0x36c4ea801103a6 0x1bc55680b9019e) (w 0x5b450782749567 0x2c4e4f6833a941f 0x283c58ac07104e6 0x80420b8a0f8216)) (q (w 0x20a427788b5117e 0x2af422f846d0ac6 0x2c5e3d9860f0c1a 0x2acc46186c912a2) (w 0x22f430087b3159e 0x1b3c58882ee8d93 0x230c58b87850dde 0x22f43648a0f03a6))) (q (q (w 0xb1c30087b3159e 0x33c06d8aee8d93 0x9e60378aad04f2 0x2c4a4a8cad902d9) (w 0x9e44a8807104de 0x27b4513410b8216 0x9e606780db0022 0x2ad458589fd0d91)) (q (w 0x2b3c13c81708d93 0x1c458942798f66 0x27f413c426b84d6 0x9e63d986c904d6) (w 0x2c2a364c7930edd 0x9e64408a1304f2 0x74c583806f1605 0x1e1437786cf13aa)))) (q (q (q (w 0x18043d98acf0c1e 0x1f8c55a80c908e2 0x252c1c088c88edf 0x1dbe3d9876f117a) (w 0x2b3c3b78295030d 0x54419e41878f66 0x1dbe00889ed052b 0x9dc13e826300e2)) (q (w 0x9844a588bc92a3 0x2c5413a8b0d141f 0x1b3c4ea81d312a2 0x2b3c30787850dde) (w 0x32423886010f66 0xcfa509cab50fc6 0x9ea19fc26d02aa 0x27540e9833f141e))) (q (q (w 0x183c3c286ef0d9e 0x9ac06484710c02 0x9ac5868ab50f66 0x1ecc56781871426) (w 0x220413c8b0b0fc6 0x9e657b818795f2 0x42c19fcb151619 0x2be43d98acf04f2)) (q (w 0x42c4fe8af88217 0x544078410b9616 0xa60b8816d0052 0xdf4044806f160e) (w 0x10c41748b0b06f6 0x42c0c387b3159e 0xcfe19f895081e3 0xa413781550671)))))) (q (q (q (q (q (w 0x3c458582df067e 0x10c41748363100e 0x42c0c387b3159e 0x22f40d88af28053) (w 0x201c01481870f66 0x55419e402986c6 0x201c01482df01e3 0xa6585818706c6)) (q (w 0x742085c2791615 0x9ac58642798a06 0x42c56787b30052 0x2262085caf91616) (w 0x61c3d9834d144a 0x2be4014810b013e 0x42e3c986da8053 0x61e3c0895d0a2d))) (q (q (w 0x922135c4cd0c7d 0xe7c1ef4339843a 0xdee1338274867f 0x24621bec64d0005) (w 0x16f431f464d8ae2 0xc519868a8d9f 0x19e633c807a8db7 0x254620f80ff089d)) (q (w 0x13aa4fec4f30a65 0x1a2507c63d15ca 0xf408c40698076 0x284e56d88fa8233) (w 0x8ca11cc03f0471 0xfc11a4233807e 0x8de01f8236846b 0x45208dc03d0235)))) (q (q (q (w 0xf408e4115807a 0x45e01e8116823b 0x41a033c03b00cd 0xd40844107806a) (w 0x105620384148213 0xf021dfc039077d 0xe41e143c18072 0x14e01980528787)) (q (w 0xe9a02ac03300a9 0x102c26743a7872a 0x171620685c4899f 0x13fa1d4c3950751) (w 0xdc11144ff8736 0x89601b82248447 0x28724f2c2db13c9 0x154451a4a1d85be))) (q (q (w 0x252630289489467 0x2a224d8c5ff1361 0x11944a84a3588e2 0x19a6019866892a3) (w 0x2a02539c46314e5 0xadc3704a81806a 0x196632c80028dc3 0xa329c6530005)) (q (w 0x198401040038cae 0x195e33b807a8043 0x1ea330c67300f5 0x1a04054407b8cf6) (w 0x19de34180a88ce7 0x2a233dc67f0151 0x1a9c0e240a98d0a 0x71635281c48cff))))) (q (q (q (q (w 0x13fa1fdc70f07f5 0x1d5c2cd44ff8e7e 0x166e3aa859a8d03 0x17ca341c7710be5) (w 0x1dcc2f946858eea 0x19ee3c9867a8be7 0x166a0e2c7930389 0x1dac380459b8f26)) (q (w 0x1a9e3b587508d4b 0x1a02380c76b0ed1 0x1cf438146818ed6 0x1c3e39e872c8e07) (w 0x19da010c73d0041 0x1e3433946778e7a 0x19fe3c6867e8ce7 0x1bfa341c78d0d05))) (q (q (w 0x1bbc35f46ff8efe 0x2a637780a88d7f 0x1aba377c7870e65 0x1e1c33046af8f0e) (w 0x19c63c486708cc3 0xdf2379c7890de5 0x1e24384437d8f12 0x1be63bb86f88e13)) (q (w 0x13fa346c7770d19 0x1d7432944ff8eee 0xe39c80028ca7 0xfea03dc73900f5) (w 0x1b8c33743fb8e72 0x1ace37186b28cdf 0x196236ec6e30db9 0xe5c1df46598dc6)))) (q (q (q (w 0xf061cb83c0877f 0xefa1e1c3970785 0x10241e043bf8812 0xf0e20483c28783) (w 0x42371c7b50021 0xc4008472d8082 0x1cce3dc80108063 0x4239cc7b70021)) (q (w 0x1e7c008473d8f46 0x1d463ea80108e7f 0x423aac7c70021 0x1f2400847578f36) (w 0x1da63df80108ebb 0x423b5c7bb0021 0x1ecc00847718f4e 0x1dd63d580108ee7))) (q (q (w 0x423bbc7cd0021 0x1f44008477f8f2e 0x1e263e180108f0f 0x25423c6c7cb0021) (w 0x20c50247938c0e 0x1c36242870c8f37 0x7ba3d1c5751491 0x193c354870b0b62)) (q (w 0x56c00841ef8c92 0x1ed6163830282b7 0x20523dcc2c70609 0x111a3ddc7fd03c6) (w 0x129458449518bf2 0x20dc2d3883a940b 0x269617389a49493 0x1b22544c4f70d91)))))))) (q (q (q (q (q (q (q (w 0xdfc19d4ab389ea 0xb2c3274ad985be 0x11cc3f64adb8592 0x25f43f34ae588ce) (w 0x11cc472497d95ca 0x11ac3f74ae58ff6 0x11ac3b44aef920e 0x16844ca4af38efe)) (q (w 0x2cc08e4af78556 0x77c126411d8316 0xd1c1ac884695f3 0x15dc28089729607) (w 0x1ffc1a28804960f 0x7541244b039606 0xac42ee4b09842a 0x86410a8a809617))) (q (q (w 0x24bc2be88e29623 0x2c561e283ee9627 0x207458bc347115d 0x255e0e989569633) (w 0xcfa58dc3bb08b5 0xb6c3c3433f8ada 0x135c3c98910963b 0x24f448e84e9099a)) (q (w 0x2c7e3fc86d70e1e 0x13a4590c4d71279 0x2c7c53d8911123a 0x2c7e1b582cd0ff2) (w 0x13ac0b8806f0835 0x14409984cd0172 0x244447180ff0f26 0x1c3c48e847f0926)))) (q (q (q (w 0x1fe448186d70d2e 0x11fc48e4b2388be 0x2c7c5918a7b1222 0x240c1b582cd0ff2) (w 0x15f42418616963f 0x2c7c1a3881c9647 0x2c961a2885e963f 0x2c7e31788af163e)) (q (w 0x1334593c7931145 0x22ba594c63b1422 0x3543bb4b2b8686 0xbe41954b2d81ce) (w 0x108421d4b1f963e 0x2cc623f8a0a965f 0x19ee21080f70cf5 0x2a02599c0450491))) (q (q (w 0x2cd609b81310096 0x2cde02885730499 0x1a7412d81490661 0x52603d86790d86) (w 0x17ea12dc59d0c61 0xe7c53241c98392 0x14d259cc56d0d3b 0x1bfc3b34b3b89e6)) (q (w 0x8742aa8b3a967b 0x1be41e04b3b8c0a 0x1bbc34f4b3f8cae 0x12c0bc81a5099e) (w 0x1c3c09981310f26 0x3fc23286d70d2e 0x2c7c31788c68d3f 0x2c7e1dd83d88ddf))))) (q (q (q (q (w 0x2d06266840f09d5 0x14525a1c5bd0bad 0x1c045a14b45873e 0x14042bb85229687) (w 0x272e4e585d6968f 0x204a5a4c7270d1d 0x284443e4b4b833a 0x144a5a6c36910e2)) (q (w 0x134c31d4b4f83be 0x2d4e43e887116a3 0x144a5aac47f1149 0x1b2a5abc4f30aaa) (w 0xcc0994b598d4e 0x76c56f4b5b806a 0x2d762378b3895bf 0x84c5afc0f30621))) (q (q (w 0xbbc2f88a5296c3 0x1d2c3a4897b0cc6 0x1fc1614b638a2a 0x13d42894087810e) (w 0x124c52e4b658b3e 0x2da6508891096cf 0x21ec5b5c343118d 0x225418b8b6d915e)) (q (w 0x1bbe377862f1272 0x1bbc5b7c62f107d 0x2dc61d187088ddf 0x10f25b9cb650a2e) (w 0xdf421086c90a1a 0x29925bac1d903ca 0x2dc65ba8b6516e2 0x2dd621e83a506f9)))) (q (q (q (w 0x2dc42f882d305aa 0x13dc56686c896e3 0x6925bbc2d303b2 0x100c1d44b7995ce) (w 0xdf4210843b087a 0x2dee33086750de2 0x107c21086db0211 0x6640bf81308db7)) (q (w 0xad40d0839282ff 0x21844db892896fb 0xe641ca843c96ff 0x2e0e0b1843a9703) (w 0x2e1632a8731096d 0x2e1e21d84030879 0x2e26022801f0499 0xea25c5c28d0bb5))) (q (q (w 0x196437882d31512 0x184a544c7110c96 0x2e362b882b712c6 0x1cc433c85c10ca9) (w 0xff421f44b7896e 0x6645c643ff87fe 0x10342ed436d86da 0xb5c1954655880e)) (q (w 0xcc09a473185ee 0x13ec29a4b8f806a 0x2e4e02882489723 0x24522ccc5990661) (w 0x1c2a5cac8550416 0xdf432786750b82 0x354073877e972f 0x91c00b824a9733)))))) (q (q (q (q (q (w 0x2e165c38b849737 0x2e7602581a1026d 0x2e7e06a80e71345 0x21225d0c1d90a25) (w 0x18e25d1c2b1056e 0x18044314ba586d2 0x28b62ff8a2c974f 0x4da505c47d1415)) (q (w 0x9320cdc04b0336 0xff420a4ba9855e 0x12dc5978b969757 0x12de2eb85dd07fe) (w 0x175c5b9828d0ce9 0x19d420a8b8a975b 0x2eb42d487090e2a 0x29de53b84149717))) (q (q (w 0x2eb62eb85dd051a 0x85c36482d50c9d 0x1d7c2e285fd0a5a 0x85e146807b0cae) (w 0x196421080bd0879 0x16a42cf850f0e22 0x149c2ce84b68b3f 0x107421e839d1712)) (q (w 0x6fc16d85030bf6 0x3d45254baf8f0e 0x1c225d8c471017a 0x16a65b28b730b52) (w 0x193a5b9c3750609 0x2dc405e80c716ee 0x14c25b8c6570cea 0x2d841254bb38bfa)))) (q (q (q (w 0x12c1d18bac96c3 0x2cdc123824d0a2e 0x2ed615885ab03be 0x1c425dbc5c10bad) (w 0x2ddc28a861d0746 0x195c32784f703b2 0x2a2c1954b778cb6 0x7041254a8b96fa)) (q (w 0x85c1254bb9849a 0x1774471859300a2 0x13a4207847d0bb6 0x2e2448e84d709d6) (w 0x178c2ff843d1222 0x23d446887cf0bbe 0x1dec4ac86bf0ef2 0xadc1b687810e02))) (q (q (w 0x184c3c28665173a 0x1c4210bc93d08e2 0x2dc42f4861d170e 0x27244ac87790cb6) (w 0x19945ce836d0ef6 0x164e23886130f0a 0xadc0ec859f096d 0x2d945c58246896f)) (q (w 0x27244ac86bf096e 0xdb43c087010ef6 0x19945ce82b7068e 0x12de23886130f0a) (w 0x76421e82190db5 0x1e8c59b839f0496 0x1e1435f84b700a2 0xdb4309877b12b2))))) (q (q (q (q (w 0x93225bc2b708e2 0x12dc36dc04503ca 0x184c3c286bf0b26 0x2eba25bc2b708e2) (w 0x82c39880e701aa 0x12dc493834510be 0x23443e78609042e 0x1dec4ac86bf11ea)) (q (w 0xd0c43d87810e02 0xadc1a3881d06da 0x19945ce88af126a 0x1fe423886130f0a) (w 0x13a423e841a842f 0x1bc48e84d709d6 0x23d43e78bb510be 0x1c043bd89c90d7e))) (q (q (w 0xd1c40e836d0f02 0x17fc488893d126a 0x12de23886130f0a 0x1824398820b1649) (w 0x63450745938172 0xb5c5454a0f89b6 0xdac10980f3112a 0x2df40d0824b026a)) (q (w 0x22413f8b770096 0x23d446887cf141e 0x31c05e82b70fa2 0x1bc48e893d0ff2) (w 0x249c5da84b710be 0x2e40b581710b26 0x23d43e78609042e 0x199435f86ed0ef2)))) (q (q (q (w 0x1e04380877b1392 0x184c3c2834310f6 0x24d41a3881d06da 0x85e3fc88af08e2) (w 0x421b6c5030a4d 0x68432b44b78a06 0x18bc10b89028b27 0x2c4418242178dde)) (q (w 0x8541234a0f8606 0x85c46341d583aa 0x15c449a42178c5e 0x85e377862f042e) (w 0x2dba377c42b0bf5 0x15e42914a8b842e 0x17043304b258a02 0x1c4c327870901ea))) (q (q (w 0x175c20a87170e2a 0x2ec454440f58bba 0x145c2f085ed132a 0xaa4122851316ca) (w 0x4dc022804b01ea 0x19943bc8a5b1496 0x1c043bd89c90f0a 0x2dbe23886130f02)) (q (w 0x2de435085c10e11 0x108433946a1834a 0x19ce38b864f05aa 0x16743138a5f0a4d) (w 0x1054022867296e3 0x5d40b987a30266 0x17742eb80950d42 0x1c043c286650ef6))))))) (q (q (q (q (q (q (w 0x19ce23886130f02 0x2dba350c4f71741 0x19945c789591702 0x1dec4e486a10f0a) (w 0x25525b7c4710c26 0x14441cd8b7789ea 0x2dbc05e80c7086e 0x1a843c28665171e)) (q (w 0x11c4309877b1392 0x101c20685d496df 0x18a42588b6f1717 0x1dec3c5861b0b4e) (w 0x11c430987810e02 0x2e76389841496df 0x17842f686771511 0x144c5b285170bde))) (q (q (w 0x1e8c0998045048a 0xae45bc817502e6 0x2d6c5c086730552 0x1e1433287830ef2) (w 0x1dec4e486a112b2 0xea20b9c4710c26 0x17c42cc46779712 0xea420a843d0baa)) (q (w 0x5ec32486f10e26 0xaa45bd8bb102fa 0x25643bc810b01ea 0x2e3c3c087010ef6) (w 0x12c0228a4b14b6 0x184c3c28665026e 0x5ec19840f588e2 0x9040e2417b82fa)))) (q (q (q (w 0x1c4c20a85dd048a 0x1a042e0817b0cc2 0x3d416984fd04ae 0x1e0438087790216) (w 0x12c5258a5b171e 0x184c3c28665026e 0x14d42e240f588e2 0x9042f185ed077e)) (q (w 0x177421e89c30552 0x1bc420a83a90baa 0x192c3af86f70e2a 0x1d3407a83fb0e12) (w 0x1c043bd89590ef2 0x12c0228a5b0f02 0x184c3c28665026e 0xb743ba40f588e2))) (q (q (w 0x716091824882f7 0xae4120c0950bb9 0x12c42d68628848b 0x169c0b98b6e84af) (w 0x1e2c12b88b7117e 0x186c23886130ef6 0x95c5b780f482e7 0x1c045c589591702)) (q (w 0x1dec3c5861b0f02 0x144207ac4710c26 0x1ec445f86a116ee 0x10742fd43319166) (w 0x354073878889fb 0x11cc46b45999026 0x1a0615185d68b83 0x10dc198820b0e61))))) (q (q (q (q (w 0x22dc05c80bd018e 0x2dc428187728663 0x1cc405c80d501ce 0x24c09b4a898416) (w 0x2dde2818b7096df 0x219a15ec6c50579 0x2992362c349069a 0x27244ac83a503ca)) (q (w 0x2e45bb8b9e94cb 0x2014105873116ef 0x22641ad884706ba 0x2e8617f824a96f7) (w 0x28b445a8a0b1175 0x5d40bc88c90f46 0x6fc33982a916f2 0x1cc406a80e70ee6))) (q (q (w 0x5cc07a820b048a 0x1e0438087790e4e 0x201c3d888b3116e 0x212419888bd06a2) (w 0xd2431484b1069e 0x1dec4e4878b0c36 0x230c30484710c26 0x201a07aca8b0692)) (q (w 0x22fc42483511512 0x18241a485a70b5e 0x11c4309877b12b2 0x1e64404899482e7) (w 0x1c2c27b864e848b 0x35407387328663 0x14045d988ee8ce7 0x23be206840909e2)))) (q (q (q (w 0x5cc505c3491185 0x2eda07aca8b01ea 0x17b429a41738552 0xb3407d8b729513) (w 0x29361668a4c96e7 0x149a5d7c4f50a21 0xa141234bb38416 0x10843414285851a)) (q (w 0x13dc34142d585aa 0x3543b542d385a6 0xd2445c4bb581ce 0x3d607a8a8b176f) (w 0x1f8a5ddc3691421 0x1b1454580f50692 0x2dec45340f59516 0x134c4584b7b8b4e))) (q (q (w 0x103c45284eb114a 0x1c0444c82b70bba 0x228423886130f02 0x18245bd80f50fc2) (w 0x11c4309877b12b2 0x3d454587e11142 0x133426b8b2696f7 0x3d45bd88aa964f)) (q (w 0x229c521889c96f7 0x2efe27a8b4e977b 0x22625e0c4210879 0x2f164328bc386ae) (w 0x3d654580f516f6 0x2dee40b80d50eb9 0x2a2c07a85711415 0x2a2e1b4863c9417)))))) (q (q (q (q (q (w 0x2f1e21782dd0bf5 0x3d42b88a0b1155 0xdd41b9865681eb 0x282e2ca86c886eb) (w 0x1dda565c4651595 0x1c825e4c2dd05b6 0x35417b4bcb8d4a 0x270623289c0979b)) (q (w 0x446088842d0921 0x124640180e70ee9 0x1dd640b80e716f5 0x25ca5bdc20f0e79) (w 0x171c1198009038e 0x2f3e28085470a86 0x296a5e8c70f0dad 0x10e25e9c0c3033a))) (q (q (w 0x15b45eac5110bda 0x25dc0994bd7873e 0x11fc30b4977887a 0x8ce14f823297b3) (w 0x22c25edc5470a86 0x1c9c3c988a309ae 0x8741254bdd899a 0x2274454805117bf)) (q (w 0x169c45385830aee 0x2f7435a87630bba 0x21fc27484ef081e 0xd5c43283170c2a) (w 0x19d25f0c2b70a9a 0x22925f1c37106de 0x22ac44c88a117c2 0x17d42224be18fc2)))) (q (q (q (w 0x2a5a5f2c3ab0a4a 0xb441be4be781ca 0x16ac5354be9859e 0x19425f5c1df0562) (w 0x2efa07ec0fd01f2 0xac1da45a58b4a 0x1a9c36a4bbf8886 0x3ec33e83be97db)) (q (w 0x14d4098819b01fe 0x1c943a686651292 0x19f610e86050e36 0x167a5b1c1e316c5) (w 0x91c2cfc51103b2 0x1d3c35f89c914ca 0x1be43854bef8ea6 0x14cc29a85bf077e))) (q (q (w 0x10fc4e084b317de 0x30c302821d0cfa 0xc5c44a467d89e6 0x67415b867d17df) (w 0x1f3c5b1887b118e 0x13cc06188f511a2 0x24f42de899e8cfb 0x874302874d0a66)) (q (w 0xe4c26b8a8a97e3 0x17362de85cd127a 0xc1c1848be917c5 0x14cc545c7530db2) (w 0x1444094804b0b9a 0x1b943a0824b0db6 0x181410e8bf10d6a 0xd5443d8317112a))))) (q (q (q (q (w 0x23443e7819d056e 0x119448884f311ea 0x231a33ec67d118e 0xc5c43d8be386aa) (w 0x119407f813097e7 0x1ba429985cd1222 0x1af435c874d0d2e 0x13cc5358a3f0d6a)) (q (w 0x173615b821d0c0a 0x1d8c38c84150bb1 0x170c07b874d0cb2 0x2cd40cd81311292) (w 0x2fa41b886748337 0x12c54083070612 0x1d3432f89490496 0x1814347869512ce))) (q (q (w 0x138259ac2b7043a 0x4a454585350776 0x2fc435a824b0096 0x2cd40cd84651222) (w 0xadc2e681d90a1e 0x23d446887cf033a 0xe8c1d284f30186 0x181424983cd0cfa)) (q (w 0x231c5f98895043a 0x24742a6852b0b1a 0x66e284823b126a 0x17bc2f686cd05dd) (w 0x231a270c1e316c6 0x173634b850f97a6 0x2d742f681e50b3d 0xe7c23780c3087a)))) (q (q (q (w 0x1c94332850e8b3f 0x238c2e687490b3e 0x1f3c0cd892f0afa 0x24d42a688f511a2) (w 0x92c10e8bee8337 0x153443d88c7056e 0x1442bb892f126a 0x66c493858311c6)) (q (w 0x2c8422d450f8d7a 0x2f8c287459f88fe 0x11342578b408a1f 0x107c1de8acb07c2) (w 0x24422e6c46f0c06 0x65407985cd0b3e 0x11bc0618a5b0266 0x1c0c331870f00a2))) (q (q (w 0x238c1e4850f0d2e 0x249c2bb8583125e 0x24742a687d10336 0x143e4e585108337) (w 0x1a9429885cf07b1 0x270438d87210e9a 0x11bc30183bd150e 0x4522cfc39f09e6)) (q (w 0x284418d85cd831e 0x135c22a845b085a 0x244449e85cf88fe 0x24bc1e489270b3e) (w 0x16242bf858511c6 0x247449a819b107e 0x153408f87d10186 0x29ec5e887928337))))))))) (q (q (q (q (q (q (q (q (w 0xa5617382948b3f 0x1e1c33ec2e5144d 0x7a417746cd852a 0xdf437b83be83d3) (w 0xa7414f86389397 0x289e23c8978853f 0x2a1e44c83170d89 0x2192545c7010dd5)) (q (w 0x2d061ab8b218692 0x148622385210c65 0x110a5aec4c50c5d 0x15bc4554b638bf2) (w 0x14042a34bd1913a 0x2fbe15b8b3697a7 0x29b61268a6d0269 0x22925f8c56d00a2))) (q (q (w 0x2f644514bf38916 0x2d240984bf5914a 0x34c4524bf7889e 0x2fee25f862a97f3) (w 0x185a5feca111145 0x3242704bff8926 0x1d2c35f8b3689c3 0x27464e884389803)) (q (w 0x300e31b82a10b91 0x301e2698c058c76 0x18ba604c48b0c2d 0x16f431b4c0b8986) (w 0x303e2478a78981b 0x2d5a608c5ab0bad 0x3cc22d4b5783c6 0x305621284409827)))) (q (q (q (w 0x229a60bc41f0899 0x45260cc86503c6 0x116422a81910156 0x265e4cb87b89837) (w 0x122c07584c70891 0x30761ce839f1142 0x307e170822f0621 0x1442610c3171681)) (q (w 0x124c45383ef073a 0x103c1e8889d0b06 0x308e1dd80430a9a 0x229c10e85771151) (w 0x182a612ca950496 0x254e2f085e712a6 0xf82613c5a7114d 0xf8a614c559077a))) (q (q (w 0x1c41bd4bcb9796 0xe74223437b83fe 0x159c0f182469857 0x30be1cf84e0985b) (w 0x2d564e08b551145 0x30c628885e70c51 0x2fe44578c211131 0x30d632288aa9867)) (q (w 0x22ba61bc2b71155 0x1f841918bf9178a 0x30e60f18a6a978b 0x14d42ee8c231149) (w 0x308e35387010496 0x18142a6865f12ba 0xadc619887f043a 0x13cc5fc88af0b4e))))) (q (q (q (q (w 0x228a61dc583114e 0x229407f84af1662 0xe4c1848629032a 0x30ec37586d50f22) (w 0x8743028bc51162 0x169c15b8c3310fe 0x2fe44578583114e 0x272432f8c228f23)) (q (w 0x17ac52086d30daa 0x874302854d0f22 0x169c15b8c3310fe 0x229c2798bf9115e) (w 0xefc54f47918b06 0xdf402586f70496 0x181407b80ff1502 0x2e40974a9f843a))) (q (q (w 0x19d41c6804b05ee 0x2a7c18382c517d2 0xdbc1b88c3b0daa 0x7940ec8b350f22) (w 0x30e4535886503a6 0x160c45385a709e6 0x1eb444d889f079a 0x15345e28bf9115e)) (q (w 0x30cc43f821d0c0a 0x2bec452412f856e 0x229430a89e88f23 0x1e441b4830901e6) (w 0x14d42de83bd1146 0x1ebc1e486050a66 0x259c3a688b10a56 0x2274028824b0d6a)))) (q (q (q (w 0xadc2a6821d025e 0x1e465e28c3310fe 0x229426b847f08b5 0xc1c07980ff1146) (w 0x259c45887910bde 0xf24028824b0d6a 0x1ebc15b812f113a 0x1814295854d178a)) (q (w 0x22ac619887f043a 0x131c5ee88a0825f 0x185440284ef09da 0xd740ca88a5081e) (w 0x1ba43b383930bba 0x30cc43f86b50d72 0x229c2d3854d178a 0xadc5fc88af0aee))) (q (q (w 0x1ae609788a91156 0x1e460758a8d1325 0x11bc05e842112ed 0x30741be87911142) (w 0x229430a88050cea 0xe4c588835d0332 0x1eb444d889f16fa 0x1b6c5dc8bf9115e)) (q (w 0x92c10c8577114e 0x30944328bef03a6 0x30cc43f82b70d72 0x2274028854d1156) (w 0x2f1409788a90afa 0x12bc0ca8be093d3 0x10c42378bd7026a 0x169c5e28051023e)))))) (q (q (q (q (q (w 0x2a365fc88af1156 0x122c3c8835d1009 0x22945888a8d1142 0x1a4c38085dd0826) (w 0x1ba437589591392 0x74c43289e90dce 0x92c5f786db184a 0x21fc44d889f0d72)) (q (w 0x2274028854d1866 0x229c2d38bc50afa 0xadc5fc88af0aee 0x1ae609788a91156) (w 0x1b9e07584271325 0x47c619848b064e 0x2e8409a46eb978a 0xf8a3c8c6650d7e))) (q (q (w 0x26524f4c5dd167a 0x2a361cf874b175e 0xbfc1be80bd0265 0x1afc1258bb90db6) (w 0x104c33a8a8d0cca 0x11bc1cf89e90822 0x201445286eb1142 0x1ae41b7837106ba)) (q (w 0x22ac02885a7056e 0x15f42bb889d114e 0x227c2a6812f1152 0x2fe445787ad1136) (w 0x2f14619887f0476 0x2f4063837c825f 0x19d436dc1330d73 0x92c5dc81a105fe)))) (q (q (q (w 0xdbc33286bf0f22 0x12d40a546eb86e2 0x52e210867b0876 0x229c1ef83bb179d) (w 0x52c1be81e51712 0x1a3c34a865f17de 0xbec45486b90266 0x22bc10e821505fe)) (q (w 0x10c41e6823b17f2 0x1c9438288b106e2 0x21fc5e280510dd6 0x227c44d87ad1866) (w 0x1164451414b8d36 0x270407983bb083a 0x4cc1ef843d16aa 0xbee5e280c70742))) (q (q (w 0x30cc43f80ff17e9 0x181c5fa467b978a 0xbec5f4867b060e 0x1ad435e89670d2e) (w 0x1c14097814b0496 0x2f1402886eb0e4a 0x226c3d68c3310fe 0x135c451414b913e)) (q (w 0x16f42e283bd0c7a 0x176c1f088a50b42 0x1d6433a84130bba 0x1bac382876d0296) (w 0xda41b783711162 0x22bc3d6889b113e 0x144619887f17f2 0x266c184414b978a))))) (q (q (q (q (w 0x169c28742fb8496 0x229c27885bd073e 0x22a45e785470a92 0x3fc17d8213043a) (w 0x11fc45183c70c0e 0x2fe445787af0c2e 0xf34619887f0476 0x22c42188bc500a2)) (q (w 0x52e097814b114a 0x22845f9812f0c2d 0x11a45fa414b8296 0x22ac5e2812f0296) (w 0x52c2b988aa8297 0x168c0ec89548297 0x19ee2f884508a1f 0x22920a5cc370295))) (q (q (w 0x52c44e812f17fe 0xb6c16e89a2825f 0x4540c7863a8297 0x115422d842d0d2b) (w 0x30d4097469b89ae 0x14d2097cbf9115e 0x1b6435383070bde 0x1bae302872f0e56)) (q (w 0x17b41838bed0a69 0xef437584510be2 0x1c1630280ff08d2 0x4ca08ac1910229) (w 0x8543284191847e 0x1cd426747af8432 0x4be09788989337 0x270615d85ad15ed)))) (q (q (q (w 0x2d024f4c5850c2d 0x209c44c8a8d8642 0x4be5fc88af025e 0x185c2bf85890791) (w 0x14da2e7c47f0b9e 0x27343084a9f930e 0x8742f7853295ef 0x53c2564afb9482)) (q (w 0x2cc632088aa829f 0x2cd62fe855f0c19 0x15bc29283af1139 0x2cf609788ad0a9a) (w 0x2d5604780910bb9 0x2b2c5d0c4af0c5d 0x2f3e32388aa978b 0x183c5fc8b31115d))) (q (q (w 0x22b2598c12f115a 0x9525e8c12f17a2 0x52c1bd805d0452 0x1760fe8b9f05ee) (w 0x228c452847d0379 0x2e409980f301fe 0xb6c12a82f70086 0x1760fe805d044e)) (q (w 0x174113826d03a1 0xbdc43f87e1173e 0x148c0a58313063e 0x2014423820b167a) (w 0x15341ae835b1682 0x14042b8882717a2 0x158c45385571152 0x22ac44c812f115a))))))) (q (q (q (q (q (q (w 0x17659887850cca 0x22b42b785631779 0x158c45541bd825e 0x15c44554bbd914e) (w 0x89c52188a297a3 0xbdc05c8b9f1386 0x2c0c1ce88a10296 0x278c2928a3b167a)) (q (w 0x15bc44e854d040a 0x22b42ab88a90a02 0x8045924a43825e 0x290c43289f90b6a) (w 0x15bc2ab889d1152 0x290e09788ad1156 0x22b45218bd1104d 0x2cc43bd8959025e))) (q (q (w 0x2ef444c805d115e 0x209a02ec12f115a 0x22b42b881bd0456 0x228c43f88ab025e) (w 0x17f42ff86011152 0x17609788ad00ba 0x184a0dec1e30a2d 0x290e09788ad179e)) (q (w 0xe9a598c9cd0a25 0x1842378c6490de2 0x2e7e1238b3d93ba 0x1842198c4f50661) (w 0x2ef62f285ef1662 0x2f3e21e85ed0a21 0x78c16580bb05dd 0xb2e54186288177)))) (q (q (q (w 0x12b20c8c191060d 0x256a217c42f015a 0x443b4872d007a 0xa6414e81d097a3) (w 0x2f7616c833c97af 0x81c0fb872d0a8d 0xd8c5f141f78a02 0x11bc2b68c2e97c3)) (q (w 0xb86170872c97c7 0x45a5f7c4b51595 0x119448341178316 0x13cc2a785328317) (w 0x13cc2a785128a67 0x110a5fac5a717e7 0x35440a498b9316 0x80c3a84bf98eaa))) (q (q (w 0x2cc08b4c1d83ea 0x308e1da8444822f 0x18da036c06d02d1 0xda431d4c258a7a) (w 0x114438785f2985f 0x30ce32288bc8be7 0x2fe261bc37f0c71 0x1f8a5fcc81501ce)) (q (w 0x30e63fc87dd06ae 0x253e2a984f3129d 0x10e261dc15102dd 0x1041e34bcb9796) (w 0x17b43918524878f 0x16742ea472389e2 0x2f4e2bd8bd2987b 0x1ba41c94c3f8456))))) (q (q (q (q (w 0x196c39d84ce9883 0x8742b087049887 0x25864b081308e0b 0x1b5422886a71511) (w 0x19a375c3070dd6 0x6bc54e4a89813a 0x31162578438953b 0x156c623c2b7048d)) (q (w 0x312e0e582349893 0xd5c1a98b7f1279 0x1c40a8875096ff 0x22b2626c17102d6) (w 0x1041e4412f825e 0xf2e02083ca8793 0x2e620a5c2d90295 0x3ac5da48ad81ba))) (q (q (w 0x1fe03f879a9733 0x2f323cdc4631459 0x30845434a2d85ba 0x29a62a98a68950f) (w 0x7da5dac6010c19 0x121451b41f78af6 0x85e11d8216946f 0xdea122c80d0489)) (q (w 0xe54378437b8012 0x3f601a80fc8de3 0x1eba57dc60515f5 0x181c4a347af806e) (w 0x1bae30386ea928f 0x2eb25cbc40d172d 0x17fc4dc4bad8caa 0x2e363238b8c9373)))) (q (q (q (w 0x2eb2040c0810b91 0x5542564bad806e 0x30860aa816e979b 0x1d2c21e89570a29) (w 0x2d6429a49578e4a 0x13cc302821d14fe 0xa7e14f831094ff 0x2be253fc55514fd)) (q (w 0x7cc5584af98ada 0x11520f9c2e50a0a 0x2ac62fc86370a7a 0x2d660fc82090f0d) (w 0x68a368c6d10609 0x120427441a395ce 0x2bdc5a74ae789ae 0x75c3274af789e6))) (q (q (w 0x190c3064c4f83c2 0x314e130827498a3 0xb2a62ac959139d 0x5ea165c9590f16) (w 0x1c413e417b85b6 0x31660fd82f698af 0x2f3a4ebc9d70f09 0x15a462dc39f08da)) (q (w 0x317e105896e98bb 0x1a2630c29904e9 0xec44a840698046 0x144c2f08abc98c7) (w 0x31962b887450efa 0x15c452289dd166d 0x31a6165877a98cf 0x2f45974c6b8c26)))))) (q (q (q (q (q (w 0x29960638a6498db 0x2822637cbbd05dd 0x1ca504c15513da 0x1ce0b5816f012e) (w 0x237a638c5a70a2d 0x2372639c9230ada 0x31ce63985670ae6 0x20dc41d854f1071)) (q (w 0x15542b3892a9073 0x24842ad89229257 0x25ba41cc8391256 0x24504492183f2) (w 0xb1c53d492b801a 0x20d415b89189413 0x21dc15b882298eb 0x24cc2d3893898ef))) (q (q (w 0x27344e94c79924a 0x7ce11381f293a7 0x1bc263dc3571101 0x2e7263ec01907a6) (w 0x1c5420a4b9d8c96 0x120c58a4c7f86fa 0x17bc2f083028907 0x32064e48b56962b)) (q (w 0xb0a641c6451191 0xb0e13a81d10526 0xc0618485e50601 0x159c0f283a518e1) (w 0xa4e14982368613 0x24da642c1950725 0x5f40984c839906 0x32262dc862c990f)))) (q (q (q (w 0x322e16880f7060d 0x1d1e2a887471465 0x1842646c0a7060d 0x61e236839f030e) (w 0xc0262bc1ff18ad 0x9bc1a04c8f843a 0x324e1058a969923 0x18a2545ca8b0bb5)) (q (w 0xe7c2d384390e3e 0x83c21480108e3f 0x19b40294c9583f6 0x5860b08b82992f) (w 0xc1a5c1c1e318dd 0x1c40b74c6f8f5e 0x326e1de844c9933 0x9ea64ec5631769))) (q (q (w 0x1ab40f5416582ca 0x196437d40038006 0x327e04885da8d5b 0x294a545ca8b0725) (w 0x130440e4ca1873e 0x16d44294ca39206 0x159c5a74ca59212 0x159c2894b4f8b56)) (q (w 0x32a601383b2994f 0x2f325a7c5e1169d 0x2502655c4bd0856 0xe744af4cad88ee) (w 0x179422084430172 0xe7c542495f8bc2 0x11bc46d4a859942 0x2a162b28a84995f))))) (q (q (q (q (w 0x32c6220802b0885 0x4bc56bcad70c5d 0x4bc16f86090686 0x247a659c6090686) (w 0xd0c0978cb306fe 0xd2c0974cb38c12 0x2ae4261837f100e 0x32d630488c90c5e)) (q (w 0x32ce65a80d31965 0x32d625d84c31025 0x47c1748cb3064d 0x32de26187fe9967) (w 0x201a65cca9b1279 0x32ee5f0881d06ae 0xb7c65ec37f01e1 0x32cc65d8cb9197f))) (q (q (w 0x4bc5438b6a9983 0xd844244a878c12 0x2a1a5b5c9f3118e 0x2442543ccb31982) (w 0x2042659c8950c0e 0x18ea660c8030c0e 0x12940b84cc389ba 0xb945524cc582d2)) (q (w 0xba45438326954b 0x302c40f4a87823e 0x220430388ba998f 0x332e66083551993) (w 0x230c45a8a851171 0x11e44098355117e 0x2c8c5ec861708be 0x16742f185e10afe)))) (q (q (q (w 0x181440b4a858c5a 0x18144604ccd9006 0x2a1466683551102 0x18bc4de84c31996) (w 0x32cc1ab8cc8950b 0x31ee63d8894999b 0x230649783571181 0x2f6448e83571179)) (q (w 0x1814460857f199a 0x2a1c18d8a8518f6 0x211430388529183 0xd4c1aa8cb6950b) (w 0x130c4034a878c5e 0x18bc543884906be 0x32b2460c8c116d6 0x45422a4a87884a))) (q (q (w 0x32b61738788822b 0x222265bc36916a1 0x1122444c6050c06 0x137422a4ccf895e) (w 0x2041c34cd1884a 0x10426b8a110c6e 0x32862378ca099a7 0x335648b86051115)) (q (w 0x14924adc4dd12b5 0x333a66bc5010402 0x4d2667c0b9073a 0x132440f4cd982fa) (w 0x13244074cdb923e 0x2f8c48144c991f6 0xdfc5a84cdd924e 0x206040808899bf)))))))) (q (q (q (q (q (q (q (w 0x17940f1856b0d31 0x33862b886128d33 0x24da5bfccdb16fd 0xba41964ce38ae2) (w 0x339608f88c1065b 0x237a673c8c11235 0x17ea674c5750ae2 0xd5c48e4ceb85be)) (q (w 0x229457689b699db 0x2bb61a9834310aa 0x33be1aa8a011035 0x2432678c3571271) (w 0xd5c41f4cf38bfe 0x20b42b7883a99eb 0x33e6495877699ef 0x33ee2ba856b11b9))) (q (q (w 0x1314212847512bd 0xb8617182e092bf 0x6ea171c1170621 0x5ac0b78185012e) (w 0xb7c171833c830b 0xb8e1a188a306fe 0x328e21884bf1945 0xb8611582e117a5)) (q (w 0x33f61bf82df0621 0xb8a67fccbf1149 0x17f456a890b0456 0xb842fd42e38bfe) (w 0xb862bd85011472 0x340648786031259 0x34042fe85ff1215 0x206c65f812e9217)))) (q (q (q (w 0x22ea680c3550686 0x201a171c5ff05c6 0x268a1a5c8990696 0xd5c4814d038686) (w 0x33fc4094d059172 0x222c45e83550686 0x339c300891f19ff 0x2c002875c99cf)) (q (w 0x6c40378b0c9a0f 0x336c43088b1144a 0xd541a98343103e 0x2312586c7d51192) (w 0xd0c4024cdb9a02 0x28041a58d0186aa 0x336c1718a1106fe 0x3394460811f161a))) (q (q (w 0x2cac463434b99ce 0x2c343628bc2961b 0xdfc50846c585d2 0x336c17186c5161b) (w 0x230408f834b1972 0x24ea171cce719ca 0x33bc462434b94e2 0x28044014b2b9182)) (q (w 0x2cac300888106aa 0x2312595c2e319ce 0x2cac63d860119e2 0x24ca171c8c105c6) (w 0x11c42e048c18c8a 0x2cae5568a248b83 0x1f5a4fbc9f70fc5 0x1fba5e1c3551816))))) (q (q (q (q (w 0x33c3b94cdb85c6 0x17842b68b4499cb 0x15fc2c483c8968b 0xd54500881e99cf) (w 0x2324677c91f1972 0x342e17189f69a13 0x237a030c0610111 0x343647f8923168a)) (q (w 0x2ffa687c5a71029 0xb8c5e14d118afa 0x344e18e8d0b063a 0xb8c689831d0fc5) (w 0x2174595812e9a27 0x34563e683530686 0x4bc06d80cf19f1 0xd4c1a18d1510ba))) (q (q (w 0x1fdc1aa881b0986 0x344c4628cf105c6 0x33e6215845699e3 0x116a689c4d70902) (w 0x43c24084d719a6 0x3456174832699a7 0x332e6668c0b1995 0x2ac431b85390ddd)) (q (w 0x332c243861709ba 0x121e6848cf11a2a 0x2ac626b8c031421 0x3424665848719aa) (w 0xc943f7448799e2 0x33c466582e317b2 0x1fb2601c4870afe 0x1fca665c7df0c0e)))) (q (q (q (w 0x300c19287df0c0a 0x121e67882e3090e 0x18da4f0c20113c1 0x12ec5734c0389ba) (w 0x1f3431b85c70356 0x267c48d4ccd89ae 0x33c44498607121e 0x206a4cfc4871a12)) (q (w 0x6ac57384bd06c6 0x24e43e6899f0b8e 0x181c487891b199a 0x33c44498605125a) (w 0x121c68482e30fee 0x243e0f18b44890f 0xec4106c20d0a4d 0x267e26e863e925b))) (q (q (w 0x2dfa573c4dd08ad 0x38a5a2c50906aa 0x2d1465c40e38762 0x10c54a43b19192) (w 0x1e1405c86bf028a 0x29c408786130d32 0xb8c3fd85ff1226 0x1aea34cc4870ae2)) (q (w 0x16c10981450172 0x4442fc80110622 0x241423688e50e1a 0x24f434c891f12be) (w 0xec4494835703c6 0x1f542f282b70ae2 0x43c60f88c90c8e 0xb8c3fd85ff1226)))))) (q (q (q (q (q (w 0x247a2f2c48714e2 0x21042f286bb8902 0x17fc4898a710632 0x179624382e30ff6) (w 0x152a54ac3191081 0xf142fa85cb0616 0x241423688e50e1a 0x78c34c893d12be)) (q (w 0x244c53882b706ae 0x191c17187fb0bfe 0x121c494891f0ac6 0x1fec53883b1152a) (w 0x179424388c905c6 0x244c17187fb0d76 0xec649b84870bfe 0xb8c3fd8a9d123d))) (q (q (w 0x2f0c68543b18762 0x121a2e5c2e30fc6 0x2bb41d845e593fe 0x15c0d681448d33) (w 0x1b3402bca2501b6 0x32ec5b587d106fe 0xd5c34c86bb8d8a 0x172c2f2810f0762)) (q (w 0x1b362158a368d33 0x200c42284c3136d 0x1c361aa835318f6 0x121c30086991115) (w 0x311c40c4699917a 0x1e142b582130d7e 0x19440a87bb19fa 0x1eee1aa823b1a02)))) (q (q (q (w 0x2bfc14a80570f11 0x22941bf82df1256 0xd4c1a187bb10aa 0x222c08783b1090e) (w 0x1a642e584870c02 0xd5c35d40578bca 0x15e02b88bc8d33 0x17fc56a8cdf1145)) (q (w 0xdfc568862e8d77 0x257e508834306aa 0x200c26181ab09d1 0x18dc2e3895f0f56) (w 0xd541a186bb09ae 0x6ae1d884870c02 0x24424afc5cb00ae 0x27fe24385ff06ae))) (q (q (w 0x1a6663d810f0d31 0x289632186471269 0x27fa51bc3b30a4d 0xec4300895f0d32) (w 0x33e234cc5cb090e 0x22ec44084d7021e 0x17fc2e580570d32 0x15e24383b10c02)) (q (w 0x179424383430d75 0x121c1d885ff1176 0xec4576870c8b97 0x22922f2c4870c02) (w 0xadc123821319fa 0x1e1435f83430762 0x121467d845f0c26 0x172c087848700ae))))) (q (q (q (q (w 0x272423d8d0d19b6 0x33ec22f86130ef6 0x15c66d84850bca 0x2caa34cc4870b96) (w 0xb7c2578aff0282 0x23f4453843b06fe 0x1a640f18adf05da 0xec42f1810f0f76)) (q (w 0x1dec4ac847b0686 0x179467d845f0c26 0x172c02b8cdb090a 0x243c44145e3890e) (w 0x27242f1888d110e 0x117c30086130ef6 0x121c2f28cfb08f6 0x172c02b8cdb090a))) (q (q (w 0x31ea2f1c48713f6 0x178c3628cbb197e 0x22f41d884870c02 0xdfc1a187e08bc7) (w 0x1f8c3ef85e59422 0x15c2e585e30902 0x121c1d8860105c6 0x172e015852480af)) (q (w 0xec4243860119fd 0x136626e84d88bc7 0x344a34cc151016d 0xb8c3ec8833021e) (w 0x15c1d884870bfe 0xc643f640578bc6 0x15c24385ff05c6 0x1aec2f283b08d77)))) (q (q (q (w 0xb8c3f182e30bc6 0x31ea02bc0570632 0x1f7c2f184810356 0x15c4408ad505c6) (w 0x245a02bc4870c02 0x295c3f9888f19a6 0x17f430080571216 0x15e17184870c12)) (q (w 0x1e1a0d5c4271799 0x1dda171c0cf01b6 0x18ca1d8c0d101c2 0x19243434487988a) (w 0x17965a08b6c8bc7 0x210a343cd030ee1 0x1aee4fc8865068a 0x210a386ccf51045))) (q (q (w 0x1eee4f9887b06b6 0x193a3f9c2ad173d 0x2afc3de488383b2 0x2cfa446c0350072) (w 0x67c32b488f8812 0x36c3b8490b832e 0x3440708772921f 0xcec14b823492bf)) (q (w 0xd543ff42358622 0xc440e5833a93e7 0x54456980888397 0xec03049f98016) (w 0xd401c845280c3 0x72e0e5823493ff 0x5a211ac08d0345 0xa5c62541a7834e))))))) (q (q (q (q (q (q (w 0xe7c4e88514852f 0x2b0c30749d189e6 0x1dca54ac79b14af 0x1e2254ec1f50406) (w 0x2002561c0db019e 0xb7c0e54adf8686 0x69e0a681a68397 0x2182352c6a50f01)) (q (w 0x10b434c4aed86a6 0x1fce10e87f28d33 0x274e528839f13a5 0x2cae42b839f1099) (w 0x5a259fc3a50a29 0x2c1a5a2c1511922 0x2f6c2a38009038e 0xb642fd40098a02))) (q (q (w 0x2dfe0e9851496db 0x8ca04ac0950345 0x68e2a38543038e 0xf020e3c59d1419) (w 0x43434c42338d5a 0x36c67246ad85ce 0x262bb8008941b 0xe4a013c0270769)) (q (w 0x253a0cfc2b5033e 0x33c356494f843a 0x2f0e06d8c988d5b 0xbda60fc28d0605) (w 0x2e6c0294c458412 0x7ec1078776988f 0x2cfe0f28b3e9897 0x2a5c49582090eed)))) (q (q (q (w 0xd241ad812f10ba 0x27d60fc89f49923 0x304a64cc21d13f9 0x157c29b896d0776) (w 0xf1c0044c13843a 0x334e1738968999b 0x2cba017c05b005d 0xd244234b2f8182)) (q (w 0x281266dc85f19ab 0x9be0b4816b04de 0x2f02629c2bf18a5 0x70411140c18182) (w 0x5542618bc29783 0x2efe5df8c149787 0x1eba66fc6f70781 0x337c55f4ce5809e))) (q (q (w 0x312610e8c4899bf 0x1d42678c1d3152d 0x111267ac0d101c2 0xeac5478445992a) (w 0xeac2228a3a951f 0x4ec260898a888b 0x1d442148151134a 0x22c45f3892b0412)) (q (w 0xd6c1a4881f10c2 0x4ee07287d506ba 0x14a429183af096d 0x101428b44b78b06) (w 0x294c3f244038806 0xe661cc83951196 0x1cea202ca5f0a51 0x19ac02a45298cb2))))) (q (q (q (q (w 0x19ae4a68c5480ab 0x1c6239dc4210d91 0x15741e1466f8cde 0x283a1e1c3db07c6) (w 0x39c39f43db97d2 0x1ff4410892b01aa 0x1c66073878c8abb 0x202406a80e70dc5)) (q (w 0x1a4e3498c40934b 0x2a0a38cc0d50e31 0x25841c94a5f970a 0x2afc5a4813292c3) (w 0x259c53283da970b 0x22b21edc6b50d6e 0x24ac5964c419256 0x20fa596c85d1036))) (q (q (w 0x241a62ac8950626 0x1a6607980ff0d32 0x6160a88185161d 0x166250fc1fb143d) (w 0x19d2587c15f1256 0x7e439f4c958342 0x1cf239fc8210412 0x1cfc0fe81f50406)) (q (w 0x107c231843a8e7f 0x107c2308c9a99f3 0xe5c1cd85309937 0x33ee236860a872f) (w 0x1dda67fc1f50f0d 0xd02680c20903f2 0x33c4874d038956 0x30461598c10921f)))) (q (q (q (w 0x200c5168491152d 0x342603789ea8923 0x12f461d8d0b82d6 0x8243ae8d0d82a2) (w 0x24ac6838775152e 0x12c0288a768ebb 0x29de0058d0c8eeb 0x1c6454b82090f1a)) (q (w 0x3436028824a9a0f 0x544689c4bd02d5 0x4ac1ff87749a2b 0x5b2096c033025a) (w 0xe6c28847759296 0x29dc3aa4395872a 0x24ac5fc8a970412 0x2fe616c881510ae))) (q (q (w 0x1cfa68bc55d152d 0xb642ae8d1714ee 0x544038878c8abb 0x341a53bc16b02e2) (w 0x2064683c2d91256 0x2d161738b449a33 0x17ea2c9c1990b25 0x1d7442c4d039a06)) (q (w 0x2a5a3aec2d9102e 0x6c44f548598412 0x55425e816b1a37 0xb64495849105ea) (w 0x932248c8450f56 0x199435f81350722 0x74c0d184f112ae 0xe7c4bb80b9152e)))))) (q (q (q (q (q (w 0x107c07f80510ada 0xb641e388111016 0x19d41ed824892af 0x220c2c943db8f5e) (w 0x1ebc17d82a707b6 0x24ba153c1990342 0x11fc4ce43db8e0a 0x19bc20a4593999a)) (q (w 0x1184530405380a6 0x29860cc8c949107 0x144405e80c70661 0x11bc1cf8565179e) (w 0x1dc44f68968992b 0xd7440c49698f4e 0x12c42d8862893db 0x4bc5968c929a3b))) (q (q (w 0x22aa68fc87910ba 0xd6c1a4885b1a0e 0x347e1ae8d1e9a43 0x22a211ac0330469) (w 0x348440c48a98eba 0x24ac53b4d2186ba 0x348e16c80f094ef 0x297a692c4710c1d)) (q (w 0xc7c2f245e98bd2 0x68415d839294bf 0x242e37c890a9a4f 0x34a60ce80c30261) (w 0x222695cbe90609 0x1052089c03d0226 0x10062eb85db0802 0xadc696c5710495)))) (q (q (q (w 0xce01980370f3a 0xf8a697c31510f1 0x13dc1cf85110ba6 0x5ee16b817a9a63) (w 0x243a490c2db1241 0x15c3da490f81ba 0x1ee602b87b88f6b 0x223a66bc57b19ad)) (q (w 0x180c64d488f8072 0x1d1e2fe87469937 0x32624a7c607129d 0x8ec07a4c998aaa) (w 0x265e02b899681eb 0xcc2626c92b1899 0x101c04a43318736 0xe6e2aa8af6812b))) (q (q (w 0x32722aac2e70d31 0x181464c46998c8e 0x31962d38c6495ef 0x61a1cdc5fd0735) (w 0x154c4e841878ad2 0x124624888028aa7 0x32524e8c6051825 0x169c237871f0962)) (q (w 0xbdc2e589728e3f 0x304e12f81d08b97 0xf2264ac6b914c1 0x1b446944c9988fa) (w 0x32760fe8a968da3 0x141a699c85d165a 0x11f45714d35839e 0x244408787f89a6f))))) (q (q (q (q (w 0x34ee2d885109a73 0x33fa359c6b30ec1 0x324c3ed4cff8406 0x34f61a4835b0fc2) (w 0x33920c2c4c10309 0xb400840498092 0x34fe4958b9899cb 0x350665880d70021)) (q (w 0x262a4c9c4c71326 0x109c4c9498b9962 0x264e49587a70916 0x4d233dc67b14f5) (w 0x2d6442f46938d26 0x35c074878896b3 0x351607481709a87 0x19ea6a0cd410885))) (q (q (w 0x19ee07f89670e4e 0x1e226a3c2e50bf5 0x206a6a4c0ed01b2 0x2d840994d4b81e2) (w 0x347a5b0c6650d7e 0xb5c62f4d1f86b6 0xd241ab8d1e98bf 0x353616c896e9a3f)) (q (w 0x20444018705102d 0x15fe2bf86169a9f 0x35462fa85051315 0x19c012802317c9) (w 0xeac1f883ed013a 0xcaa011c48f0b06 0x87c540402583fa 0x19e18183050442)))) (q (q (q (w 0x21ea2c1c1511a35 0xf144374be586aa 0x31043f0487590ea 0xd6c1a487d70fb6) (w 0x1fe461c8d3d06ba 0x310649588449873 0x346e41f8349104d 0x286a52dc19514b5)) (q (w 0x336e66d8a1b86b6 0x1dd25f2c35d17c9 0x3c41a080710532 0x1e9c2fa85f912d2) (w 0x5ba14cc1551256 0x342468a47759a16 0xb6400580d51876 0x1454287851092d3))) (q (q (w 0x564044450f8662 0x19ee1dd867a82b3 0xa5461dc73f1a2d 0xc846a54d098ffa) (w 0x24ac38c4d0b85b2 0x345e68c89188e33 0x2a52684cd0b1a11 0xc8441a4a958bfe)) (q (w 0x34f625585fa9a33 0x352a6a9c4a90c75 0x31140084d4b85b2 0x204c3e18599052a) (w 0x355633e82d91422 0x1ffa6abc0f1103d 0x26526acc2d901e2 0x20d23dec8cd0f7a)))))))))) (q (q (q (q (w 0x83c17b464d8c9a 0x33aa6adc0e7119b 0x2ffc3db4d5d8a82 0x82402885390022) (w 0x1c7417b81350a0e 0x2fdc39780b90cca 0x30bc31c84cd0f26 0x107c6848d4b0bf6)) (q (w 0x12ac30380ff08ca 0xb641b4867d067a 0xb641b480f09abf 0x310c04581589ac3) (w 0x1d5c6af8005152a 0x1e641b8836f071a 0x204407f84650cfa 0x204c19d82611422))) (q (q (w 0xb6419e835b0ffe 0x5661ae8d6106d2 0x259429c8bff12ad 0x352c17b85fb0c72) (w 0x204c17c8d0b1a12 0x2044232833d0956 0x1ffc16c871d102a 0xe342678a94871b)) (q (w 0x22404586790e6e 0x56400580ad02ae 0x2844408846501fe 0x1e643ff881304c2) (w 0xd741b783711ac2 0xda419d833d06b6 0x357431c415985b2 0x12ac67e8313052e)))) (q (w 0x200c4098a11022e 0xd7408f81591a46 0xb641b4833b067a 0xd7416c83691aae) (w 0x566300860e822f 0xcf214bc0e71889 0x1c6c2d91aa6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(4,616563963479765780579032154280),(16,129659803073003585993244677),(17,75264081839173659937538200),(18,9150404815209532530840),(19,125357748953229),(20,6383136465983084429365),(23,60755754297986471634763909),(24,89070240825351),(25,10921229162901490114567),(36,1582208708279871308746537518120969),(41,24483552076567813023670276),(42,14462571634952765513732),(43,974901),(46,102261628534842),(47,62870636635070971071570060),(48,905319193217540233),(50,206718655995932),(51,421969743184182849975524084990973204103172),(52,900812294652600457),(54,5903665253400882323589),(57,8117342097890109194372),(61,14942214005766452543494),(63,102816283893919),(64,1076486766456979590),(67,11879645343),(74,24482445096286304323436550),(84,130869245464505973024653331),(93,11363649242107258019859),(96,12544182333623511719955),(105,2072801),(113,8449581680390569140357),(120,104466155454621),(122,544757697216916351233681203241),(126,1764762774112797123438590556241924),(131,10256777031044749778962),(132,10256777044239291965458),(133,3383611),(136,8523368657784315240595),(137,968374536876777616),(138,534855084482612888824553070738),(139,3793258768867321973473064094523417),(140,963870386017198226),(141,963870386419859607),(142,117659959255191),(150,56493914026245097105397045890795118601),(151,12483231802),(157,9371905355681153130561),(164,1924905700249148804397772135568147693401558301069986103302),(165,99517815881786),(167,999920077649469597),(172,1693423836756377655),(173,842262201163104388),(176,12544182333624451080221),(178,71333006696414731956347029),(185,911162558709718158708312498217),(189,99517815881782),(191,84628312650750550461325332),(194,554661519799628852781269549203),(195,36574359961388218787110948),(196,10805829785),(197,1008923970248548377),(200,421996660355358394052522362193109764456468),(205,76171514163677233965932569),(207,96718788228421267012952081),(209,70126220951332925597876389),(211,6899798442230055862412),(213,999920077851025565),(219,123156108116120),(222,107598382910851808959569961),(226,732891936841059273721734422549),(227,16979828845),(228,115460667646115),(229,8486358060652213633174),(234,89464347821974261319671843),(244,11363649242107861958661),(247,1393944955633994611036657415230009262867529732),(249,1040434329870999715),(251,8523427179288354660498),(262,8707894651363544899717),(267,544757697216916351233681227817),(273,10847144907794660253730),(274,10847144912193109418018),(281,252561531298705554139634515972),(282,23575750731575332442406921),(283,1035927981531660455),(284,1035927981531652258),(288,911162558709718157055286845457),(290,47152018017013026699575312),(299,114852675792889672456904781),(301,16980344941),(309,140203706007647),(311,3793238973010548835210105426329732),(316,8449410519962276364451),(322,10920972448372451778596),(329,1035927981732987047),(330,104466155282579),(331,815249400700051589),(332,557139516383868199512621424692),(335,9408695262138332471446),(339,397702001531399992562934164925704457147844741316264930063692037406724),(350,122105640140007374858846224),(353,4584265329371577459202624224100492),(357,1032480683002407275170045272084),(361,126035018231859363464044579),(362,126035018231857714397929491),(368,8523427203480563409065),(369,9297888682611179692156),(381,2393581843499448031193139580682248),(384,1396149973036613654),(388,107599010140682712871411717),(406,136350717378613),(408,30529029751918534737313796),(412,89464348038150891455676424),(415,812119194395164532798566768648),(421,139654621216887),(438,1062975419295498403),(442,119686534117683002794442758),(443,193137991266184144307630505990),(445,56221544649715656646959237),(446,14499438098204019703812),(451,1148522920622030982),(454,140200484757685),(458,1603340847951945795),(459,13208400242012188368963),(460,12544740816812287483957),(461,36573991003988746660323369),(467,11953868503918762827780),(468,11953940561512800755716),(472,9150400301163202388088),(479,179226167279687),(480,179227241021511),(481,6653437523476615024646991385231368),(483,14362935495),(484,15436677319),(485,15436792007),(493,623991297609643883310119985177),(509,1824016128436437058),(511,12544182333624384331796),(512,7464758668540010178839251081625616),(513,13134550210374026240036),(514,6896603643066257528706991261392916),(522,1513254010118275088),(535,122060555853971),(546,571997517122971441599870042246),(577,75264155635161002522738824),(579,102768029782642673159127108),(584,68008977255361100057509916),(603,75264340165648283627307142),(612,1139532215987372060),(615,23488880670),(620,140202229817542),(624,257522056795314166893839196185),(638,15168061523),(639,14647192232167689969698),(647,3969702803803924050140582934443889667879256068),(656,76473007690320084378886292),(660,12949911596012417368068),(665,108203214796077944535818278),(681,255046176864330879080394727460),(682,554653660674861599776171040791),(686,4564005205106595245313469486268444),(703,136904701575337),(705,68008977237335713344807046),(713,616563963479824333971391955112),(716,1008905833206161436),(717,124826092376219787239112746),(719,28412966877252667945926681),(722,13134563722822712401961),(724,7971868421699069449157900547670052),(736,954873080286224409),(738,1648378493627318318),(741,574473397570472579474476384420),(742,860287594587676818),(743,77078208492409442245214342),(753,10219793473103403728900),(754,138550948823105),(756,56494705144215066850977510645978857492),(761,2474746155116704740840080767598614),(804,14351864145614343290884),(805,1751958534398509122),(806,123156577591401),(807,14647012050793696116740),(808,1582191371073917402547305542893572),(809,14794586003383372529668),(810,13577380161131920351280),(811,14610172612439680614406),(812,15089733908562725355524),(813,15089787958356128956422),(814,299612925305010673274476331028),(815,3481897),(816,14351918195407746891782),(817,3514709),(818,3547417),(819,15237960931483593752626),(820,193140408490553001469529890820),(821,126033911292098154030465044),(822,3252489),(823,2760969),(824,3219725),(825,815240603533221967),(826,14462598659850004201478),(827,53839737680053527868128533549515350041),(828,14794640053176776130566),(829,1022598620863077900863698034713),(830,104466155413667),(831,126034132481866612198375459),(832,111227706128470859347492968),(833,15385134061506068627506),(834,15938536383717355175986),(835,6862999532423120715841),(838,3252503),(841,2596366326361660222386870461579272),(842,9408839376774907486354),(843,3514649),(844,13872496541113680142391),(845,77077323008161509486805144),(846,7221379649562506678158902086107156),(847,6308044813994540255788253755678740),(848,13134568226422339739683),(850,3088713),(851,3481959),(853,3219749),(854,968376734759198867),(855,3186983),(857,3006759),(860,118780098020886115820675078),(861,102266662387777),(863,3547433),(866,16912957493),(868,15237560108916392214578),(870,1040449724912951449),(871,140202632265839),(872,19607898000342084483055836563415179286),(876,3547447),(877,65304004585526153747135320181203599366),(878,3350845),(880,279798025256529416402686427142),(881,89070240825411),(883,1013428677709832349),(885,2109625641027444592700024500305942),(886,3547457),(887,15168364722),(888,207996898847158477818741964804),(889,3219781),(890,3252549),(892,3252551),(895,3449161),(896,3481969),(897,3514697),(898,3800421132487614603289),(899,124259244089522),(900,1769972932907991106),(901,1783483731790102594),(902,1135006073418686504),(903,3514711),(904,1837526927318548546),(908,6899897530218219479152),(910,1031423832416952468),(911,266421884776789472556273318516335551798043949689675782),(913,841869352860943665953132683284),(915,3383639),(918,109412279795844),(920,9150400304462475493524),(921,89070240825423),(924,900808995714924616),(925,124826092412243085223149587),(926,774708206148550700),(927,815242252061605928),(929,13872496541113881657409),(930,3449189),(931,4722911477805097984036),(934,3383655),(936,139648849559684),(938,1026909785281298532),(939,729668911339962396),(942,69521536504946989809893404),(948,963859390498111574),(949,954852191243370580),(951,7010605010210926936196),(952,810737003167514676),(953,89070240825408),(954,544750141135454404167666401414),(955,1116981777828708472),(958,3449209),(959,729666712316706840),(963,1134996176338190460),(964,123156175143044),(965,3416445),(966,89070240825456),(968,71946574860353840919886549875855400968),(969,12617996332616766644249),(973,12618117933655130808342),(977,38690090668519285766406164),(983,1582191373794258791636246970105860),(986,1396149973036736550),(988,1396149973036736534),(989,138550546104385),(990,529870376521553848563461767184),(1017,20106967018102744732914002630908649508),(1052,126459139391593),(1068,842272647731642501),(1082,7416487432919978786868),(1089,12544240881519320178708),(1092,117659958960231),(1094,12618536781614682906631),(1095,3763460089245669244944),(1108,69521536477881958383583260),(1110,815240603533221912),(1120,1116963634477465665),(1126,1031423832416747653),(1143,13208900205893397577807),(1157,98832563738330700483633158),(1159,729669461565677620),(1168,959366238043398301),(1173,102815948365981),(1174,8707894651364685750405),(1183,1026920778719633462),(1184,8449599696438547857609),(1185,1035927977974374454),(1186,1008923977697927257),(1187,846844682090604492249562013718),(1188,108203030288100962167349295),(1189,1013405584475791494),(1190,3416373),(1191,108202661339699891323461673),(1192,990909029164671124),(1193,316950433453518819314602049624),(1194,262466865186185459019685085188),(1196,3416405),(1197,140202162569366),(1198,3481957),(1199,815240603264786496),(1200,2596366326361660222386870461579284),(1201,13909421528067594387488),(1203,3383607),(1204,557139515498397458527434260627),(1205,3088695),(1206,886458763938104537794700689430),(1207,959366238378950813),(1208,33618195295281787233904968136064964566756411080752),(1209,70126147164364328548991108),(1210,990910679572750483),(1211,217903139613466025860607934472),(1212,999917878962200774),(1213,3547445),(1214,963880281621602393),(1215,886400735498763035597200613417),(1216,15168348338),(1217,959366237305086086),(1218,1031423831544316038),(1219,3088743),(1220,1071983720276500646),(1221,66498890031626628634001542),(1222,972895731307823254),(1223,16980287645),(1224,2072789),(1225,616562149500627947289085976628),(1226,262466865186185465617560240134),(1227,217896187293811511616619069460),(1228,125908175700131),(1229,26307452958),(1230,136904701681880),(1231,140203706212542),(1232,99516070494248),(1233,837758600931737658),(1234,815240602995679260),(1235,810718859547385908),(1236,954858789118541908),(1237,13872528070710259490919),(1238,92919001186368),(1239,13872528070710259277909),(1240,13872496541112740782145),(1241,92919000727604),(1242,8412530542063915925548),(1243,139103590645933),(1244,4722911469007931088964),(1245,13909241395078958186516),(1246,16980418733),(1247,16979435613),(1248,2535581007851443872782990136557574),(1249,12544330953511867547668),(1250,574473094970082794893887996036),(1251,120960776315028),(1252,3416421),(1253,212947450041573385342862540804),(1254,3088741),(1255,841892317396766186440424194068),(1256,59489240908062784699889769356160589865),(1257,4464575992130372706340),(1258,1387138925356941332),(1259,1697886199932551188),(1260,8560320698775009566884),(1261,1008908575474966583),(1262,3088681),(1263,316949224417000725295038758948),(1264,9335097462319832473769),(1265,9335097462319832539309),(1266,99517413482644),(1267,38690090808138572675448852),(1268,136904567357609),(1269,6899884012822066233478),(1270,85770296492097),(1271,1148541614803320992),(1272,102816283836479),(1273,774704902177202220),(1274,8707705475438841536675),(1275,138548666081304),(1276,463042169349179571497212215443),(1277,123153960345665),(1278,108203214782563847118823462),(1279,12618104422856315822087),(1280,16980385949),(1281,86321864343576),(1282,995398333395681412),(1283,68009493651589786521206920),(1284,11437373172956055117849),(1285,124826092412250233525387314),(1286,729669461565677632),(1287,421969742677092898114105378711087295365124),(1288,140202833797310),(1289,1008923978503233625),(1290,1148522920890466438),(1291,123156846059585),(1292,138553498894401),(1293,138550947881005),(1294,102816619552941),(1295,1062977070777671843),(1296,6899861500321755955334),(1297,8523395679382683590806),(1298,138547123134529),(1299,1121518367436087494),(1300,13872528070708245897257),(1301,783714856385847430),(1302,99516809453715),(1303,11806492703664705249289),(1304,1148548759615398066),(1305,13134626775416653520932),(1306,84629271867924987473240072),(1307,71335072983978957723697284),(1308,8560320698775009304709),(1309,1040457422299799716),(1310,193137688850243785514731831302),(1311,89464311135655545251635236),(1312,11437445230550093021225),(1313,13872789270140784484410),(1314,13872528070709319639065),(1315,8560320698774203957381),(1316,1026913082406707240),(1317,316949223900419794599369949204),(1318,11437512782895236112425),(1319,13872496543862593617993),(1320,1693419987257696329),(1321,102761941677051505598177305),(1322,8707903660214080315556),(1323,1544805049053397080),(1324,84628054328766330044620820),(1325,84630747607461879957626900),(1326,136904567357641),(1327,1135009372021399617),(1328,118477608307068424572575750),(1329,12544231874869821210644),(1330,1032473428561955796012945842181),(1331,107598567396306945705582628),(1332,13134568225872584286281),(1333,32644797613767974040444964),(1334,2109588490735310581555671108599816),(1335,139646634762305),(1336,139650191532151),(1337,4464580490782332067860),(1338,1400686012485402712),(1339,66497819940298878983766128),(1340,136904701575369),(1341,11437373172956055093273),(1342,1031448570488528965),(1343,31133566412661804620914708),(1344,1582191373794443236556237485244420),(1345,12544339963460102823956),(1346,963870387359113260),(1347,1031445275377049801),(1348,941344691298836612),(1349,2596428236965589632700717736525856),(1350,1121498573139058753),(1351,69218973125754596474650758),(1352,990910129817329812),(1353,11437512780696078565398),(1354,38690090763120720625704982),(1355,102816485245076),(1356,972895731307806868),(1357,17046675509),(1358,815244452360765504),(1359,113945612425733335698423846),(1360,118761685827734),(1361,2072787),(1362,127007687401635),(1363,84628054247692739853574152),(1364,84628054391824420939399176),(1365,113643749955255696165109847),(1366,8117346601489669456017),(1367,8117409653533988520083),(1368,140203169423575),(1369,124826092412248034099478578),(1370,70926889590848),(1371,837765198806908986),(1372,17114570942),(1373,13872528070710259490857),(1374,13872514559911377379369),(1375,103367511405016791560798230),(1376,12544339963460102824004),(1377,1008895387510186133),(1378,8302034751047320469649),(1379,900812293511520361),(1380,121510532145350),(1381,12544200349122673451028),(1382,107598235323379625314517013),(1383,121504424001589),(1384,1013431424675954716),(1385,6383294111765882896529),(1386,117659958976631),(1387,139100973129906),(1388,140200283398314),(1389,14647012061241271173124),(1390,11437445230550093045801),(1391,810733699196215324),(1392,567041525171874219228609716263),(1393,8523395679932774949014),(1394,1144024266716422233),(1395,1148536666665402518),(1396,1008916275814670421),(1397,13872496543862459400265),(1398,139649519984693),(1399,1008923974476701785),(1400,13872528070709923864664),(1401,64683508779089959310008409),(1402,8191327264457341984921),(1403,13208364209366676987945),(1404,89464237222574612355031048),(1405,886458763938104537795170590761),(1406,139646634795129),(1407,104465887019143),(1408,963853891261898837),(1409,102266125385793),(1410,990894733097410708),(1411,75264155698213596261810308),(1412,89464347821972611783745544),(1413,911162558709718157057434427433),(1414,1148541614467539127),(1415,8264983617669610840213),(1416,1582191373794258791633498526580740),(1417,9298280537558256238664),(1418,1396170314471628838),(1419,1135009369000779805),(1420,1135009371148746817),(1421,999917878961684551),(1422,9297974263098257735804),(1423,99139259480963673854910532),(1424,837768495126552628),(1425,136904701567177),(1426,1062976521022021796),(1427,6937215501879212267826187858272281),(1428,6937215501877994782717323027865625),(1429,8412616112100734443564),(1430,74960300713624030427840540),(1431,12544200349672429494291),(1432,13909331477518141374500),(1433,89464347758918368374235141),(1434,1693423836756500521),(1435,89464679944432381115793433),(1436,7221379648655332684584615657373716),(1437,13208332683067693391913),(1438,1337635617702215768),(1439,107598235323386772274356229),(1440,102266662002753),(1441,128457186454244464937205808),(1442,56523665383615327406030995),(1443,1121526065091354788),(1444,2810137),(1445,1008892082800304153),(1446,118209580097588),(1447,13134617770966043172905),(1448,17114603710),(1449,12752158772),(1450,111225898279994892218408969),(1451,13134568225872584024105),(1452,9297974255401676275756),(1453,1261056275853246471),(1454,16980386005),(1455,855784546461073431),(1456,589400632384087006028105721582370477473800),(1457,990910679572963476),(1458,13134590746069945851940),(1459,136904567431369),(1460,9408974508405778514006),(1461,16912842805),(1462,124258908332213),(1463,84628054220671142089334792),(1464,6896586310089920551600577051271188),(1465,11437512782895235981337),(1466,534980375038277396597455464525082944225286),(1467,3791438413306527937922948276568225769876791354),(1468,193137990638882247014594248710),(1469,69217681669002059599462444),(1470,96718788228421267012919313),(1471,13134824931601100324932),(1472,1531272257522393108),(1473,6247281772059056059876542721105940),(1474,2393542236975084175330592359088136),(1475,12544182333624451440660),(1476,89464347885024655834292229),(1477,13577380161132188991567),(1478,36574175403855696391118880),(1479,1261056276323049479),(1480,108203214755541697383677987),(1481,89464347903035205851840537),(1482,1008905833407086636),(1483,18777596976114776542098490935151214596),(1484,815240603533221972),(1485,10920940892388331929605),(1486,32039522943650171286208528),(1487,299617156656059768576068075556),(1488,2072669),(1489,94565583691817),(1490,17114710079),(1491,819754096349077556),(1492,89464347776934416151093256),(1493,1513254009849815056),(1494,500916914047733688568053822463071360368656),(1495,13134568228071808999492),(1496,316949223900406283800890515475),(1497,8707894651363544965293),(1498,1693423836756508727),(1499,116556621840443),(1500,10920940892388331905032),(1501,140202833797183),(1502,36573991008492346287743012),(1503,68916889258322026468884680),(1504,10847144907794660253733),(1505,9334894769545644548229),(1506,12544925428662680100884),(1507,15168086163),(1508,1116992225403764856),(1509,2109598406346506581414622848909320),(1510,999920077649698973),(1511,7221379650771543236786418746949652),(1512,999888187517075542),(1513,1040457421292904614),(1514,7221379650771543236788617971671108),(1515,8338788606713825362083),(1516,136904768757975),(1517,70126220951332925597876386),(1518,104466155479194),(1519,89464348038150891925479432),(1520,16911867933),(1521,3726625148993387438105),(1522,138550545227805),(1523,959369537115160729),(1524,14499438109751106387972),(1525,4169428086949006385193),(1526,2941239),(1527,102763306745121806009704468),(1528,2048741269480400219812491260272662),(1529,13134590746619634556964),(1530,13134644792563942072356),(1531,2393557092557860895820887300947988),(1532,68917073595139675088322588),(1533,16980476117),(1534,9408852891974117277754),(1535,136904768757961),(1536,107900798693555476030062617),(1537,17114710231),(1538,17114644702),(1539,17114644705),(1540,136904768757973),(1541,2072733),(1542,17114579055),(1543,136904701550793),(1544,911162558709727164258098618413),(1545,68310876637341842658328739),(1546,990910679707459780),(1547,103367511432038939215175750),(1548,8412553066102185599013),(1549,65289927305006456155340949),(1550,1144013822497169554),(1551,93696104951668803683893295),(1552,990894732896010380),(1553,68916741670855888258367620),(1554,1148546013588078791),(1555,8412553035869307379770),(1556,812122821726039217393512292360),(1557,990909030103941189),(1558,89464680070535919931039782),(1559,17114579007),(1560,7708197101385844351988185783042116),(1561,123153960378481),(1562,837740457580044346),(1563,140203705983159),(1564,1135033010379825176),(1565,56523960545023601475387420),(1566,111229919737759704493654096),(1567,1040457421293019305),(1568,6899902028320287932460),(1571,49186790657690541945617043362045624329),(1572,89464680079549716725309476),(1573,9150616484391481917560),(1574,76774906955189633609343124),(1575,119988322805682997972582406),(1576,13872514559911377305665),(1577,6899870508621260685452),(1578,1135006620221620264),(1579,8707655931444424056965),(1580,1031423832416870548),(1581,7221379654700699738004498948890644),(1582,881516071130456509336536031252),(1583,8449568153097066619037),(1584,7047448965910344532108),(1585,8449599694786998206597),(1586,127244054745455832122859556),(1587,316949224232393642728898199577),(1588,933445479859576853178115334164),(1589,2596457950851226167821371431362580),(1590,12544200349672429264915),(1591,3456776132010745004018079223040450416768843780),(1592,107599010140684363212816420),(1593,125357748199465),(1594,123156577132593),(1595,810740296265924657),(1596,1135043460841013357),(1597,138550679355445),(1598,207998410152006948694886785030),(1599,1643063366544856558554850835611652),(1600,15385071002865149321257),(1601,17046708349),(1602,11806641357087226445872),(1603,84628054283725385901482004),(1604,16980410540),(1605,11437512780695071825939),(1606,93696104699460626340290579),(1607,11437445230550092947478),(1608,614072969171830430482509529153),(1609,1031427131153162388),(1610,14124629646591547907388547224081440774),(1611,14647039066893768007684),(1612,1035951623917723847),(1613,12618036868861838139465),(1614,842272647731814548),(1615,911162558709727164254541455369),(1616,102762421292397422382063641),(1617,121510330073116),(1618,9335119972063175688236),(1619,107598567396306946577735716),(1620,116561655931021),(1621,1013431976378982557),(1622,1008909132882002052),(1623,1008916273667153945),(1624,990910679573217413),(1625,1135024766056366199),(1626,16980353052),(1627,17114603583),(1628,17047715893),(1629,16912711733),(1630,1148520721599053981),(1631,140200283398301),(1632,963870386285371420),(1633,17114521790),(1634,87971467526284),(1635,17047724060),(1636,117659958960192),(1637,963870386016935960),(1638,616563963479774794375490879656),(1639,972894623742074901),(1640,1148536666665427142),(1641,15168135315),(1642,837764097080041516),(1643,1040457421158719657),(1644,84628054283725385901481992),(1645,138550948757569),(1646,623990696393527666154492207129),(1647,7951551351285401217082552576704534),(1648,13872528070709923741737),(1649,139646097760297),(1650,887299847174111366),(1651,136904835653801),(1652,109959283810345),(1653,124258908332215),(1654,138553498017845),(1655,17046183989),(1656,102816485113893),(1657,117655865319536),(1658,1144013822027309205),(1659,900812292571865128),(1660,12544330956260780974100),(1661,113643749955258445145481289),(1662,1148520721598955670),(1663,9297974257601974780028),(1664,9150400307211321622648),(1665,124257364754602),(1666,138552692867125),(1667,8301877105817029943408),(1670,89464347903039054343880729),(1671,8412417927880486264860),(1672,136904701649097),(1673,1013397887625937044),(1674,8301877094271084036243),(1675,842272647731347484),(1676,136904231526440),(1677,1135009371953569832),(1678,114852675792889671651598413),(1679,1117018610058854465),(1680,1013409430350200897),(1681,104466155479197),(1682,13872528070710259261465),(1683,96718788444595699803430929),(1684,84628054382822719511273494),(1685,7971754532725210340484412470247428),(1686,89464975272481545563455496),(1687,1116993323170463796),(1688,484616591135413360792068569147991172341768),(1689,74960300713635025544118300),(1690,126459139874987),(1691,8523409194030191943830),(1692,9297983254902872915992),(1693,107599010100150317097787460),(1694,15168061595),(1695,6899897530218219479124),(1696,66498890031626627358892166),(1697,1008923425392271509),(1698,8117526747124300087429),(1699,124258908332195),(1700,1008923426667380885),(1702,959369537115160733),(1703,569517102317941753621516615705),(1704,69823841895464978548695174),(1706,77076953956171050680426524),(1708,7010605020657293295644),(1709,1031423832416821381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe324abc4a70bf5 0x45e08b8c8306d2 0xe362ff8a57182d 0x45c691835d1019) (w 0xd24097411786d2 0x336a52bc11712cb 0x94c62b4c178c3e 0xbdc2fb814b0a46)) (q (w 0x16742d388a716ee 0x20141c5805d0bae 0x1c043bd895906ba 0x11c4300860f0f02) (w 0x45c60b81fd0c86 0x229c1058b770e62 0x17440285d70b4e 0x1c0460b838b06ba))) (q (q (w 0x183c3bd878112b2 0x47c455887f0c02 0x190c2388609022e 0x228c3c984cd0d9e) (w 0x1c9c08b836910fe 0x2b54321860f0ef2 0xd2452b84711776 0x1b3c08b88a48d9f)) (q (w 0x2eec1b5888a9777 0x31b408446cf8d9e 0x175c0488627026a 0x135c31f85bd0bb6) (w 0x3cc14f41098896 0x133426d8a950112 0x1c0408488a30c76 0x1dec3c0866512b2)))) (q (q (q (w 0xaec02e8a430f0a 0x68436f868d1156 0x11c451e83790116 0x2bfc17c8a570c86) (w 0x1eb436782d706d2 0x2ff2084c117113e 0xda40be8181152a 0x295c3218471022e)) (q (w 0x1c741058b76853f 0x22ac2eb85a7114e 0x1dec3c089590e02 0x17466d88051486) (w 0x424147828306ba 0x11c408b861f053e 0x1b3c16b8a570c86 0x4261a48117114a))) (q (q (w 0x45c08483491161 0x45e23f869a8213 0x21c214fc8e90f79 0x5dc643437986ae) (w 0x22345a48b5a89b7 0x21c234dc4650896 0x1b3e1ab8109196e 0x1b3c0848a9b10f9)) (q (w 0x159c0ef82468213 0x1b7e14d85c88d9f 0x2d823dec9db1115 0x18ba446c1270242) (w 0x1d9c60849db9572 0x14044f08824947b 0x15344a18571127e 0x9417b493f9122))))) (q (q (q (q (w 0x2786069891a9287 0xd1c52bc0d31025 0x4245a8891c9537 0x2ae61b489db06d2) (w 0x4245a4c0d31279 0x42655c891f1572 0x15a430889cd18b5 0x2d461a38cc69573)) (q (w 0x2b5a5ddca01123d 0x135c6554ad785b2 0x230632188c097fb 0x28da608c2530655) (w 0x28de50f85030b0e 0x2025bac6b916e9 0xe0431b80410a7a 0x2f6426b81170706))) (q (q (w 0xe044a540819422 0x1da406a8d15052a 0xb643df892b052e 0x2d9c2c983c88ed3) (w 0x29045f68b3a9423 0xa9c0e98bf097db 0x2e405e80c705ee 0x164c493839f12ee)) (q (w 0x1c140288573125e 0x1f3c084843111c6 0x20fc15b88d111ea 0x225407f8465083e) (w 0x54425e8968854f 0x24ac14b878712d3 0x249c4978beb10be 0xa9c5ff8b670afa)))) (q (q (q (w 0xb6404089111966 0xc8449a883f023e 0x14f46014bf1912a 0x28444938bed125e) (w 0x47c5ec81170776 0x2fb641f88950862 0x2ee409982191929 0x424028857305f6)) (q (w 0x11c0334c17856e 0x15c431404d809a 0xc9a621c60f02b2 0x311624986170b12) (w 0xe7c62d89bf087d 0x45c6a749bf8ad2 0x2d9c50885931016 0x34922c9c7fd023e))) (q (q (w 0x345e84a118c8e 0x17a25e8c00b000a 0x3cc36845e98c3a 0x42420e85f108ba) (w 0x13602681368da3 0x10743688c9908ad 0x259c332804c8da3 0x11c452887790f0a)) (q (w 0x25645e2404d8c02 0x2f1620e845c94a3 0x2f6262bcd3711c5 0x45e26b8117184a) (w 0x3fc6948a510d21 0x30c5f74a518186 0x241c528891c97b3 0x1842528c18b1116)))))) (q (q (q (q (q (w 0x8845304bef930e 0x1b644ac8b750602 0x1cbc39482d1059e 0x4243c9859f17ee) (w 0x181c07f8465083e 0x1be41e08abe96eb 0x3096198870b01f2 0xdf41ea824300a9)) (q (w 0x270c5c086110032 0x25643bc81330602 0xb4416786650db2 0x1cbc39487270342) (w 0x4242278bf70b3e 0x1a6c07f841f08e2 0x90e29585c880ab 0x1dec4ac89c9137d))) (q (q (w 0x20821eac5690c22 0x1a6e429884d0e0a 0xa544dfc37f0655 0xd7440d8b2d1922) (w 0x2cb61a4812f06b6 0x2cb25bfcb7f05ed 0x4bc1ad835d1a66 0x74c5364b2d8692)) (q (w 0x27e454b8555032a 0xe041c185990f12 0x24ac14b857300a2 0x236c6aa8d1718ea) (w 0x286416c88131116 0x47c0408caf1a32 0x20822aac32106ba 0x25da2aec7fd0aba)))) (q (q (q (w 0x2cac536ca610d72 0x1a4c6668219042a 0x15cc02888a905f6 0x1a6c20f846501fe) (w 0x1e84425884d109e 0x4242188853150a 0xe7c4bb469b856e 0x33345308bf90d72)) (q (w 0x22a43498219042a 0x1c142b9805105f6 0x107c23280ff0c0e 0xc437187330e72) (w 0x24ac14b89690ed2 0xadc16c81090862 0x1a6e248855d0d36 0xe7c10c821514d9))) (q (q (w 0x1445fc82fb0d26 0x107c23280ff0ae6 0x204440585931982 0x1a6c4048799101a) (w 0x3484322855d056e 0xd7408484310922 0xbee190834906b6 0x544349819504dd)) (q (w 0x1e2407f8645152e 0x241c68b8c750b32 0x24ac1ae81090f86 0x32bc02882d9052e) (w 0x204c44588db1432 0xbec190835d1a32 0x2b1404442fb8aaa 0xe0c00684cd1296))))) (q (q (q (q (w 0x213c39e8b750702 0x214c3d0884b1ab2 0xd24097835b06ba 0x13a425782ca8aab) (w 0x258426686d3032a 0x119407f8b75191e 0x1da44d286730062 0x35407385551256)) (q (w 0xbdc05c84930212 0x34443ae8a6b03a6 0x2d9c5fc83210aba 0xd6c1ae811f165a) (w 0x15561a4812f05b2 0x323c31b8b430da9 0x20445ba80ff099a 0x15544048799101a))) (q (q (w 0x29ac0e982f70172 0xadc5fc875d0b4e 0x2d9c688854d0c8a 0x2ffc69080810aba) (w 0xd6c1ae81090922 0x2cb417d82d90642 0x15561a4812f023e 0x26c28383b90905)) (q (w 0x10b44fc85fb0142 0x28541c083831926 0x1f0c6aa85990f12 0x10c416c82971256) (w 0x204c17d8a1906ba 0x4bc08f8b2d06ba 0x2cb204dc5550692 0x120e2aa811f1a32)))) (q (q (q (w 0x17d42be867b17b5 0xe4c05b89170dca 0x169c0ca811b14d6 0x74c5ca826f0706) (w 0x191454b8151052a 0x31d42cc87890c0e 0x47c3e189071a2e 0xc841ad835d0212)) (q (w 0xa5c495818b05f6 0xd7440982d91432 0x155404d84831116 0x47c5968349025e) (w 0x26e08f8b2d062e 0x66c1908bff054d 0x20440e89111966 0xb6449a811f17e2))) (q (q (w 0x2fb448e40b7923a 0x305c09a411b8212 0x303457b418b80a2 0x3444493892f0337) (w 0x62c471891d16ce 0x133432f86a70d2e 0x29ec2cf86d50dae 0x2444659846501fe)) (q (w 0xb34190883f0236 0x42444a80b7025e 0x24d43e788d111ea 0x24e418b809b1272) (w 0x10ac573409b8136 0x12f414c8bcc816f 0x1794438811b89a6 0xd5c5f288010f76))))))) (q (q (q (q (q (q (w 0xf3c55f418b8136 0x1a5c3878a530266 0x1ee436986d712b2 0x107c23280ff11c6) (w 0xc6c4888895188a 0x15c3e8811f0b9e 0x42448e887b0192 0x206586808084df)) (q (w 0x238c44a800907b5 0x20448883c7197e 0x47c4718cdd123a 0x311448e40818862) (w 0x1c340408cbf023e 0x24e443d881d04de 0x26c2f28be50316 0x20204dc9e10103))) (q (q (w 0x34c438418b9816 0x20404d832104df 0x34c60588128533 0xa6417dc355054f) (w 0x45c55842998102 0x2a5c03480a2822f 0x9cc138826d0832 0x2f440e78a1504ca)) (q (w 0x128425286ef0682 0x18bc2258117036e 0xdfc1c082d90c5a 0x45e069808080d3) (w 0x2db428c85390b19 0x128425186170c6e 0x47c03481170932 0x18b431782990862)))) (q (q (q (w 0x20404d89db0316 0x2c8c2508c0480d3 0x34c5288812822f 0x276c1bf8069022e) (w 0x20404d862f0c3e 0x1a6040826f0316 0x62c0408a9b025d 0x1a41aa8a568137)) (q (w 0x1a6040818b0136 0x343e8835b0e79 0x27ba040c00b000a 0x214a04dc3811296) (w 0x225208bc91106b6 0x45c3c9849106b6 0x126c20b84eb099a 0x34943bc87270136))) (q (q (w 0xdfc4a58a1515aa 0x47c07880810702 0x57c03486090862 0x14a4267409b85b2) (w 0x270c16882cf0032 0x256453d813302fe 0x1e143bd89670cca 0xc407f80550ef2)) (q (w 0x269456a89b10172 0x341c54b89690922 0xc4c0fe82970ed2 0x2ff404d82691256) (w 0xb640af84710212 0xc625e8069144a 0xedc21e850309f9 0x18fa02ac431073a))))) (q (q (q (q (w 0x26e1c0833b0536 0x1cfa08bc2d10005 0x5fe11d8cff06b6 0x182408f89bf01e1) (w 0xc601882d900d2 0x25e0b7809702d5 0x7f4078ca2d0f11 0x62e16c82971256)) (q (w 0xcac1bf8aff0edd 0x1a4304811f0316 0xb6450c82971256 0x46c3dd40318062) (w 0xc601888710062 0x1c5208dcbad0601 0xe9420a830317d2 0x2ff4488418b975a))) (q (q (w 0x6de3bc89671412 0x31ec0db8a251a49 0xd5c02b80690212 0xd5c48e8cbf0062) (w 0x2df450740318062 0x1de43c289670dda 0x2ef20dbc1091a4a 0x309a0e7c2cf0006)) (q (w 0x1c9c594426d96ee 0x11c432181590ef2 0x115a137c34900d2 0x227414cc41d08fa) (w 0x2a0400c8047087a 0x28bc45188ab0556 0x292c09b80f301fe 0xbdc4d180b9037e)))) (q (q (q (w 0x17444f889b145a 0x2c9c3bd89590cca 0x4241c987790e4e 0x21fc0ac87850dda) (w 0x52c034864308e2 0x31841bd429b8692 0xa8c14d837b80e2 0x1e1437681090726)) (q (w 0x1a4238864302b2 0xd2443f826f03fa 0xa6e28186ee84df 0x11f444e8ab9114e) (w 0x3fc1e6811a876f 0x13bc1db88a30936 0x177425784b1081e 0x2e4455826d0596))) (q (q (w 0x47c51682f71346 0x180402e86090862 0x1c043bd895912ce 0x5643bc81fd0f02) (w 0x1760a5887f08e2 0x2ae45e783ff0315 0x25643bc89670c02 0x1c042ee877b1392)) (q (w 0x331208dc1590f02 0x1740c5c07101ce 0x6540cc81a10722 0x1a4321810904de) (w 0x1761a488a50692 0xcaa136cb8d1155 0x1a4304811f00ba 0xefc531853080bb)))))) (q (q (q (q (q (w 0x4dc02685570032 0x11c435c864f0446 0x25643c286650e9a 0x3dc1818a7b0ef6) (w 0x18043bc8967060a 0x29ec5b4404d8df2 0x11c40ac877912ce 0x225445782cd0212)) (q (w 0xc42f28cdb00ba 0x315c497426f80d2 0x5221dbc5570ade 0x88c02685e90b7e) (w 0x256408584710d72 0xc1407b83030ef6 0x1ac432b8675059a 0x1de44b38b7300f6))) (q (q (w 0x6fc49a8d270c02 0x9a40af8a2d0f0e 0x8ec3e788d111ea 0x1de44b383030502) (w 0xdec30088af059a 0x4241c982a304de 0x22540ac87850dda 0x7f4034847100ba)) (q (w 0x1360188cdb0bca 0xf7c21e83bb1789 0x1541b68927073e 0x8843304055879a) (w 0x100469b8713125e 0x42e3e788f511c6 0x1563c382db00a9 0x167408d829b124d)))) (q (q (q (w 0x199a0a4c7cf11a2 0x11f449784570a5a 0x135c471810b1a6e 0x15416d81488217) (w 0x1c0c3bd89590f0e 0x28b40c581590f06 0x1de44b3830501e6 0x22bc166860102b2)) (q (w 0x17a449a83b70216 0x6841c88121024e 0x3cc26b804d032a 0x29ec18183051222) (w 0x259c4ac870116e6 0x5643bc877b0f02 0x23d40af84710212 0xb34034860111a2))) (q (q (w 0x7f402e88af112a 0x289401885e519b6 0x2e2421f404d80d2 0x85c49a84af0ae2) (w 0x256409b81950722 0x31c02286650d7e 0x5640db87850ef6 0x23d42388431023e)) (q (w 0xb34034860111a2 0x13441f88af112a 0xc42f28cdb00ba 0x18444b58a7a809b) (w 0x1a4512804c80ab 0x336c2f2805d123a 0x9b4413404d8062 0x179402681090626))))) (q (q (q (q (w 0x1a423880310692 0x65456880f480bb 0x57c218811f00ba 0x1343218313104e) (w 0xd2401880690bca 0x1760188349114a 0xc42f283130099 0x65425e8216809b)) (q (w 0x13441f8935171a 0x11c40848431023e 0x2474018805d00d2 0xc60348a2500ba) (w 0x205c026cd371015 0x95202ec5570ade 0x84c40b810b8af6 0x2ae41818067102a))) (q (q (w 0x2024238866917d2 0x1dec4ac877912ce 0x10c11d860100ca 0x5263cc880d0cea) (w 0x6440582990879 0xaac4e08149008e 0x3fc40884d71032 0x4c451780f301f6)) (q (w 0x1e644048471026e 0x1dec4ac8665101a 0x1bb408483930546 0x190c1ae80650f0a) (w 0x34c4026414980d2 0x48c540881709ae 0xc14033881101e6 0x169c2b181cf14f6)))) (q (q (q (w 0x205440c82bb0556 0x2e405e80c71926 0x11c408483930292 0x20343cc88090c86) (w 0x1e14376877912ce 0x1e0c381877b1392 0x8ec034860100ca 0x20041ad87ff03fa)) (q (w 0x15ec2e5404d86ba 0x34dc40a81498a02 0x19c0e088170b52 0x29845408be90606) (w 0x1e6440481090862 0xd6c3ff81fd101a 0x3fc40880f30342 0xb3c5cb418b86ba))) (q (q (w 0x177414683ff0606 0x205a0dbc9590bae 0x2dc427885011292 0x62c0db82179a1e) (w 0x25643cc88090212 0xd6c3ff81fd1392 0xe440d0819906ba 0xe84010418b81ee)) (q (w 0xffc20a81ed00d6 0x600085dd0236 0x42d085ad0489 0x198433886ab0e26) (w 0x190c238810914c2 0x20343cc880906b6 0x1c043bd89590f06 0x6641ae80650f02)))))))) (q (q (q (q (q (q (q (w 0x522000c3910342 0x170c40a88171a6e 0x410b85d70236 0x204426b805d0316) (w 0x10c407980ff024e 0x202432184710212 0x1de43a689670f32 0x1e04380877b12b2)) (q (w 0x8ec034860100ca 0x20041ad87ff03fa 0xe440d0819906ba 0x2984143859a8003) (w 0x644aa8d2b172e 0x95c21d843d0c4e 0x17bc2f882d1059e 0xc0418281330bd6))) (q (q (w 0x11c408488190002 0x20343cc88090c86 0x1de44b3880105b2 0x1e2c4ac87850cca) (w 0x1a430080650ef6 0x200c02681a10332 0x158c0e7400186ba 0xc1440a88190b4e)) (q (w 0x2f406381211926 0x8ec02680010172 0x1e6440484710212 0x259c1ad87ff1002) (w 0x200c30080650ef2 0xcaa000c06906ba 0x204a010c609023e 0x1a41ae80210002)))) (q (q (q (w 0x16b433b843e8003 0x1bcc2ee86270b4e 0x66415b8a61025a 0x175c2ce8b248043) (w 0x82c51885bd0b92 0x2e72026c37f05b2 0xb2c0b985dd0962 0x8402688150b4e)) (q (w 0x20245b087a31016 0x256435f880d0f32 0x2df43c087010ef6 0xadc44686430dda) (w 0x42440c8b8d0ae2 0xd6c3ff83130ffa 0x1943c282d906fe 0x86034847106ba))) (q (q (w 0x169c33a828d0bad 0x92c5dc88150d72 0x8405c812b1926 0x2e342b882b70332) (w 0x1e6440484711032 0x1e0438086bf101a 0xc4c3fe8b7d143a 0x1e14376835b0ffe)) (q (w 0x1a4321835d00ca 0xd7440080010212 0xc465d89350003 0x84c085892e8043) (w 0x23d45f4830300ce 0x1b42026c7cf11a2 0x64471843d1a6e 0x18040618471008e))))) (q (q (q (q (w 0x70434e8926808f 0xdf4334804d0606 0x135c1db804717d2 0x3fc02186751222) (w 0xaac07980fb01ee 0xe4c69481370546 0x19944ac89c91a4e 0x1e143bd89670dda)) (q (w 0x843238a110ef2 0x234447a84710212 0x1804061819d0f9e 0x7f411d8069112a) (w 0x21ec40e835910be 0x24740188cbb0002 0x860188cbb0002 0x11e41f8b8d1269))) (q (q (w 0x1a423881090042 0x32ec000881d033a 0xc4c43d40218062 0x20740ce8021008e) (w 0x1a423881090002 0x2012000c0311976 0x11e1ae80218692 0x601880011632)) (q (w 0x1942012c025152d 0x3ec07b81c1002e 0x28d43da89d50732 0x23ac43880c9132e) (w 0x2e3c0848431023e 0x158c08d403188e2 0x1766058000809b 0x192035c0d30001)))) (q (q (q (w 0x1ac48c410b92c6 0xd64159810a8237 0x42e08488550c8e 0xfa412a81cd0471) (w 0x26c22e849f078a 0x1374377842b016e 0x3cc07f8043120e 0x1e143328d29026e)) (q (w 0x222c41a815903fa 0x191c16c84311026 0x2e40848471171a 0x1ac08d810b004a) (w 0x47c034860900ba 0x24fc30940258546 0xe4c374877d02b2 0x46c323810b004a))) (q (q (w 0x1a4238810900d6 0x2002012c05d0002 0x42e1ac809b86a6 0x42e08589f31085) (w 0x21dc08dc3551031 0x200a093c05d004a 0x25ec3bc89670062 0x349c3bd89590cca)) (q (w 0x1e1437683930556 0x191c08484711886 0xc41aa88708063 0x1a4012806b024e) (w 0x34c5a5402580ba 0x96000805d004a 0x4012837f13b5 0x16740268914804b)))))) (q (q (q (q (q (w 0x1f044678633136e 0x13626f814e8063 0x34c45283471025 0x6012805d0002) (w 0x2a5a012c15502d1 0x25a43a8820901ce 0xd6c430891f1256 0x280449e405d8002)) (q (w 0x448f800100ba 0x207c1ae8b4880bb 0x448f800100ba 0xd245a8893c80bb) (w 0x176000805d1162 0x21f2034cbbb1971 0x6000805d19de 0x217402ec35b1271))) (q (q (w 0x42619087ba80d7 0x42441f835b1041 0x230449c406b80d6 0x49e1a9887a8213) (w 0x2402095c4cf08a5 0x4b60358001131e 0x18bc26583211061 0xd4c4c7886c8293)) (q (w 0x4035812d0292 0x4b44c78850825b 0x206a035c00100d6 0x4b642e806b06b2) (w 0x26e3ff83210135 0xd7442f8321024d 0x26e035812d0136 0x246c0008b5d1201)))) (q (q (q (w 0xc84085409b8136 0x208204dc06b0136 0x1ac04d87fd06b2 0x20fc5ae883480d7) (w 0x24e408f8b2c8137 0x49c1ab8878824f 0x448089911272 0x4b62d388fc824f)) (q (w 0x3414000832110d9 0x5260008831024e 0x20020a7c32110f5 0xc84438899306ba) (w 0x53c546812700d6 0x4ba0a7c1270292 0xb9c0c2418b8c36 0x24ac6a18789030b))) (q (q (w 0x35c1ab87868333 0xcd431c41a181d2 0x314c0b782750b92 0x94c0d08449004e) (w 0x185c622857f04a2 0x24ac174811f098e 0x49c0a48ced13d2 0x30820d0c06b029e)) (q (w 0x66403881b78982 0x122c6a1848b023e 0x49c035892b0342 0x1b140a78cbb0292) (w 0x53e093831b029e 0x3ac61d855d0309 0x1ff20ccc26902be 0x1ac0a4819906ba))))) (q (q (q (q (w 0xc9c0a7883f023e 0x1c32035c14f023e 0x53c093806b062e 0x1ae0a7883f12ca) (w 0x23ea093c3571045 0x2644000862f0976 0xd6c428406b80d6 0x26aa0a4c0011206)) (q (w 0x2abc39f414f8bfa 0x29ea0ccc0eb1a9a 0x6620d0c2cd06d6 0x25bc263817f0b06) (w 0xd6c1ae82d90ffe 0x1eec0a48cdb0102 0x66604b89ea8103 0x35340bf815102d6))) (q (q (w 0xb6440e80eb098e 0x1f440a48cdb06b2 0x2063dd808110be 0x206040891d142e) (w 0x17ea0a4c17719b1 0x420bbc3b50a3a 0x6ec03e809702a6 0x1304223802d009a)) (q (w 0xb5c4b7831501d6 0x7ec107872c809b 0xd3c44c417f9476 0x336c46388490377) (w 0x5ac0a987888383 0x3ac490804d02a7 0xeb40e0804d8982 0x111c18b8443093a)))) (q (q (q (w 0xc5421384c101d6 0x35340e48210839b 0x12741d6804d039a 0x3ac21384470886) (w 0xc5c18984c105ae 0x11dc1da404d862a 0x130407584470886 0xbda0e4c04d084a)) (q (w 0x111c16b81c9005a 0x13421284c101d6 0x13624486e6805b 0x3ac2138177088d) (w 0x82402684c105ae 0xb416b81c112de 0x42016c2d7197a 0xa546ad8aff03f6))) (q (q (w 0x70416b837f1a9a 0xb64c7802d18be 0x20a2026c5910a8d 0x5de45f884903be) (w 0x2a5a0e4c23b0101 0x35c0c241cd81b2 0x73e15886ce830b 0x1e6c22681030465)) (q (w 0x18320f6c463083e 0x159c3a2877d169e 0x15c2b1860c8423 0x8e623c83c6842f) (w 0x1832128c48f14b9 0x2baa129c5630c82 0x43fd425588e6 0x15444ef4257920a))))))) (q (q (q (q (q (q (w 0x9be2b18c7084db 0x262a143cd4d0fad 0xa6621285fb05b6 0xa6e19d86df0c71) (w 0x18a2151c6f50e2d 0x265215dc6190b46 0x323a19ac2b90552 0x186c44c437b974a)) (q (w 0x1a1436c83068723 0xf3e2b08d0c876f 0xf6e1668b7318dd 0xf0402586db0ded) (w 0x87410c8181111e 0x259c1838a7b042a 0x11443c987850cca 0x3fc20f87790e4e))) (q (q (w 0xfa64de88488303 0xeda1ffc61b0d91 0x91a1dbc4f3043a 0xae4125441983b6) (w 0x14da027c04f08a7 0x2f0210dc5c30436 0x17fc437423f847e 0xd5c3e8445d80ae)) (q (w 0x184223cc7b30f4e 0x5f4083448388d6 0x1162083c3070606 0x14d2086c42d021a) (w 0x19e2248c21d0ab6 0x8fa24cc2a90572 0x19a403d83bd0d62 0xa2c0c88017011a)))) (q (q (q (w 0xbbc099813109b6 0x19945048307157e 0x1c944b3872712f6 0x32416380570e36) (w 0x3e466f401781fe 0x13d42798c248323 0x295211fc4630bfe 0x5443b9428b8a02)) (q (w 0x24ac0b8816b00e2 0x1b145b5892b141a 0xe36231838c8937 0x66617381510331) (w 0x19a24ecc970eb5 0x2724288801f022e 0x18343bc877b12ce 0x154427986010e8e))) (q (q (w 0x113407c823280cf 0x159428840f9889e 0x1de430941178b4e 0x127e0388d448467) (w 0x128e4988c07122d 0x92a252c3a50c9d 0x1cdc09544df8552 0x2c2a095c679111e)) (q (w 0xda418244fd8b5e 0x146607082f68a0f 0x11ee212847b0885 0x1f5228ec6b30b89) (w 0xfc01e8ab719fa 0x1eac042808300fa 0x263423a87888a53 0x34002803d0016))))) (q (q (q (q (w 0x19043e5452d8082 0x1f441a485288aab 0x15763e18b5d0f66 0x43cb83150d0d) (w 0xcbc3d5855d0ed6 0x1400587730a52 0x26345794529801a 0x2c00287888abb)) (q (w 0x16365ae8583801a 0x1f0c22d84d70fa9 0x164e3b584630f7e 0x1401e800b0b1a) (w 0x163622f8041001a 0x1401e800b0b25 0x164e22f8041001a 0x1dca2ccc58d08f1))) (q (q (w 0x5140d7875706ba 0x117c2c9859901ca 0x2c006803b007a 0x15742c687d1000a) (w 0x34002803d0016 0x1e242c9845f0082 0x157600680050016 0x1442062c0c503d1)) (q (w 0x176a0f4c747003e 0x14419c458d8ac6 0x2e7c04782488673 0xf44568a06811f) (w 0xf63cb803b001a 0xf42c9c35d0ead 0x400680050016 0x14040a585fa807b)))) (q (q (q (w 0x143b987c90692 0x25ca2ccc00d0016 0x163c0e9849109e2 0x16642958c49077a) (w 0x1de43a684310f96 0xf43db87850d7e 0x157429486010c1e 0x160c18f879f0c12)) (q (w 0x143b980010f2e 0x2dfa248c00d0016 0xd24026814b09e2 0x1f1c1cf894f0f92) (w 0x1d34020803f0922 0x1edc3bd89c90ef2 0x1574300860f007a 0x22b42c1831f0f3e))) (q (q (w 0x14a4304835d0eae 0x2c3b980010f2e 0x344a01fc00d000a 0xc7c563803f0956) (w 0xd743ab88ad035e 0x43cb8583007a 0x3400580050ee6 0xfe0698582807b)) (q (w 0x2f4201ec03d0fa2 0x14005875109ae 0xf42c187bf001a 0xf429689a8807b) (w 0x13603e80850106 0x2e644a181c90655 0x47c29482f9001a 0x1f44006800b0b26)))))) (q (q (q (q (q (w 0x684002814b16ba 0x1343df877912ce 0x1ecc29486010c1e 0x214041803d1352) (w 0x18242ae858300fa 0x160c24689c6809b 0x26a4026879701ca 0x1f40428083007a)) (q (w 0xf44d485830972 0xf603e80850106 0x2c00683550ead 0xf43d387b3000a) (w 0x1345008478809b 0x1f4201ec583007a 0xf601e803f0aaa 0x143b580010f65))) (q (q (w 0x163a01fc00d0016 0x14ac1e4404d8a56 0x216295858a8107 0x128a0e4c52b0795) (w 0x150425143c98a02 0x11e629c84a28797 0x128a248c53b0945 0x151c25145018a86)) (q (w 0x14b62a284a28a53 0x128a29cc5490945 0x14ac11b453b8a96 0x15062bc84a2846f) (w 0x128a2a1c57d0945 0x15ec25145458b02 0x15262bb84a28a8f 0x128a29ec53d0945)))) (q (q (q (w 0x1414251422b8456 0x152e2e384a28a0b 0x128a29fc53f0945 0x8bc25143c5878a) (w 0x89e11384a2845f 0x128a114c2290945 0x8b425142318462 0x15564ce84a2845b)) (q (w 0x128a2aec9710945 0x2d1c25145779476 0x15ee59284a28af3 0x128a088c1110945) (w 0x2c1c251457d981e 0x7de0fb84a28b03 0x128a2c1cbd30945 0x288c25141f383e6))) (q (q (w 0x163e29588388b17 0x128a2c9caa50945 0x14ac149459995c6 0x167e66b84a28527) (w 0x128a170c2e10945 0x1b3425145a39312 0x2600484a28b8f 0x128a2e4cccd0945)) (q (w 0x14ac0e541a38346 0x111622284a28397 0x128a2e5cc3f0945 0x354425145cf94f2) (w 0x15fe2bf84a28bd3 0xa6a0bfc17f0945 0xa2c251429b8a56 0x128e2958d348517))))) (q (q (q (q (w 0x1f32295c52b180d 0xd743c3403d807a 0x139425e84bb0eae 0x1f420d875109a6) (w 0x2c0028773079a 0x14ac3a8407d801a 0x194600680050016 0x19442a1857d1389)) (q (w 0xec03e873914ba 0x34005803d0082 0xfc3bf403b800a 0x2c01d848b092e) (w 0x1e2401e800d000a 0x160058005001a 0x45422c400b8022 0x46321860e801b))) (q (q (w 0x115201dc55f0fe5 0x3104401403d88ee 0x4b447f403f90fe 0x1f61df8b908083) (w 0x149208ac4710c21 0x61a096c3c90a92 0x119c527445983be 0x226002808888ef)) (q (w 0x28522a1c00513d5 0x141c34651800a 0x19860028a04870f 0x56a333c0051441) (w 0x144c1415b800a 0x19c60028a8e8cd3 0x111225bc005096d 0x144c54445800a)))) (q (q (q (w 0x17a600285e88ce7 0x1dd233bc0051a81 0x146724679800a 0x1a160028a2a8cf7) (w 0x261214cc0050531 0x140cc4687800a 0x666072847a800b 0x230c3fa806b126d)) (q (w 0x1a4e11d8609064a 0x1a6e06080cb0661 0x2472185c30b0a51 0x199c19d469d9322) (w 0x2ab433c8651029a 0x222333c92b1586 0xb9465646798116 0x106615884188d57))) (q (q (w 0x2464358c6471575 0x1b36605891c8d67 0x204a14dc3690535 0x1b3645e83550d9a) (w 0xe4a367c3591025 0x1ca155c2ab06de 0x264447d407382a2 0x22f4368c91d0002)) (q (w 0xc7c43846d78fde 0x247236bc6d70d9a 0x1b6e28482691912 0x1b7e2fd84bf0bd1) (w 0x1842371c3451149 0xc5443846e59376 0x43f786e78d9a 0xb6437746f391f6))))))))) (q (q (q (q (q (q (q (q (w 0x22945518b6c8e1f 0x1b3443883c9068a 0x1c6e48e86db122a 0xbdc05c8ba114e5) (w 0x241c509803b03a6 0x1bcc445860111f6 0x1b5c41a871b0abe 0x1b34438891d05b2)) (q (w 0x1b3438788708e4b 0x1cde07088cc8e1f 0x14d432389871355 0x157c08683bb1232) (w 0xec22f86d7106a 0x1e2406882f703a6 0x1c3c27885030e6e 0x1b3443882d90e4a))) (q (q (w 0x43f786db122a 0x1c6c10e860111f6 0x1bcc44586d7106a 0x12fc23d403b8dc6) (w 0x1b3443880e5123a 0x12fc290447b928a 0x1b3c016832a8a43 0x1b344388609023e)) (q (w 0x1482367c6d70076 0xbdc0fd87890852 0x1b3c3f780e50e6e 0x21c401d86e305b2) (w 0x1b6c48a891d0d9a 0x12fc4db403b923e 0xb5c36f4521923a 0x245434c8b351116)))) (q (q (q (w 0x117c57784250a42 0x193448c89fb0c26 0x20d43f7800111f6 0x247401d88550dae) (w 0x222a290c6cd10e2 0x14843598601062a 0x1b3443886d7106a 0x65c50980308a43)) (q (w 0x12ac1c9819f08ae 0xd041b486610952 0xd1c45282630cfa 0x204c3c482db0272) (w 0x2e406e80e101a2 0x31d44fd8919106a 0x1b5c48e86cd10e2 0x43f786e71116))) (q (q (w 0xc601d885511f6 0x22c1b882ff0255 0x65403f81b9171a 0x86430087c111d6) (w 0xf04485839280ff 0x3cc08e8abf13e2 0x23ac483807f028a 0x1de439383cd0f82)) (q (w 0x312416c860113f6 0x1b9c44582470432 0x74c12680430fde 0x31d43768031152e) (w 0x23ec00089190ae2 0x1e1435f86cd10e2 0x204c36b88350a42 0x4361e2810c80ff))))) (q (q (q (q (w 0x284c03f84c30ccd 0x8246248789021a 0x20d416c8a9703a6 0x247c48c86bf0dae) (w 0x43f786e71116 0x1bb401889e511f6 0xec42a85210f0a 0x1fe3668871123a)) (q (w 0x93402d81d301e1 0x5d40798235028a 0xe4c1828813032a 0x1ef41668a4d068e) (w 0xc44f2807f114a 0x1bb43bc896711d6 0x27ec29087850d7e 0x21c448c857118ea))) (q (q (w 0x180436b88350d9a 0x43f786e71116 0x16e01d885511f6 0x5d404a81c70bb9) (w 0xd1c1c983051026 0x22943de82cd149a 0x1bb43bc89670f82 0x14843c087010f0a)) (q (w 0x24642b88c7513f6 0x180436b8835123a 0x43f786e71116 0x2d143c4407f91f6) (w 0x2c3c14b8a970286 0x1b3443882d91256 0x1bb40b0839281e3 0x4e63bd89590f0a)))) (q (q (q (w 0xbfc09581570cf1 0x74c1238c490432 0x1f0447580d1152e 0x1b9c44589f106e2) (w 0x4ae366887105b2 0x1e220a1c2090a31 0x98409581430cfa 0x204c09c83690676)) (q (w 0x107c03f82d901e2 0x16c22f8485120e 0x15c4373888b0c02 0x1fbc48c89fb18ea) (w 0x1b5c41a88fb0002 0x1b34438803b10aa 0x1afc3bc8727079a 0x16e34e85210f0a))) (q (q (w 0x2154265849f02a5 0xbdc2fb853a80ff 0xf840e985bd0776 0x8d404a824d0bb6) (w 0x2904182821302ea 0x1c0c3808a4d0606 0x1e0c3c089670d7e 0x2ba467d87790f0a)) (q (w 0x3744f2807f11f6 0xd1c1c98813032a 0x1f0447582cd06d6 0x20d402d88db0aea) (w 0x31d44fd8919023e 0x2154373888b0c02 0x247436688710076 0x2b34243407f8dae)))))) (q (q (q (q (q (w 0xe7c0c38b390b3a 0x324c54b891503a6 0x215448e86cd10e2 0x20d446d85750076) (w 0x25602d8ae90dae 0x272404a81410061 0x23ec67d877b12b2 0x20d402d88db0aea)) (q (w 0x222c30089fb0dae 0xc603f88a50dce 0x1241b881970725 0x3c412682471026) (w 0x10a43c28c230d7e 0x2e543c48699014a 0x2f9c4f28c9303a6 0xb640a1803101ca))) (q (q (w 0x233c475807f114a 0x20d402d88db0aea 0x222c63a89fb1232 0x21c401d88550dce) (w 0x23ea018c6d70d9a 0x1df467d861308f6 0x18044fd80310dd2 0x236c2ba86e71116)) (q (w 0xc636b883500b6 0xc601886d10fdd 0x22f201dc2691911 0x300453340318062) (w 0x1fe19187ee80b7 0x18bc25f88fb0002 0x22f448e86cd10e2 0x1aa018c0311236)))) (q (q (q (w 0x137451340958476 0x4ae1ae881281e3 0x5060bf80d90889 0x54e01889210255) (w 0x8243c481850255 0x47c0a98d49152e 0xc445e8349025e 0xc430f88bd1432)) (q (w 0x445e41538c12 0x1fe03f815311f6 0xa520a9c2130a51 0xb341ff415786d2) (w 0x5fe2c38a4682c3 0x7420c2c77d0c19 0x286445e4197845e 0x182a0cfc0310c3e))) (q (q (w 0x6e62ef85e71662 0xff41d382a30829 0x20630f8080838f 0xc2117c3491149) (w 0xd74018412b8256 0xa8e1ab8030846b 0xa8c4388d4d045d 0x4ac018800111f6)) (q (w 0x4ac0fe83788257 0x297a095c19f0062 0xc7c3f7422f8c3e 0xa8c438412b8256) (w 0x150c0b5412b8256 0x5442608097812e 0x67c49586ab0f12 0x4ae09588bc85ff))))) (q (q (q (q (w 0xafe16082bf0111 0xe9e45e83490061 0x1a8418482bb12a9 0xf062d389c90f16) (w 0xde211ac2351179 0x24ac56180311926 0xe9c45282351026 0x22f400087ef033e)) (q (w 0x1c401743fd91f6 0x236c1e080a50f12 0x74c1ce839f0746 0x18a42f38ca70a22) (w 0x233c3e089c90f16 0x30cc095883511d6 0xe9c452892b1586 0x22f400087ef033e))) (q (q (w 0xc448c85a711f6 0x16f461b888a8783 0x1d943bd85d7176a 0xff448a85a70782) (w 0xe9c45282351026 0x22f463a8c33123e 0x4ac41a89190ae2 0xb64438412b8062)) (q (w 0x224130833b06ae 0xa543c48071034e 0x24ac5618aad0ca2 0x4ac25784b51026) (w 0xe9c452891f033e 0x22f400087ef0062 0x1fc1bc412b91f6 0xc445e812b1236)))) (q (q (q (w 0x353410482fe80ff 0x204c0758349114a 0xc4151887106ba 0x30a2018c07f033e) (w 0x2734638407f88d2 0x3b442c412b8c26 0xc601888bc833f 0x69e49584270ced)) (q (w 0x8d62be82390c2d 0x8e6204840d0a61 0xa8e018852b11ed 0x1d3422685ed0471) (w 0x125c01842398e4e 0x34e069803085ff 0x22dc069835711e9 0xe9e249803086f3))) (q (q (w 0x23a21e0cc090061 0x117c234839d1532 0x102420383e107ba 0xf84352861087bb) (w 0xf862ba847300a2 0xff632a82b7116d 0x1d9a1ffc2010515 0xf142944185830a)) (q (w 0x11ee25d8030889b 0xc2243c2b70b19 0x122c01844898912 0x11fe23f80308917) (w 0xc2249c4c50061 0x6c4018448d891a 0x6be0d780308363 0xc224bc4c70061))))))) (q (q (q (q (q (q (w 0x134c018449f89ae 0x12ee26a80308953 0xc220bc4170061 0x11f40184495892a) (w 0x1206240803088fb 0xc223ac4750061 0x12e401844c389c6 0x12f625e80308973)) (q (w 0xc2262c4d10061 0x6cc01841a98352 0x131e27780308367 0xc2265c4e50061) (w 0x13ac01844d189d2 0x1356273803089a7 0x1322018c4ed0061 0x13040d544c98926))) (q (q (w 0x436242810c8357 0x86a027c573009d 0x180c23b421b8ab6 0xce62b0833888ef) (w 0x2021dbc605076d 0x181c0f640818476 0x102c204838c83db 0x22dc00087e8871b)) (q (w 0x191c15b8c66890b 0x138e24f829e89af 0x180c20584090471 0x90a119c2330473) (w 0x125c406440b8542 0x13960ca819d09a2 0x10342038c2f1515 0x134405084ca89cf)))) (q (q (q (w 0xa8404484b90143 0x115c31d8637031e 0xf20c7c475084a 0x63c47b44e9878a) (w 0x19040c285d4831f 0x83c0728a88830b 0x11141f883ed040a 0x12240a083ab0aee)) (q (w 0x20bc19088f287db 0x23542b9856f088b 0x15341bc886b07da 0x155c2ad844487db) (w 0xfb61bc886b07da 0x153c479857d11a9 0xfb447685630aca 0x139427388f687db))) (q (q (w 0x22dc3f48645056e 0x122c190882f0646 0x23d41f6837910d6 0x912222c8f101a6) (w 0x17fc0c2424586ca 0x63c474840d080e 0x23d447885a707da 0x191445b44e581a6)) (q (w 0x139422288f289cf 0x139c47a444591da 0x1d8c1fe84e581a6 0x20bc10e85370e9a) (w 0xc842aa88851112 0x1034204848b062e 0xff61f6837910d6 0x8cc2c3846711a9))))) (q (q (q (q (w 0x20bc10583ff0a46 0x16742d782b7109e 0x1c0447785d50caa 0x31443bc87810e9a) (w 0x21ac2068407116e 0x23a42ff83ed06f2 0x11141fe88f30c82 0x34c47a88f1031e)) (q (w 0x8ce2128bbe831f 0x39407581830369 0x134422180a1095a 0x23da0dac4270972) (w 0x1d42ff83ff89c6 0xfe41fb807900ee 0x102420383e0888b 0x1284253844087c3))) (q (q (w 0x1c0461e828a8883 0x1de43c082050472 0x11141f0860b105e 0x23cc47487e90c82) (w 0x117c2458475091a 0x34c47a840d080e 0x175211cc37910d6 0x1c0447783d914fa)) (q (w 0x1e0c3c0874d0e06 0x1024203860b0ef2 0x34c47a8641081a 0x11cc18f87e88943) (w 0x23da253c2050942 0x119c1ff44e3893e 0x1e403b80750942 0x119e22283f907ee)))) (q (q (q (w 0x1ccc4ba84970489 0x83c10581fb109e 0x20bc1f087e908ce 0x1dc03a8445094e) (w 0x23d41fc83f700f2 0x8e41bc886b01a6 0x23cc27183fc841f 0x110211cc8f1031e)) (q (w 0x83c46a84890756 0x63c47883ed0472 0x101c2d38184841f 0x23d410788ed081a) (w 0x23c40c7844501a6 0x6141f688f0830b 0x63e30b88f2830b 0x2354075805107b9))) (q (q (w 0x2bdc1ae857d101a 0xc843f488b7105e 0x1d9c3a686ff0646 0x169c27285d50ec6) (w 0x22140c7854d11e2 0xde4245886b062e 0x83c476818511e6 0x34c47a840d080e)) (q (w 0x169c2b185d4830b 0x34c47a840d080e 0x239c1918484831f 0x83e1bc886b030a) (w 0x83c479856f0941 0xe3432088f08473 0x83c47980d311ea 0x1362122c18511ce)))))) (q (q (q (q (q (w 0x91414f83c508fa 0x1d403c807707ee 0x23c2122c8f707f2 0xc4c44286010472) (w 0x83c479846d040a 0xde4435818511ce 0x2eca11cc24511aa 0x2e2c1ce884f0b3a)) (q (w 0x1c0c38083d909fa 0x190451487830f02 0x34c47a8409080e 0x21ac0c288e708da) (w 0x83c479857506f2 0x235411c882f11e2 0x115211cc3c9048a 0x118c1ff424588fa))) (q (q (w 0x614473820f11e6 0x1d403c807707ee 0x1a6445b437987f2 0xf141bc8af5110a) (w 0x11b414f87e911aa 0x1d422f846308e2 0xfe41fb807900ee 0x1d9c3be818511ce)) (q (w 0x34c47a8641031e 0x83c479823911da 0x1d9c3be861311e2 0x23c4320818f0ac6) (w 0x34c47a823911da 0x1d6151820f11e6 0x212203bc2051369 0x6163ed80798002)))) (q (q (q (w 0x2220c7c4dd0fd9 0xd243f0420f84be 0x3543bf892b0473 0x280c06e800101ce) (w 0xa7e06e81850002 0x2f3c16a801f0005 0x17f44ac89c91466 0xc28942a389e6)) (q (w 0x113445d823f05aa 0x34741d288b50a8a 0x27243c58bcf18b6 0x1de43bd872712b2) (w 0x8ec45987b10c16 0x8fe03a861b08e2 0x8fc30083131101 0x6fc1748505044e))) (q (q (w 0x231c320892b1132 0xc8446288c30ac6 0x2bc4151877a847f 0x1ec41748563047e) (w 0x11c411d81bf1166 0x190449588990c36 0x231c19088c51186 0x11442978306847f)) (q (w 0x11c420f80ff0d92 0xa8e39389670c02 0x270c151839d0b3d 0x1dec4ac86ef1176) (w 0x22040ac82cd0ef2 0x8fc45f85030626 0x231c30d88c30c82 0x226416d80b91816))))) (q (q (q (q (w 0xc8446284711256 0x61406a80e70ee6 0x8fe06e829f0fc6 0x231a151c1f9146d) (w 0x22fc46185a71816 0x10c411f859d0546 0x61406a80e70ee6 0x83a11fc29f01ba)) (q (w 0x1bba043c087013e 0x17f4372409f85b6 0xecc25b857b118a 0x287c1b6854d073a) (w 0x9ea107c7730862 0x21e0b3827d010e 0xb341b4869f14f5 0x304a151c8991102))) (q (q (w 0x255c0c98089045a 0x34f40b6806f0546 0xedc25e8505010e 0x46416680ff0b6e) (w 0x57c05c83171102 0xb6c0fc80dd0fc6 0x186c20f844b1052 0x226445f8c0b118e)) (q (w 0x35407387731256 0x46655a80f4810f 0x224025827f01f9 0x6a40d88131026e) (w 0xe943328119032a 0x45437284bd0f0a 0x21c46285ff0ad6 0x10c445f8c0b118e)))) (q (q (q (w 0x24ac0df88b30172 0x20a406a80e70ee6 0x3743f18465083e 0x97c161408780ea) (w 0x59c0d481b10112 0x23141d3841a81fb 0x230c32084d309a2 0x3fc34f83068233)) (q (w 0xc5c4408cc9059a 0x84c08c80f5118a 0x5b4037827303a2 0x12f407e8d3d12ae) (w 0x140c4de820f118e 0x112c20f8465010e 0x1f8c0af80b90862 0x226416d81f901ba))) (q (q (w 0x35407387731256 0x27c3b940879052 0x27e45d80d501ce 0x128c25685b702c9) (w 0x7e404f85030a0a 0x10ac06a80e70ee6 0x18bc45d84c5097a 0x12b2043c087097a)) (q (w 0x8fc043409f898a 0x21e06e8185053e 0x26c207ec4bb09a9 0x191c231841f0272) (w 0x17bc17e85348233 0x3244eb81148273 0x59e03a8a8082cb 0x7ba0c9c0750dc1)))))))) (q (q (q (q (q (q (w 0x1d432b41ef80ea 0x8b603a870a841f 0x1ea11fc0751621 0x1d433a407b80ea) (w 0xa8e03a865a84bf 0x1c22161c0750e21 0x1d432542d580ea 0xdb603a83fa85fb)) (q (w 0x26521bcc0750b51 0x1d4507438d80ea 0xf6603a8b788757 0xdda1bac07506e9) (w 0x1d43d7437780ea 0xcc603a833087bb 0x1c7a024c0750091 0x1d44aa43e180ea))) (q (q (w 0xfde03a850e87db 0xcd21edc07507b5 0x1d424c433580ea 0x5e03a801687f3) (w 0x1a6a033c07500cd 0x11fc30b407580ea 0xfa21fec8bb07f7 0x118421d435f86be)) (q (w 0x302c40343e9883e 0x101e1d38a5c87ff 0x2341ec4409916a 0xd7e1af83fe811b) (w 0x16f428043ff90ce 0xacc0358860881b 0x16141e042b3856e 0x403589051082)))) (q (q (q (w 0x101c46b44458c12 0x16f4254863688a3 0x2bb430482b30bb2 0x76c59b845088cf) (w 0x1824159800110a2 0x1fc078885283b7 0x20c1a9884d00a2 0x1afc37f81db04a2)) (q (w 0x2bb4233876d0ece 0x110203fc3ff088a 0x132c31586170a3e 0x76e20784930916) (w 0x1fc0ed835310a1 0x2fea03fc3ff0002 0xa6203fc07f0b3a 0x3944f241db8bd2))) (q (q (w 0xace21284e88533 0xf21ffc2d70bf5 0xf621283c5098a 0x47c57289051226) (w 0x24da220c46b08e2 0x2bf459a4445957a 0x12e44a044418882 0x2bf46704451884e)) (q (w 0x29c2220c441126e 0xd2c2224467862a 0xc5443e434b8c12 0x1fec4648c5100ae) (w 0x21f21a5c34b0882 0x184a220c05708ce 0x338c1a544458c86 0x25e0aa80968697))))) (q (q (q (q (w 0xf1a233c4c90c5d 0x240a242c3a708fe 0xabc0b344998c5a 0xf3c58481dd054a) (w 0x128610e80510672 0xd24251cc0b1205 0xdfc48244a79142 0x18244a144b7894e)) (q (w 0x1bc0d681688977 0x2e6425d89050ca2 0x12dc253892b05b2 0x21b46058d04894f) (w 0xd6c25144a7894e 0x128e0aa84a710a2 0x179c12989cd194d 0x31943c786290bbe))) (q (q (w 0x2e6456944a78b4e 0x12ee2548904896f 0x1bb40a88c85096d 0x175c1ae876d101e) (w 0x159c15b80410c8a 0x1982020c8fd11fe 0x240c24c862f04e2 0x82c0fc876b0082)) (q (w 0xda431b85bd0412 0x20c425d863b0ca2 0x10648088b90642 0xd7424cc0d31205) (w 0x34fc40784b79172 0x10616c804105ee 0x22e425b84a3101d 0x241402084bb0c76)))) (q (q (q (w 0x1045db88a08083 0x32a429340418932 0x15ea251c3c90af6 0xf4c0e344b78416) (w 0x145c2ee8b550032 0x16ac0ef82b1049a 0x1dec3b386bf1392 0x158c30682110f0a)) (q (w 0x134a1e9c601038f 0xe9c00444bb895e 0x22e2004c555090a 0xd9442844d386b6) (w 0x126640784990082 0x2142233c15f08cd 0x119c481804109a6 0x6c404440418932))) (q (q (w 0x126623f845488cf 0x254c08b44d3893e 0x232226cc56f0b4e 0x27245ea44e386ba) (w 0x139e3bd84e592b2 0x10e432c84b30585 0x17b427b801b017e 0x144462d8517175e)) (q (w 0x12ce2368569073e 0x24f2274ca6f1191 0x169c5e744eb8c5e 0x13b64e489590ac6) (w 0xc7c3fd80011191 0x13f634c893689df 0x143e27784b91209 0x3072275c34909d5)))))) (q (q (q (q (w 0x353464e820300e6 0x2414271881f01d6 0x22c4317893d09de 0x1ce464850f09d6) (w 0xed2275ca710c19 0x36433984470912 0x2762003c007001e 0x1254263400f8b0e)) (q (w 0xb7400643b5835e 0x12c22944ef8bf2 0x143e02b8a9288a7 0x185a28cc1e51665) (w 0xe8c1f64521874e 0x18a42f38511167e 0x19fa295c2bb0d42 0xcc40ec82cf042a))) (q (q (w 0xa24181452f8c9e 0x14bc0e1821504ba 0xdb411683ed0d86 0xaec4e4852b0b62) (w 0x8541be41c38f16 0x2fa4695830301ee 0x59c37c807c84bb 0x1f607f80fb041e)) (q (w 0x4ca144c47102b1 0x2f7a046c131011a 0xf242914131856a 0x5fe103817e856b) (w 0x2a52103c2870fd5 0x40c227428781fe 0xd5c49a44238846 0x84c079850e889f)))) (q (q (w 0x25a226c44d0b32 0xeb400544c18982 0x6b44fc45238852 0xa5432883810706) (w 0x2f0c3c64295819e 0x43fa8937052a 0x216c495898f11fe 0x113c1a188ab0236)) (w 0x113e17384c08237 0x6cc260c4170061 0xa5f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1338767792904755849467804898082820),(2,8117409654083744333971),(3,8412706206641659748499),(4,9187509989582472282214),(5,10872832132),(6,65289927305006456155340946),(7,8449626716386238996644),(8,13872514559911377174593),(11,844301706370777174356961468422),(16,837755300987019292),(17,75264081839173659937538200),(18,842261101785809036),(19,125357748953229),(20,6383136465983084429365),(22,1148535015250239645),(23,60755754297986471634763909),(24,122060287901856),(25,10921229162901490114567),(29,16980410413),(30,118211795820646),(31,6715348961458999623708),(32,14228562004),(35,102265051390017),(36,180759195041015678651917811721),(38,1117020814115668071),(39,10920981438528873611281),(41,24483552076567813023670276),(42,2454463747326441799827081155461145),(43,974901),(45,2292179710789637620596498720129049),(46,1135043453592805421),(47,62870636635070971071570060),(48,905319193217540233),(50,206718655995932),(51,784728269739055697423424882220325795043284485180345155590),(52,17046937653),(53,1148483880039546905),(54,5903665253400882323589),(57,17047134377),(58,56494238589367620699950238495420882950),(59,815244452360388652),(60,94563704602649),(61,1823983139865886726),(62,267898183850559455327238934565401592238895234302394372),(63,344407132190557746632455404380336584826905),(64,774712053029412889),(65,13423403111),(66,1117020815994716263),(67,815237854216757292),(68,11678236816),(70,46524764862987405681015556848033628166),(71,6003892859837550505253113956696081),(74,1148510821765619737),(75,990894734305370260),(77,117109263663144),(79,120960709181594),(80,122060556402833),(84,130869245464505973024653331),(91,140202229817494),(93,11363649242107258019859),(96,12544182333623511719955),(98,11363649242107861999621),(105,253),(113,8449581680390569140357),(120,1148554808607285446),(122,544757697216916351233681203241),(124,31240913380765589101129951235070679341565734862852),(126,990910679237263519),(131,6288235307460345269194200354848786),(132,1135043454197235777),(133,98967590502465),(134,968384431072108646),(136,7969961824275611672678),(137,968374536876777616),(138,13872496543862660702233),(139,107599010140682713744089156),(140,299615644871582450331851030557),(141,61577013665836),(142,117659959255191),(147,810740300292562984),(149,2596457950851410635267056329064484),(150,1121522214451314790),(151,12483231802),(152,732891939128577146498091982856),(156,886400735277397584968231051287),(157,9371905355681153130561),(160,69218973125754597682880614),(161,815249400700018821),(164,10330573032681254363144),(165,99517815881786),(167,1693423836756582503),(169,1044959371652284455),(171,102814874492991),(172,1693423836756377655),(173,102815210102916),(176,124826203092707527279206455),(178,299617156656046260526568996889),(179,163424709612943488351884935172),(185,911162558709718158708312498217),(187,1026915284315275301),(189,99517815881782),(191,1031448572972048517),(192,4203851097823481878875399682963338270123171846),(194,94568201232428),(195,36574359961388218787110948),(196,10805829785),(197,102262970998904),(199,1148540510727225368),(200,65139108669730006770340270708363567123),(201,34154478955102280763031558),(203,68311061118291729234288742),(204,990910129817165977),(205,108208269694842651911053353),(207,959369537115234437),(208,11437373174605591011353),(209,70126036357782601903415398),(211,8117540287062253871261),(212,10805829789),(213,122060086403229),(215,10805813401),(216,10805813393),(217,10805780625),(218,122060287942837),(219,959369535504416908),(220,316949828990609012000148881444),(221,102262970515501),(222,107598382910851808959569961),(224,16912957612),(225,171559418097770752670808474860708755221857489365736223147762434052),(226,732891936841059273721734422549),(227,316949224417041256591032426537),(228,14362927207),(229,7010605021756537356391),(230,959369537115160723),(231,10920981453922304860198),(234,89464347821974261319671843),(237,8117540288163510394982),(244,7220854768124042736769042305794053),(246,3813592142563889999606603900427650984375795716),(247,170159296342010640582378275160472550424580),(249,842268249416818790),(251,8449369985366539518054),(259,56523960527012504185045016),(262,8707894651363544899717),(263,1783450743219552262),(264,127244165425920274380202025),(267,13872528070709923848245),(269,108203214796074094030086185),(273,10847144907794660253730),(274,10847144912193109418018),(275,92919941062758),(276,96218610196582),(277,100616656707686),(278,217710416461890),(279,837762449692139585),(280,100617059360870),(281,8412706208291262996680),(282,1121523864859893862),(283,819750800968704103),(284,837753101963763736),(287,163424709428498565612926271492),(288,911162558709718157055286845457),(289,16040444007),(290,999917328870744262),(296,136904567333065),(297,13872514559911377379429),(298,13872496543862459277337),(299,139652205051969),(301,16980344941),(302,65304613132084923109248317402902478852),(303,1765436344710070278),(309,140203706007647),(310,38690090871215358959190052),(311,107599010176718108034105380),(316,8449410519962276364451),(322,10920972448372451778596),(323,316949223531484943365775482905),(324,13872528070708044423193),(325,1062975417483559014),(329,819752450236145767),(330,9408681745840482754707),(331,815249400700051589),(332,959366238043398297),(333,1148520721262895167),(335,6678428501743675908140),(337,1841997538375368710),(339,2072604),(341,96718788444595699333849120),(345,999917329072070758),(346,1062977070777532518),(349,14020102025498220863580),(350,122105640140007374858846224),(351,97318390276254),(353,224307486228546),(357,1032480683002407275170045272084),(361,126035018231859363464044579),(362,216061149020226),(368,8449568167940607778918),(369,9297888682611179692156),(381,16979075125),(382,213862125764674),(383,16711884953),(384,1396149973036613654),(388,107599010140682712871411717),(389,8560307172581488124006),(406,136350717378613),(408,3726688201035088969732),(410,279806488216918093520376676358),(412,89464311009554755215458329),(415,812119194395164532798566768648),(421,1693493106257633321),(431,139103589367861),(438,222658218786882),(442,14610105065593773359110),(443,19345137664821423367127046),(444,973128469445687188617907683364),(445,93701159931524692765384726),(446,14499438098204019703812),(451,140200551833744),(454,32039338422149743168847878),(456,102262970998848),(458,1603340847951945795),(459,13208400242012188368963),(460,12544740816812287483957),(461,36573991003988746660323369),(467,16711885001),(468,11953940561512800755716),(469,51509978324425546537373823031492870148),(472,9150400301163202388088),(474,990906280720965785),(475,302088503152099492075334344726),(479,179226167279687),(480,16712007893),(481,6653437523476615024646991385231368),(482,118210990497894),(483,14362935495),(484,15369789542),(485,131406874599526),(487,89464311009550906924777497),(489,316949224232519763310613471273),(490,626434234238332274973526794260),(492,19344510362924130330869766),(493,421969742433686649593598532539770254524420),(494,163424709428498568361369796612),(496,32522202731541683661654457826701117160097912659974),(500,12544200349122673844244),(502,32039338422143145293692932),(507,484582861792471196922168561006293991604228),(508,14794797680813739851782),(509,16712007895),(510,136904767619136),(511,124258908299445),(512,7464758668540010178839251081625616),(513,13134550210374026240036),(514,6896603643066257528706991261392916),(515,16711983305),(516,136904566177856),(517,16040583271),(518,1044959371652358246),(522,1513254010118275088),(523,14027399313),(524,89464680084046718611824678),(529,103367511432038939214929939),(535,122060555853971),(544,139648245375095),(546,13872514559910437650497),(550,51512290915309538372503199791937151029),(551,959369535504416915),(552,125908578640073),(553,89464680084040121072164881),(556,299617156803692288304012959785),(558,117659824758903),(563,95668317438109),(570,14564384981),(571,1693419987257712713),(572,131407277744230),(573,2072797),(574,14564384969),(575,16711885015),(576,14564384921),(577,13872496543862660718617),(578,16711884999),(579,7464243683368047276317643259781161),(580,14564368585),(581,16711885013),(582,14564368537),(584,128108339978342),(585,16980353237),(586,14564270233),(587,14832803997),(588,1121518367436062918),(589,76170443923776332519440437),(590,13540234422471194910724),(591,17114587351),(592,49183545469678380495379195807093956631),(593,8707894643664815759462),(594,982954919705794484847643869190),(595,316950433453541335663001280548),(596,2089183),(601,59157542131308132142980326755477463046),(603,8707894637618642919526),(604,1810645),(605,122059750637661),(606,1810589),(608,999917878022242449),(609,14967054497),(610,1827031),(611,120960776274080),(612,139103052660764),(613,122060556402896),(615,23488880670),(616,122060556402848),(617,1148554808607260870),(618,999920078052524192),(619,36574175336301700571234329),(620,59153242270379607754841165492120002628),(621,10330573032681254363156),(623,89464680084043419808481288),(624,257522056795314166893839196185),(625,17046675485),(626,1032474637598514425730978979908),(627,933439434455684003739049041988),(628,17046708345),(629,13873095557799083974760),(630,8458074326306743374269866041704468),(631,65289927250954464466985112),(638,13873095524262166929463),(639,14647192232167689969698),(640,1071984269831225446),(642,15235047526),(643,11437841578103627202582),(647,1396146124611698710),(652,89464348029135995418124293),(654,1328622920084013102),(656,16712007881),(657,959382732597141666),(660,1044959371652808806),(661,34714633593499625999969099989949468020245004435462),(662,1071984269830963302),(663,999917878022185105),(665,108203214796077944535818278),(668,1071984267951915110),(670,131407277514854),(671,131407277252710),(672,128108474212454),(675,128108473950310),(676,136904835899494),(677,140203772993638),(681,255046176864330879080394727460),(682,136904567357542),(686,33618195288466169914749106137651775237715940376624),(700,1121526064956604518),(702,136903493492838),(703,136903694557286),(704,75264081834669508272357478),(705,1031433177661751398),(709,8191322758109136601190),(711,125355600715879),(713,115461271609446),(716,8191327264457543041126),(717,124826092376219787239112746),(721,1071982616738316390),(722,13134563722822712401961),(736,954873080286224409),(738,1648378493627318318),(739,968384433085423718),(740,616563358463453651052084396134),(741,1031433178601300070),(742,860287594587676818),(743,136903694819430),(753,10219793473103403728900),(754,138550948823105),(761,2474746155116704740840080767598614),(804,14351864145614343290884),(807,14647012050793696116740),(808,140200551866512),(809,14794586003383372529668),(814,299612925305010673274476331028),(815,3481897),(816,121508585619588),(817,3514709),(818,3547417),(820,117110136389781),(821,126033911292098154030465044),(822,3252489),(823,2760969),(824,8449581680389965389972),(825,8117540287063797440674),(829,108312969625746),(830,104466155413667),(832,111227706128470859347492968),(833,15385134061506068627506),(834,95668317429913),(835,125906229436562),(838,3252503),(841,16711491696),(842,9408839376774907486354),(843,3514649),(844,13872496541113680142391),(848,13134568226422339739683),(851,3481959),(854,968376734759198867),(855,3186983),(856,13872496543863264518185),(860,118780098020886115820675078),(861,102266662387777),(863,3547433),(866,16912957493),(868,15237560108916392214578),(876,3547447),(878,3350845),(885,2109625641027444592700024500305942),(886,3547457),(887,15168364722),(888,207996898847158477818741964804),(890,3252549),(892,3252551),(896,3481969),(897,3514697),(898,3800421132487614603289),(899,124259244089522),(902,1135006073418686504),(908,6899897530218219479152),(910,1031423832416952468),(913,841869352860943665953132683284),(915,3383639),(918,109412279795844),(920,9150400304462475493524),(923,1031423832416788613),(925,124826092412243085223149587),(926,774708206148550700),(929,13872496541113881657409),(930,3449189),(931,4722911477805097984036),(934,3383655),(936,139648849559684),(938,1026909785281298532),(939,729668911339962396),(952,810737003167514676),(953,89070240825408),(955,1116981777828708472),(958,3449209),(959,729666712316706840),(963,1134996176338190460),(965,3416445),(968,71946574860353840919886549875855400968),(969,12617996332616766644249),(973,12618117933655130808342),(986,1396149973036736550),(988,1396149973036736534),(989,138550546104385),(1082,7416487432919978786868),(1089,12544240881519320178708),(1159,729669461565677620),(1168,959366238043398301),(1173,102815948365981),(1174,8707894651364685750405),(1185,74960116246199239808581780),(1187,846844682090604492249562013718),(1188,108203030288100962167349295),(1190,3416373),(1192,990909029164671124),(1193,316950433453518819314602049624),(1196,3416405),(1197,140202162569366),(1198,3481957),(1199,815240603264786496),(1203,3383607),(1206,886458763938104537794700689430),(1209,70126147164364328548991108),(1211,217903139613466025860607934472),(1212,999917878962200774),(1213,3547445),(1214,963880281621602393),(1215,886400735498763035597200613417),(1216,15168348338),(1222,972895731307823254),(1223,16980287645),(1224,2072789),(1228,125908175700131),(1229,26307452958),(1231,140203706212542),(1232,99516070494248),(1235,810718859547385908),(1238,92919001186368),(1239,13872528070710259277909),(1241,92919000727604),(1243,139103590645933),(1244,4722911469007931088964),(1246,16980418733),(1249,12544330953511867547668),(1251,120960776315028),(1252,3416421),(1253,212947450041573385342862540804),(1254,3088741),(1255,841892317396766186440424194068),(1256,59489240908062784699889769356160589865),(1257,4464575992130372706340),(1258,1387138925356941332),(1262,3088681),(1265,9335097462319832539309),(1266,99517413482644),(1267,38690090808138572675448852),(1270,85770296492097),(1274,8707705475438841536675),(1275,138548666081304),(1278,108203214782563847118823462),(1279,12618104422856315822087),(1285,124826092412250233525387314),(1293,138550947881005),(1294,102816619552941),(1295,1062977070777671843),(1298,138547123134529),(1300,13872528070708245897257),(1308,8560320698775009304709),(1310,1039908322795406712847607537709),(1311,89464311135655545251635236),(1312,11437445230550093021225),(1313,13872789270140784484410),(1314,13872528070709319639065),(1316,1026913082406707240),(1321,102761941677051505598177305),(1323,16979820572),(1324,84628054328766330044620820),(1325,84630747607461879957626900),(1326,136904567357641),(1330,1032473428561955796012945842181),(1331,107598567396306945705582628),(1332,13134568225872584286281),(1333,32644797613767974040444964),(1335,139646634762305),(1337,4464580490782332067860),(1338,1400686012485402712),(1339,66497819940298878983766128),(1343,31133566412661804620914708),(1345,12544339963460102823956),(1347,1031445275377049801),(1352,990910129817329812),(1354,38690090763120720625704982),(1355,102816485245076),(1358,815244452360765504),(1359,113945612425733335698423846),(1360,118761685827734),(1363,84628054247692739853574152),(1364,84628054391824420939399176),(1365,113643749955255696165109847),(1367,8117409653533988520083),(1369,124826092412248034099478578),(1372,6896318882398371636432019523182612),(1374,13872514559911377379369),(1376,12544339963460102824004),(1380,121510532145350),(1381,12544200349122673451028),(1382,107598235323379625314517013),(1383,121504424001589),(1386,117659958976631),(1387,139100973129909),(1388,140200283398314),(1389,14647012061241271173124),(1390,11437445230550093045801),(1391,810733699196215324),(1392,567041525171874219228609716263),(1394,1144024266716422233),(1403,13208364209366676987945),(1404,89464237222574612355031048),(1405,886458763938104537795170590761),(1408,963853891261898837),(1409,102266125385793),(1410,990894733097410708),(1412,89464347821972611783745544),(1413,911162558709718157057434427433),(1417,9298280537558256238664),(1418,1396170314471628838),(1419,1135009369000779805),(1421,999917878961684551),(1422,9297974263098257735804),(1423,99139259480963673854910532),(1424,837768495126552628),(1431,12544200349672429494291),(1435,89464679944432381115793433),(1437,13208332683067693391913),(1438,1337635617702215768),(1439,107598235323386772274356229),(1440,102266662002753),(1446,118209580097588),(1449,12752158772),(1450,111225898279994892218408969),(1451,13134568225872584024105),(1452,9297974255401676275756),(1453,1261056275853246471),(1455,855784546461073431),(1457,990910679572963476),(1458,13134590746069945851940),(1461,16912842805),(1463,84628054220671142089334792),(1464,6896586310089920551600577051271188),(1465,11437512782895235981337),(1469,69217681669002059599462444),(1472,1531272257522393108),(1473,6247281772059056059876542721105940),(1474,2393542236975084175330592359088136),(1475,12544182333624451440660),(1478,36574175403855696391118880),(1481,89464347903035205851840537),(1485,10920940892388331929605),(1489,94565583691817),(1491,819754096349077556),(1492,89464347776934416151093256),(1493,1513254009849815056),(1495,13134568228071808999492),(1496,316949223900406283800890515475),(1498,1693423836756508727),(1502,36573991008492346287743012),(1507,15168086163),(1508,1116992225403764856),(1509,2109598406346506581414622848909320),(1510,999920077649698973),(1511,7221379650771543236786418746949652),(1515,8338788606713825362083),(1516,12544348967910376710169),(1518,104466155479194),(1520,16911867933),(1521,3726625148993387438105),(1522,138550545227805),(1523,959369537115160729),(1524,14499438109751106387972),(1525,4169428086949006385193),(1527,1616858794599186520),(1529,13134590746619634556964),(1530,13134644792563942072356),(1533,16980476117),(1536,107900798693555476030062617),(1537,17114710231),(1541,2072733),(1544,1117020812907782296),(1546,990910679707459780),(1548,8412553066102185599013),(1549,65289927305006456155340949),(1551,93696104951668803683893295),(1557,990909030103941189),(1558,89464680070535919931039782),(1560,7708197101385844351988185783042116),(1562,837740457580044346),(1564,1135033010379825176),(1571,49186790657690541945617043362045624329),(1572,89464680079549716725309476),(1573,9150616484391481917560),(1574,76774906955189633609343124),(1575,119988322805682997972582406),(1576,13872514559911377305665),(1578,1135006620221620264),(1580,1031423832416870548),(1582,881516071130456509336536031252),(1583,8449568153097066619037),(1585,8449599694786998206597),(1586,127244054745455832122859556),(1587,316949224232393642728898199577),(1588,933445479859576853178115334164),(1589,2596457950851226167821371431362580),(1592,107599010140684363212816420),(1593,125357748199465),(1595,810740296265924657),(1596,1135043460841013357),(1597,138550679355445),(1598,207998410152006948694886785030),(1599,1643063366544856558554850835611652),(1600,15385071002865149321257),(1605,11437512780695071825939),(1606,93696104699460626340290579),(1607,11437445230550092947478),(1609,1031427131153162388),(1613,12618036868861838139465),(1614,842272647731814548),(1615,911162558709727164254541455369),(1616,102762421292397422382063641),(1617,121510330073116),(1618,9335119972063175688236),(1619,107598567396306946577735716),(1620,116561655931021),(1624,990910679573217413),(1626,16980353052),(1629,16912711733),(1631,140200283398301),(1633,17114521790),(1634,87971467526284),(1637,963870386016935960),(1639,972894623742074901),(1640,1148536666665427142),(1641,15168135315),(1642,837764097080041516),(1647,7951551351285401217082552576704534),(1651,136904835653801),(1652,109959283810345),(1653,124258908332215),(1656,102816485113893),(1657,117655865319536),(1658,1144013822027309205),(1659,900812292571865128),(1660,12544330956260780974100),(1664,9150400307211321622648),(1665,124257364754602),(1677,1135009371953569832),(1678,114852675792889671651598413),(1679,1117018610058854465),(1682,13872528070710259261465),(1686,89464975272481545563455496),(1687,1116993323170463796),(1692,9297983254902872915992),(1693,107599010100150317097787460),(1694,15168061595),(1699,124258908332195),(1702,959369537115160733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a08dc3530235 0x62404445358852 0x122422841b38366 0x14ee23a8cd088a3) (w 0x115a2a1c2690b71 0xb544cd4457898a 0x14f431b4545970e 0x153e18c883c8a7b)) (q (w 0x76a2b0c06b1275 0x1584462456588ea 0x26322a7c54f0fee 0xd2c49e456188ea) (w 0x15ee1d385ce8aef 0x1eea2c3c09510c1 0x1f6c424885d0646 0xd5460587fe8b1b))) (q (q (w 0xc8c421858d1092 0x1eea2c6c7db10ba 0x1c1442283170c3e 0x155404180f110a6) (w 0x208442b8251109a 0x2144430848b0b0e 0x21242c6811f030a 0x1fc42f459f90ba)) (q (w 0x211418b88430b3e 0x20c07888530e0a 0x216c1288555109a 0x15342c3882110ae) (w 0x614428848b0c2e 0x2124430858d023e 0x2644428407f90ba 0x163408f818501e3)))) (q (q (q (w 0x31c4600884c84a3 0x1124535839d0afa 0x353424b80eb03a6 0xd24097835d0ffe) (w 0x185c2a68317108a 0x47c0c288510916 0x161c4108ba310ba 0x1fc2d388490b1a)) (q (w 0x21243dd825110be 0x172203fc85b04a2 0xf3438285550916 0x3282128c23b0896) (w 0x8742874587802e 0x210c18a81848b1b 0x16a61ae87fe8b3f 0x2144421802d10c1))) (q (q (w 0x212442f85a90b3e 0x16a625c8442805b 0x2dea007c503001d 0x167c07841fb83f6) (w 0x148c224402d805a 0x3c624984890ce6 0x18ea291c2d71301 0x11d460a459f8952)) (q (w 0x84c4fe822a8b63 0x1aec65f88608b73 0xb417488490216 0x42e2318852805b) (w 0x1cea2bac5751725 0xbbc0eb8c4f09fe 0x1dc14544ff80ae 0x189c0e9840480ef))))) (q (q (q (q (w 0x151c03b884313aa 0x1e144bd88570b3a 0x1804307877b12b2 0x1de03f802d108a) (w 0xb3c16884a50879 0x2a5442944058be2 0xda41b88cc3099e 0xb44228601060a)) (q (w 0x1cea21ec86100fe 0x157c4bf44a585a2 0x157c5f784cf8c02 0x87c0f745c98c02) (w 0x10fc597801f020e 0xb1c4f3862719f2 0x8b4346831f1086 0x1dec2ab896712b2))) (q (q (w 0x8ec30780770ef2 0x2114300884b0f42 0x169c03c87db005a 0x16b42d0807f0c82) (w 0x2cbc627407790b6 0xfb20f7c9e70c4e 0x2b8410a884d0742 0x214c2f88421020e)) (q (w 0x1e8467c843b087e 0x1fc01688450c02 0x87e425822d0d1a 0xe8642383491091) (w 0x211a21dc0dd155e 0x7ec4248349152e 0x3740d7843b8876 0x87c25784b50ffe)))) (q (q (q (w 0x256411681ef1086 0x15c43bc877b12ce 0x215c03b8821157a 0x169c32085a10b5a) (w 0x1e8403c87db10b6 0xb442286011096 0x37421d407780fe 0xf3402640798ffe)) (q (w 0x129406083a90e46 0x8b427f83ed0dea 0xc1a060c2c70a12 0x8f412f8107020a) (w 0x164a083c68b0572 0x16fc2ca86c9083a 0x1fc01688450c02 0xc1c0be819283df))) (q (q (w 0x7bc2eb823d0606 0x30458280db0e7a 0x1804304884b0f42 0x211c16381af12ce) (w 0x279c0eb81e103a6 0x1fc01688450ae2 0x33c55740c19042 0xd3442386230182)) (q (w 0x25ec3bc80791086 0x25643c087010f0a 0x1ffc0d784b1095e 0x2af43bd82cb096a) (w 0xb442286011042 0x1e603b807f0c82 0xb340b58155108d 0x1de430c84f50d92)))))) (q (q (q (q (q (w 0x21143008821157a 0x30606e807f005a 0x175c59d827f0b89 0x51419a83bf00c2) (w 0x2a407981010206 0x1e840b58147029a 0x1fc2b8802d108a 0x1ffc42180dd109a)) (q (w 0xdb43af822d0df2 0xfb420283a11096 0x210c24a80c1045a 0x2e0c350884d0866) (w 0x215c55c830909da 0x212c3d081af00f2 0x25ec3bc874d0ae2 0x1e0438089c90f0a))) (q (q (w 0x1ffc25884af12b2 0x2af43bd82cb096a 0xb442286011042 0x1de03b807f0c82) (w 0x61203cc0930481 0x7ec17b407780ee 0x210c3ff82d9155e 0x1de03b885a8153)) (q (w 0x614424831f0f75 0x61203bc0770c3e 0xb3c2f140c1863e 0x188425286c9019a) (w 0x40621a801d0a16 0x8742e285d710b5 0xc14183838b06de 0xfb41b680a70ebe)))) (q (q (q (w 0x40431486a10bd6 0x212c3d0801d0746 0x1c044e4877912ce 0x1dc174835d0f02) (w 0x1e2c32182bb0ad6 0x211430080110ef6 0x2084000807f005a 0x2cfc0e141018182)) (q (w 0x40421c85ed0842 0x212c3d0856b0692 0x25643bc89670c86 0x2124008877b1392) (w 0x211406088210c02 0xc0a080c07f005a 0x194c167821502ae 0x26e400e80cd0d12))) (q (q (w 0x7ec05286ad10a6 0x212c3d082d905ee 0x211417480b90c02 0x33543ff807f005a) (w 0x190c0c2810110ae 0xd743bc89670002 0x30441086010022 0x212403f802d108a)) (q (w 0x29c21e401d80ee 0x259c321807705a2 0x211430080110ef2 0xfb439a807f005a) (w 0x2ebc350801b05aa 0x212c3d086270a2e 0x1804008877b1392 0x1dc21b802d108a))))) (q (q (q (q (w 0x215c03f856b0962 0x6bc1a488470152 0xd743ff801d095e 0x1dc05c8849030a) (w 0x76060882105d2 0x922016c2d11919 0xfda00ac0150036 0x1de2f684211a76)) (q (w 0x2daa054c6230d05 0x7600e88430c3e 0x1712060c4b909a1 0x3362888baf09e6) (w 0x147c28d840d0ba9 0x1a1c17b41018b3a 0x55e2818d46828f 0x217c1978c0b1605))) (q (q (w 0x311c69641858692 0x8841b78b148387 0x7be3a689671292 0x307a0fdc5bd0d01) (w 0x165c505421f86de 0x10ac085801c8443 0x12a40d58bcd10a2 0xd743ff8861097a)) (q (w 0x1fc42f8185108e 0x11d4221401d81a6 0x23c03e407f884a 0x2fa414781d9060e) (w 0xefc37b825d06fa 0x87457b8b3b1916 0x2122047c56b0c02 0x11d422b401d803a)))) (q (q (q (w 0x153c449410b884a 0x6ae1cd8822830b 0xdea116c1a908cd 0x114c28c85bd00fa) (w 0x1d3c35b8af71292 0x156c10e86050da6 0x1be4107407d89e6 0x33606685d68483)) (q (w 0x1bc342890f0049 0xe0432888011256 0x187c5a0835d0f76 0x103c263402590fa) (w 0x96012886684bb 0x94181c0d310f5 0x12bc263402596a6 0x2841c3863a866b))) (q (q (w 0x1f721b6c4a90972 0xdb4436437b8002 0x254000811f064e 0x21b4245860910ce) (w 0x59a1c3c8670002 0x1d344bf896d09f6 0xe6e10e860512ce 0xe8605e84b10661)) (q (w 0x220c21c8117018e 0xe7c20f89591392 0xe1c01287dc8753 0xe1e03b8438804b) (w 0x1bf44e48a6500ed 0x11bc1cf8bcb07c6 0xe1a03bc0510ada 0xe7c4ac89c914ca))))))) (q (q (q (q (q (q (w 0x21f21c3c56d08de 0x83400e4025804a 0x6c420b84d4841b 0x1036328863e880b) (w 0x14c42de84050bca 0x13cc30687790e9a 0x125c54388730aa2 0x25e41dd887b0c86)) (q (w 0x9443c85fd093e 0x10145f28800880b 0x127c4bc887510d2 0x21bc239886908be) (w 0x21e4238886d08d6 0x1016433887d004a 0x127c4bc83e50995 0x21f421ac493182a))) (q (q (w 0x21bc4368869080a 0x117c235847108e6 0x232202c02510f2 0x12d41f680bd09b6) (w 0x10ee3c58a651a3a 0x219a21ec7791769 0x5d44a3443f86b6 0x16bc2eb446782f2)) (q (w 0xc8c3f144c78c82 0x1ae03587d889eb 0x1762100c2010039 0x170c38983cf1756) (w 0x14440b386490552 0x3dc01a85a70d42 0x159c28c845309e6 0x447c44ff843a)))) (q (q (q (w 0x1414005450b8fda 0x146e00087f08a0b 0x340228fc4651709 0x4bc40d801d052a) (w 0xd241ae835b05ee 0x12de25b801c852b 0x126a057c0af01dd 0xc9a077c1af097a)) (q (w 0x4ca0a0c48f0282 0x337a099c0ff08ca 0x16ea247c0ff0d72 0x269c309453184d2) (w 0x15b601288790aaf 0x9443c89a70c1d 0x21e42b788768b27 0x13741594595804a))) (q (q (w 0x17f422e859510d2 0x9443c887d0b26 0x171c3ee42b38ada 0x21b42ca800110d2) (w 0x180422e82b310c6 0x9443c85930bfa 0xace01288790aae 0x14d41e381f7001d)) (q (w 0x72007c4250852 0x2b0468e41f7936e 0x13763c589590746 0x330c31a830d0b15) (w 0xf1429485390bea 0x17f43fd85ff0fda 0xb5c23c86ee8aaf 0x15c3ee85ff0fda))))) (q (q (q (q (w 0x256a23cc5570bfa 0x1fb41e287fb061a 0x11e44cf85fd0bfe 0xc363fd85ff0fda) (w 0x11e632382111479 0x44428282d70ddd 0x15c3ee85ff0fda 0x17fc3f6847d0bfa)) (q (w 0x1fec2ff818e8223 0x105c29f83f2831f 0xc3c089863f00b2 0x8c41e2847d0b32) (w 0x1fec2ff87ed031e 0x1662fe8111061a 0x22088c20b0039 0x150c5fd4113862e))) (q (q (w 0x82e4de801c831f 0x3162186c5ab1615 0x30e43f8430f85b6 0x31443bc874d15ee) (w 0x1f8c2af86010c3e 0x14fe06987f887e7 0xa0c0b343f387e6 0x48c09080150f22)) (q (w 0x2e6c4e541218d7e 0x4a41244123879e 0x2fa41be830703b2 0x322c01c83bf0dee) (w 0x314446141298a32 0x2bdc3a6877903b3 0x155e491855f0c02 0x6942e9816312a5)))) (q (q (q (w 0x11cc52c801f07c6 0x11400a83bf0492 0x83c0b386a30df2 0x48c1c582a907f2) (w 0x13ec3e280ff01f6 0x2bec4b6853708a6 0x322c1cb84cf15ee 0x1d3433286bf0e06)) (q (w 0x1de43c2878312ce 0x18042ab8641157a 0x58e1f9821d0abe 0x1d343bc86010905) (w 0x22d421a88b8834b 0x11cc22f88bb1192 0x17240d288c708e2 0x157c45f84f315ee))) (q (q (w 0x114c5cd839a8717 0x1d340f786bf072e 0xadc10e87790f0a 0x11ac21a890883df) (w 0x23f449488dd08be 0x1a645228613124e 0xe2c000864703de 0x18420f7c55f0c02)) (q (w 0x248a1c5c55f0c02 0x58c3a68af703de 0x96c28843f987e6 0x157c24985b1073a) (w 0x1d04486893509e6 0x7bc1c5846b1246 0xfe43bc816307e6 0x143c0928a7e84b7)))))) (q (q (q (q (q (w 0x104465886d0252 0x2bdc3a986d904b6 0xe2c239846b1246 0xfe435a8779022a) (w 0x157c300816303de 0x237a092c3f3043a 0x24d4249890d150e 0x157c3008b3c8253)) (q (w 0x23fc00088c282c7 0x24f212dc3f303df 0xf3404189110a76 0xe2e092825b0252) (w 0x109423a8c1b00fd 0x20c1c58493121a 0xbe412d8129079a 0xac40fb4129824a))) (q (q (w 0x239212dc21d079e 0x114404188d90a76 0x90212dc49304b6 0x48c1df80fb0552) (w 0x14dc4b684fb0072 0x1d346458397099e 0x874229860112ce 0x4c1cd42418abe)) (q (w 0x13415481d312e6 0xf341e7833909e2 0x1d341208397099e 0x182412d86110ef2) (w 0x114c092823b0c02 0x157c1f9821d02c6 0xe2e208838c84b7 0xe6c37c801f0786)))) (q (q (q (w 0x13e407d82a9041e 0x25b402883cf0672 0x1d341208703099e 0x114c3bc878312ce) (w 0x157c1f9821d02c6 0x96c46887cf0c22 0x58e094855f0c02 0x49447184511205)) (q (w 0xfcc0b1847108e6 0x20c29d8ae484b7 0x25f21c6c493150e 0x22e21c6c38d08a2) (w 0x180412d838d0d62 0x58c2388129024a 0x1afc120425b87e6 0x11cc12d87790f0a))) (q (q (w 0x4a61f9812902c6 0xe6c00f838b07c5 0x1441e783390552 0xd407d84f908e6) (w 0xe5c26784530482 0x1d3435f870312da 0x1de43c2878312ce 0x8742af8601157a)) (q (w 0x1ee03d82bc82c7 0x192435482ed03e1 0x24e0498a59002a 0x48403d838f14b1) (w 0x157c19c84a10126 0xd435f8665043a 0x2dba03dc28301f6 0xdf41518045002a))))) (q (q (q (q (w 0x1ec1df86f70df6 0x48c14180fb0cca 0x157c10e86bf006a 0x1ee23888fe808b) (w 0x1ec228856112f9 0x3cc27d83bb008a 0xe5c267853715f6 0x259c3a68c8b12da)) (q (w 0x157c30087790f0a 0x58c0928509043a 0x58c0ec83f30252 0xfcc2af86010252) (w 0x69453a896c808b 0x157c30080ff08d6 0x1161f98045043a 0x183203dc1e113cd))) (q (q (w 0x157c30089670ef2 0x3ee336820e8127 0x2bec090c74d0879 0x21b2091c0930abe) (w 0x2a7c23b41258082 0x48457b4129877a 0x34c49a41218abe 0x58c1ab88c282c7)) (q (w 0x324c06e89ec834b 0xd24455835b003a 0x58c02288771186 0x58e0b18557034a) (w 0x2441e880fb0385 0xdbc15b85db0496 0x114445c40fb8072 0x5400c81d99386)))) (q (q (q (w 0xae40c983750c9e 0x1dec4ac87850d7e 0x31fa00cc601157a 0x176c5cd85ad0122) (w 0x1afc32080190bae 0x2af43c087010f0a 0x76200cc8b50c02 0xdd43278015003e)) (q (w 0x92412582b90326 0x4a408188b50032 0x256409088bb117e 0x133c27d83970ef6) (w 0x25b40be80fb0072 0x1de43a685370126 0x1e1435f87810e02 0x19040918601157a))) (q (q (w 0x874022811f02c6 0x125c0d340198abe 0x64e15c8c9e8123 0x8742af86010251) (w 0x2444652862c8253 0x231c4de88be834f 0xadc15881d9803a 0x786090801902c6)) (q (w 0x180432f87810c19 0x157c5da41f18abe 0x70c33784008483 0x14dc0c985db07a2) (w 0x1de43c0874d0e02 0x157c30081e10482 0x58c022811f043a 0x1234338419383e2)))))))) (q (q (q (q (q (q (q (w 0x22d445f829912be 0x7c4e188671172 0x83c627837d002a 0xe40be8103020e) (w 0x14dc4b685ef09f6 0x1d344ac8397099e 0x47c30087790ef6 0x9240918093008a)) (q (w 0x4a400e82a90572 0x92c15882b7034e 0x7c42af821d0326 0x183400c812102c6) (w 0x231a00ac55f0c02 0x64463403981a6 0x34c0b180150c8e 0x1d3426289d0802b))) (q (q (w 0x5424086b512ce 0x10640ec4019808a 0x190410e855f0032 0x1d3c2e88c808207) (w 0x8740818af7185a 0x127c46440198032 0x2ed43bc874d13a2 0x12042af80190126)) (q (w 0x14da00cc045002a 0xdc43a6870101f6 0x48c0f887790f02 0x180400c86470d62) (w 0x11408f821d0abe 0x14dc1dd8ac88033 0x230a049c6d50d4e 0x6600c811b0032)))) (q (q (q (w 0x544d38b4d0245 0x6600c88670032 0x48a081c36b1191 0x24f2081c10309d2) (w 0x3ec49b410795ae 0x1e043a687010a6e 0xdc40838c510ef2 0x29bc09181f106d2)) (q (w 0x47c10e855f0c02 0x22c44648019008a 0x3cc05b40198206 0x157c3008093191e) (w 0x6cc2688369043a 0x127c66186370542 0x11400a84810032 0x6620287dc802b))) (q (q (w 0x72022c0910039 0x1904253409184ea 0xa3414787b48127 0x3ee130801c816f) (w 0x40e17f841b0061 0xc7c083c1a510ed 0x22ac64e80808247 0x443bc89670342)) (q (w 0x21dc00088ff01d6 0x24cc23586010236 0x4609187f50d26 0x2434008898f1269) (w 0x23fc075849700fe 0x21dc09187f50002 0x1455740118236 0xc4c0088890800b))))) (q (q (q (q (w 0x46461811b10ee 0x23fc000831f0fe9 0x230c08d88771322 0x46e4fa801c8103) (w 0x4440c835d1185 0x2a9a008c081126a 0x1c6453b4081817a 0x193c0a4820e8247)) (q (w 0x77464782af054a 0xce425083cf1612 0x2ea2094c21d00a2 0x12f409141498096) (w 0x22ac1ae8819035e 0x230c1ad801d0692 0x7bc06989350fea 0x3cc58d81388247))) (q (q (w 0x7209cca41191e 0xb0400e416383fa 0x64e104801c82fb 0x720d2c1f90039) (w 0x16d400e41a783fe 0x76613e801c8387 0x720eec2770039 0x9a413241e184f6)) (q (w 0x7c6131801c83df 0x72038c0710039 0x9cc00e41f984e2 0x1be037801c83fb) (w 0x720ffc9e50039 0xa400e4209943a 0x83e1348ba28053 0x72120c9e30039)))) (q (q (q (w 0x313400e42498cfa 0x96e490801c8497 0x72130c71d0039 0x24ac00e42639926) (w 0x9c61348b6a84cb 0x72139c2690f75 0x317c00e4275852e 0x9ee4a1801c84ef)) (q (w 0x7020bbc26902ed 0x7cc00e41c184d2 0x9a615f801c83e7 0x720cfc19f0039) (w 0x24b400e41438286 0x7664e801c84fb 0x125c075848b0885 0x112433d82f6851b))) (q (q (w 0x3ac12d85f90852 0xa36245828d092e 0x201a147c1a50cf5 0x13ba14bc351010e) (w 0xc5c2aa82610106 0x264449e42998646 0x95c146881f06ba 0x22fa146c8c90646)) (q (w 0xd743eb42a58a36 0x48c27881168553 0x154c39081a312ba 0x10c419083170872) (w 0x4ba157c39f03a6 0x12d43eb8349000a 0x1f9c20f82af095e 0xe9c24286150fda)))))) (q (q (q (q (q (w 0x1fe4304845f08fe 0x1fb2002c2f50646 0xdc4601839308ce 0x175c02483d70b7a) (w 0x1d9c123824d0bba 0x259c39386ed0d7e 0x299c3a0874b0e8a 0x191453585cf0fce)) (q (w 0x153409185a7056e 0x1dfc05280050c2e 0x4440c981a5054a 0x1f8c218828d03a6) (w 0x1f7c19087d90fca 0x1619187f9062e 0x4bc54b80870551 0xc8c3f186090692))) (q (q (w 0x1600283230ff2 0x104c1ec83dd09bd 0x1e4c09a83e302f2 0x1bf406180bd018e) (w 0x25dc39486910d6e 0x420f80ff0752 0x1261cf805108de 0xcfa05ec53d09dd)) (q (w 0x1d2426987030776 0x74c3b98a67085a 0x21c0ff82f704ea 0xc8441488c3051a) (w 0x1a4452d8030818f 0x30c03b8387081e 0x2f40638807096a 0x22ec1fd849f08fe)))) (q (q (q (w 0x11bc02885a70092 0x44c45a8c73054a 0x10c4191828d0af6 0xc8441487b11166) (w 0x446183171102 0x1de24f819a8093 0xf6c180829b025d 0x2724229851909fe)) (q (w 0x1b6435f87631916 0x1dc3a9874f0e9a 0x156c10e86050c12 0x116c0588694817b) (w 0x297414c808309a6 0xa3424f8323062e 0x13fc18340b188fe 0x1b6435f89c90ec6))) (q (q (w 0x1d4c3a7874d058a 0x2c41528077017a 0x22cc4618323051a 0x2204024821d0c0a) (w 0xc840008829062e 0xb640c583b680ef 0x256403e40b1858a 0x2fd44e4807c817b)) (q (w 0x201c04382f703a6 0xa9405880bd17b2 0x1c1445a83a714ba 0x1dc45d841f01fe) (w 0x231c41488810092 0x446188b30f62 0xc5c1468609000a 0x14d2002c3230642))))) (q (q (q (q (w 0x12a40da40498326 0xa3400280410916 0x12417b400581a6 0x2544223804183fe) (w 0x4440b188368093 0x1f615288fc80ef 0x220444380010fbd 0x15ac1cf83f6810f)) (q (w 0x15630080548163 0x161a05ec0111075 0x235a063c469083e 0x240a0bcc7e70002) (w 0x14620c5c7f90002 0x23e2b5808f043a 0x66e16e80d904c1 0x1f5c4038095103d))) (q (q (w 0x18a204ac609064a 0x1e2c17781bd199e 0x201a0d2c94d1392 0xc9a0dac7d70002) (w 0xd6c40e4095812a 0x25400288071322 0xdb204ac1b5101e 0x4407881f0916)) (q (w 0x2563eb8095100e 0x32ea0dac2a10365 0x254191802501a6 0x16842d683ec812b) (w 0x1440408128837b 0xc16786c88253 0x12940f4808f0866 0x13cc3a38a690a22)))) (q (q (q (w 0x259c23885fd0aa2 0x1e1435f87790e9a 0x23e144877b1392 0x9d61b386dd0585) (w 0x2002144c5a71031 0xa4c0e8428d862a 0x1d5c28181f10236 0x98c0a1831501a2)) (q (w 0xc7c14488150222 0xd6c023880105b2 0x201c00087d706ae 0x18fc40f40478b3a) (w 0x17f409c829386d2 0x1943bc874d12ce 0x206c00a85bd0abe 0x127c40f4139812a))) (q (q (w 0x4e418f87fc8533 0x200418a88030532 0x201c00087d70902 0x414687d68273) (w 0xe0411b429b900e 0x16fc40c42a583a2 0x20243cc84a507da 0xaa604a881b0bfa)) (q (w 0x188c541802d07d9 0x1a841d182a90c32 0x1e64279851103d2 0x259c02385fd1012) (w 0x1dec4e489590ef2 0x157c403864302b2 0x87404a881b002a 0x7c41528248802b))))))) (q (q (q (q (q (q (w 0x50c06887570a06 0x5440a82610222 0xb641ad831f0ffa 0x118c1a488051002) (w 0x204414d8803103e 0x201c00087d70272 0x201c1ab80951036 0x11e069881c802b)) (q (w 0x18745594015802a 0x2e0c31389ce8273 0x20720acc4710192 0x201c14dc0d306ae) (w 0x20741ad8806854b 0xd2440e42a981a6 0x2042157c80701a6 0x1e64266829903da))) (q (q (w 0x5404a881b1012 0xae4045840c8573 0x12c438b80b1082a 0x20243cc852b0c9e) (w 0x1a843c587790e4e 0x17743bd89c90612 0x1c042d385d70b7a 0x190415b85710f02)) (q (w 0x34c40e80951036 0x5d415142bd9032 0xa4c0458393060a 0x1de44b38799081a) (w 0x180403287850dda 0x108a0bac0951036 0xa6415c881108da 0x17143b08175099a)))) (q (q (q (w 0xb44210821f0442 0xc242eb85bd057a 0x207432085a70d42 0x1de4393896701a6) (w 0x1e04380877b1392 0x200c300801500ca 0x15c41578805051a 0x1ff415b80951036)) (q (w 0x1f5c1528801063e 0x207c40388190002 0x8860f88d0282eb 0x98c39b80d10eae) (w 0x200416c80150792 0x5d440a4015854a 0x1f5c1578805002a 0x5615488070002))) (q (q (w 0x3320bac5310569 0x1e04380877b1392 0xa361578804819b 0xcac28281f1032d) (w 0xbd407280d90cd2 0x31f20cbc19f05b2 0x1a8463884a70806 0xa4e2b885a70bba)) (q (w 0x2940238263102a 0x7fc0e98757049a 0xa340cf8197152e 0x1e6411d8571056e) (w 0x1e1435f8015101e 0x1e04380877b1392 0x206c40c864700ca 0x19a20cbc807012a))))) (q (q (q (q (w 0x1fa146c01d03e6 0x14142fd42998992 0xa6417980d901da 0x68440e8811084a) (w 0x200c14688050692 0x1ff418f83130fae 0x259c00a880f032e 0x25440d80650ef2)) (q (w 0xd6c0234065900e 0x2002023c80700ca 0xa6c40040659976 0x32ea023c807008e) (w 0x17dc13e41978416 0x9840e1819b0eae 0x20141a4881d03fe 0x54407880704c6))) (q (q (w 0x328c0fb419b8552 0xd5c00a880f103a 0xaa4403819b1002 0x65e15481968337) (w 0x20140d0c42719d5 0x203c29188010686 0xd5c65141f7802a 0x9f43198cba84fb)) (q (w 0x7dc28186691002 0x66c4038015101e 0x9f616d899883ef 0x544078669084e) (w 0xa36403819b15be 0x19a408d8c11143d 0x20140cb880101ca 0x203c04a81f7051a)))) (q (q (q (w 0x65e0cd82a9002a 0x19a41a481571009 0x203c213819b100e 0x65c0e1881d002a) (w 0x65c0e180650552 0xa9440040658552 0x201c5f38020832f 0x860cb8015101e)) (q (w 0x194411d808b00cd 0x924401832b06d2 0x6fc0f8881f15b2 0x8454b87d70cd2) (w 0x1d1c1a481d3100a 0x205402388090f32 0x207432182e900ca 0x25440d880714ae))) (q (q (w 0xa240cb8015101e 0x295c40e8065102a 0x11d421a8082802b 0xaa400a40218a76) (w 0x1c0c58f8100802b 0xe743c087010f06 0xa0414187b4808f 0x14aa032c0b70bae)) (q (w 0x892033c5a7096a 0xa142d286a10a3a 0x1dec35f89c9039e 0x22e2d581df0f0a) (w 0x11c4220805915c9 0x175c04586130c1a 0x225c10887470ece 0xac42d581df0ad6)))))) (q (q (q (q (q (w 0x244c25f81da80b3 0x117c02b85ff10fa 0x22c309860d0aee 0x1d1c48287670bae) (w 0x16ac15880590422 0x24f202cc1df0ad6 0x47c12b899106b6 0x256464893b000a)) (q (w 0x24ec04a83230ff5 0x2de32383d2812b 0x74c05282930499 0x96c6a6819f0016) (w 0xd741a480151162 0x1e0435f89c90e02 0x24f42bb87850ef6 0x10c42b587d31322))) (q (q (w 0x191c0398841056e 0x162080c095126e 0x24dc3238101016e 0x1cc42080950862) (w 0x17141d2849c80b3 0x16ac23c851716aa 0x15ac2d281df0002 0x28fc1268219126e)) (q (w 0x1afc4e48701048e 0x13ac3c2877b0f02 0x225c04a83cd0ad6 0x241400087fb062a) (w 0x210415681df00b2 0x2544948a6f00e6 0x225c27e80948203 0x65e00087fb062a)))) (q (q (q (w 0x56e0ad81f90681 0x66e16c81ff152e 0xe24042849117ad 0x3f41fa83ef0492) (w 0x4f409f8cf505ea 0x16742ee840f0336 0x12541dc847b0c66 0x50c3c087010ad6)) (q (w 0xd1c49e88b105b2 0x18241ae8647056e 0x25418a8937032e 0x43fd80731082) (w 0x4044948059120a 0x41da87fa810b 0x1c401740fd881e 0x74c1ce80a50ea2))) (q (q (w 0x12bc2538c310a56 0x1774458826501fa 0x302c49e85a70692 0x191c0428015053e) (w 0x1e2c3808937056e 0x65c3bd87811392 0x241400087fb0202 0x15ac46987d300b2)) (q (w 0x25403988411252 0x136449b402f9192 0x11b446486431392 0x1dec01788e5073e) (w 0x24a404a893d0696 0x92a02cc0731082 0x12d400a80dd035e 0x43fd8059095e))))) (q (q (q (q (w 0x23241a488b106b6 0x4ec1954059927a 0x182417c8059120a 0x254039893d1192) (w 0x546a688b080b3 0x135c1ae834903a6 0x23940008937120a 0x23240398841005e)) (q (w 0x225a017c095127a 0xbc3fd831500b2 0x1824195402f81a6 0x9da02cc09500e6) (w 0x2324000890506b6 0x24f401787fb00b2 0x98a02cc01501a6 0xbc1a488b106b6))) (q (q (w 0x16406e80d3127a 0x24f2017c8c9002a 0xbc02cc0d309c6 0xbc034887c805f) (w 0x52017c059002a 0x263c00a4059892e 0xb8451c800e80d3 0x172c2a3822b0792)) (q (w 0x1ce1328014801f 0x8544f381c50a1d 0x1314226408583ae 0x37c00a409588fa) (w 0x1b140228cba81bf 0x3f60d78014808b 0x1824017806b1051 0x20fa080c32300d7)))) (q (q (q (w 0x3ac00a413b81a6 0xe740e9826e81d7 0x2e9a09ec04905ee 0x10fc43d413f80ae) (w 0x9a40d38090832f 0x36c0d78cc48123 0xccc036419b80e2 0x83c461406d8ca2)) (q (w 0x167c01741a7855a 0x6bc017806d038b 0x12a4017406d81b6 0x73e24084d4835f) (w 0x231a0ebc63b005d 0x2a0edc867159e 0x1b617382e500da 0x21e20fbc36110cd))) (q (q (w 0x142c45d41f9804a 0x8460bc88b4841f 0x85641480011061 0x6ae43980190355) (w 0x83210cc18b118d 0x14ec017420d875e 0x32c40578706844b 0x2be2b2842500fe)) (q (w 0x140c0578021005d 0x115a010c493023e 0x1fc010800b0156 0x8cc60584251962) (w 0x47c4be845f0926 0xd5c00c40218b82 0x14ec45a80830aca 0x47c4be85c1005e))))))))) (q (q (q (q (q (q (q (q (w 0x170425c802111c6 0x8625e80148033 0x22d2055c123020d 0x1dda057c8c30ae6) (w 0x8ae5e48c4b04f2 0x34ba0b8c1710029 0xdfc017423385d2 0x8ac5eb82368497)) (q (w 0x34428181f10492 0xb6454b81430762 0x8ae088831f0466 0x4bc06e83470029) (w 0x132119c8c50456 0x13612081c3041a 0x134106c3491271 0x8cc13085f71792))) (q (q (w 0x2314115812f063e 0x7840f883b0809b 0xeca115c111152e 0x12dc1e4852701c2) (w 0x8ce0888431009a 0xa44119830f04cd 0x128c11581e103b2 0x766218804d0222)) (q (w 0x34f41d881f10681 0xd2409782d9152e 0xf240ec81c31272 0x13608888c5009a) (w 0x2314097862d0419 0x78404c86508387 0x2660f882490236 0x70c04c83b1152d)))) (q (q (q (w 0xa540174099805e 0x24e446282f505e2 0x16da04cc0990c5a 0x1360698099009a) (w 0x394213848d0b51 0x13602689010133 0x3962218b630081 0x249a020c5f90081)) (q (w 0xd64153411b86b6 0xd5c092411b8236 0x240c17d81248387 0x66c00a41258386) (w 0x2fcc0f480028337 0x158c0df81f309e6 0x143c3d441bf8476 0x5201ac035006e))) (q (q (w 0xde5a0835d00da 0x35e07480d70f0d 0x6da0e1c4d711c5 0x35c227878700e2) (w 0xd5c1a982650316 0x35e1aa80150d8a 0xb8c04b83550041 0x35c036835304ca)) (q (w 0xd5c3628355002a 0x191c491406d85f6 0x16f4135802e812f 0x425c812481af) (w 0x7661168014836f 0x62092c1251171 0x14026401988e6 0x1ae190806a809b))))) (q (q (q (q (w 0x9b20f0c4950a5d 0x10a400341e98bfa 0x51e2fc8146800f 0xc32089c3210225) (w 0x17fc4d741f38ace 0x8ae24d8cba841b 0x116200bc465002d 0x191c243422d8c02)) (q (w 0x8de23282868467 0x112120c4b109b9 0x11ac02a404584e2 0x95e2368ab880ab) (w 0x9ea128c2f904a1 0x3bc65d425b800a 0x6ae0d581f881df 0xf52132c0050655))) (q (q (w 0x181c0c0426788da 0x2365ad808c8303 0x3e2135cb810a89 0x181c24740f993fe) (w 0x6960f181a484db 0xba094c46f0251 0xe1401742778a96 0x9ee1c1802e84f3)) (q (w 0xba140c381005d 0x18e401742838c7a 0xbe31b802e850f 0x520a8c1510029) (w 0x55400a414d829a 0x37606e801482ab 0x5206ac0d50029 0x6b400a40cf819e)))) (q (q (q (w 0x39e0738014835b 0x52074c0e90029 0x1c400a40db81b6 0x1be037801480e3) (w 0x520d8c1b10029 0x5ac00a41a98352 0x5be0b7801482d7 0x520b6c16d0029)) (q (w 0x57c0ae401582d2 0x2840d4808882bb 0x33c3b9415f89a2 0xc5c440416981b6) (w 0x131464d88ba8513 0x4a4144428d899a 0x156427a88b30f62 0x1afc332874112ce))) (q (q (w 0x22fc2d58a690e96 0x1ac45a88c3000a 0x2d42e641298646 0x116c0eb831708aa) (w 0xa2205ac4c508fe 0xc8c05a88bb04a2 0x131424c40b589ea 0x20c05a88b484a3)) (q (w 0x102c0eb40b58252 0xc844144129805e 0x2fac44040b5816a 0xc5c41488bf0523) (w 0x14461832114ba 0x1dca05ac0b5074e 0x22d2149c0e701aa 0x16c27a42958af6)))))) (q (q (q (q (q (w 0x20a40d381770b56 0x230c45f80050642 0x44a02dc0b5052a 0x16e02d80b50862) (w 0x1b140aa802102dd 0x231c02d886706c6 0x1604015cca90056 0x219c1af8431025a)) (q (w 0xfec1e340b580b6 0x161405a824f0b06 0xd7c13840b58af6 0x80402d8867025b) (w 0x14940158972849f 0x188c2f9402b8862 0x5c07f83bd07d2 0x11bc0648057083e))) (q (q (w 0xac27883fd058e 0x231c3f187b11102 0x22d402d886701a6 0x93c05a85850636) (w 0x10c099402b864a 0x188c36483f10d1e 0x294c5658723073a 0x107c23280170392)) (q (w 0xb1c06480570896 0x10ac010809e802f 0xc6c44080171176 0x1b140158155074e) (w 0x1f8c06988c717c2 0x161405a824f064a 0x5e02d88670f62 0x1482015c4cd03ad)))) (q (q (q (w 0x1bc051409f8b12 0x2202031c063082e 0x29a42bf40b58636 0x1ec406388bb08fe) (w 0x26b43f1809f116a 0x5c45f80b50c12 0x9420e4c05b10ce 0x328420e83fb19ce)) (q (w 0x22ec0e487490cc6 0x18244d687e3018e 0x1ec405a8017117e 0x27c45a805b10ce) (w 0x2d62d38038813f 0x230c00b88bf013e 0x1ee426d808c802f 0x92c0eb408d82ce))) (q (q (w 0x22ec04fc6c5098a 0x219c30f84e108ca 0xc9c41488c30ace 0x31e08f805b002e) (w 0xc9c433861f013d 0x27e08f805b002e 0x329c1bc81910661 0x1b2c393895d16ae)) (q (w 0x78c2b380570d8e 0xaa0b3c46517c6 0x166c2df80f90496 0x18941f6817304b2) (w 0x1c9c33187671596 0x1b043a087490e8a 0x2b6c13886c5194e 0xd342f585ef0592))))) (q (q (q (q (w 0x11940b380bb05de 0xe8c04f88bb083e 0x1ec419380c7074a 0x78c2b380571166) (w 0x187c5f180c9023e 0x20a4461805b10ce 0x230c05a8039002e 0x16c07788668057)) (q (w 0xae01587e301a6 0x75a04fc4ab0679 0x240d783c70616 0x5c218840707f6) (w 0xac45f85490792 0x27e04f85fa8013 0x2d60158407117d 0xb7c063c24b013d))) (q (q (w 0x3e623f8aa081df 0x219c1a680ef1131 0x14da077c8c700b6 0x22ec1de8c9b01ae) (w 0x16341b480f301f2 0x1b4c3a7872915ba 0x156c02d886700ae 0x87404188b51186)) (q (w 0x35e00480171052 0x12bc0a280b907d1 0xc408184d1013a 0xd341bb409d85fe) (w 0x1a9c56e804f0436 0x1cbc39586d90d7e 0x15c3d8809d051a 0x41407980d712b2)))) (q (q (q (w 0x156c10e83bd0dd6 0x1c143f180fd1186 0xd8c00b88290012 0x219c16388b508c2) (w 0x10ac128404f80b6 0x2d4041804f1176 0x3bc44088c70012 0x82c45f409d81a6)) (q (w 0x92c0e540b58056 0x147c440889901e6 0x22ec1de8705069a 0x2742fa805704a2) (w 0x32400483cd0106 0x20a4028805b10ce 0x5e05a88c7002e 0x220402782511175))) (q (q (w 0x20c04e85f5063a 0x231c00b87e30012 0x219c09683cd016a 0x102401588bf00b6) (w 0x492004c02b117e 0x49200bc00908a2 0x492015c0091322 0x8a027c0090916)) (q (w 0xd9402c40238282 0x2e42348aa880b7 0x16c60a84491176 0x272434b8517073a) (w 0x14457c86b70d7a 0x22d444088bf02ee 0x4942be83170aaa 0x16bc27a804f0012))))))) (q (q (q (q (q (q (w 0x8ec01588c71186 0x22fa02dc005034e 0x2bc2b383170046 0x2409288c300b6) (w 0x942011c23b0646 0x49438288bb084a 0x20c45a84f50012 0x5e01180170512)) (q (w 0x5c45f83170521 0x5e00288c30046 0x5e00b832300d5 0x8e0f881550681) (w 0xac00480450249 0x2600b8867009e 0x5e06f80590891 0x271a015c24b050d))) (q (q (w 0x6bc09440458972 0x37c02c8442809f 0xf445d405b891a 0xa4c0378170807b) (w 0x276037816c8107 0x3aa057c6610c5d 0x7c17b800306ca 0xb445de851103a6)) (q (w 0x15423585ef059e 0x1dec4e485a70ac6 0x33200fc60104a6 0xb41b38373047a) (w 0x26844408177060a 0x219c3f183151366 0x1b743ac83e1014e 0x179c2f6833100ea)))) (q (q (q (w 0xb0c16a85ef0bc2 0x2ebc28884b30036 0x272427682410a2e 0x1de43bd896712b2) (w 0x15a445987b10c26 0x231423685a70c82 0xb645f839f0012 0xffa011c0231131)) (q (w 0x31a469240b58792 0x11d400640cd88e2 0x249c11688e2801b 0x1f9a06bc939107e) (w 0xba077c5c108da 0x9c0b840f9898a 0x41612486688207 0x4a6075805901c9))) (q (q (w 0x4b607580591521 0x50616d81f505ed 0x5a082c1050039 0x54419e40178206) (w 0x5ce03688c682cf 0x646216817f0015 0x5c207dc0fb0675 0x2be20e4c07101b6)) (q (w 0x72e028825513ba 0x7d645d806d10dd 0x82e17382e50ee1 0x1e445c6421b9642) (w 0x21a44118c7700a2 0x21cc1d680910ac6 0x25440ca8183066e 0x1e140b8816f18c6))))) (q (q (q (q (w 0x1c4000812501d2 0xb7c431827317ca 0xacc43d821b0bca 0x1b40fc8107080a) (w 0x40928be500b2 0x244249862f0123 0x712048c001024a 0xb6450d418386d2)) (q (w 0x5c20e2c62f0122 0x22aa0cec195033a 0x88a10dc09105b2 0x7ac64586a90d5e) (w 0x9bc27984f70006 0x1b410d82ab022e 0x9c0ce839d0026 0x21fc300889b0f5a))) (q (q (w 0x1e14376877912ce 0x15a4521877b1392 0x4bc4a883ad113a 0xb5c3348c63114e) (w 0x17e4658845f05b2 0x24416d82dd0016 0x228a001c001024a 0xf7c07f83bb001a)) (q (w 0x1c0c0018051026a 0x290c3c287830cca 0x229c097887f0ad2 0xb5c16c8349113a) (w 0xe742fc8cb108be 0xeb401381c5033a 0xb740058c6312a2 0x40928669023e)))) (q (q (q (w 0x2442001c09105b6 0xdac2b4805508ea 0x225449388e31272 0x7140028003115e) (w 0xb5c16c82c50c5e 0x25441d685f91962 0x19a416e800b18c6 0x24416d8001024a)) (q (w 0xdac2b480548007 0x11d444a88e31222 0x40928643012e 0x32c416b82c50212) (w 0x25441d68c630bf2 0xb6c16e800b0cd2 0x2440028001024a 0x3461a88ae801b))) (q (q (w 0xc04882d90c5e 0x2c72001c1b7038a 0x1bc044400d85ba 0x2460a6833c8027) (w 0x25e06e80eb00f9 0x249a07fc2a7124d 0x2a5c0a1815b0c5a 0x3fc1a388a705b2)) (q (w 0x3c446e410983fe 0xbdc0e9807709ae 0x4243f8807d0006 0x248c002892503fe) (w 0x26444934077924e 0x229c0f880ae81e3 0x3840688755068e 0x3fc03b80f100fa)))))) (q (q (q (q (q (w 0x55400a4077924e 0xa0407d40af80de 0x24613d809081c3 0x24404481ad015d) (w 0x1f416c80e1012e 0x229a03ec07706ba 0x1f603b807d0692 0x1a057c35d00ed)) (q (w 0xbdc0c9800b00b2 0x2bc04b81ff05ae 0x16c132400780fa 0x1f404b8041000e) (w 0x1fc2003c07706ba 0x25c18f82f70006 0x46c0038163015e 0x1061b481d6800f))) (q (q (w 0x16402484890205 0x38202dc0eb0252 0x1c45f407785b2 0x6040288132800f) (w 0x3243c28665058e 0x1c036887280fb 0x32d42a18630800f 0x1e00388be812f)) (q (w 0x16424680df002d 0x2be087810a802f 0x222078c02109a1 0x3fe15080fb84f6) (w 0x2312081c06d0011 0x40e081810980da 0x134191835b1189 0x8aa081c10303f2)))) (q (q (q (w 0x78c30f8093095e 0x40c07e80071186 0x186c13a410b9052 0x30c431482bb0746) (w 0x222087c78b1392 0xa0c29c818d053a 0xfac1f385d50b7a 0x51426684d5081e)) (q (w 0x1ec445d811d03da 0x220445a84951166 0x4340ff87728237 0x43645a83150236) (w 0x48425285bf07d9 0x1bc038810d09e6 0x12c4311817102d6 0x1ec407e810f095e))) (q (q (w 0x1de439386011166 0x1a8418487810e02 0x22045da877b1392 0x190443380dd062a) (w 0x1c016856b0b4e 0x3f4433805b024a 0x20a4081810b1186 0x125412e81f28217)) (q (w 0x319445a84af0ece 0x230c320802d0126 0x2202086c00701fa 0x19041e98867062a) (w 0x5dc08688c306c2 0x40c00388290216 0x38400981708217 0x306401b80138122))))) (q (q (q (q (w 0x299c1a480b9095e 0x1dec4e484ed09ca 0x21a41cf846d088a 0x1c2d3806d0ad6) (w 0x299c4e68444821b 0x46e2d3856b08da 0x48603b80910111 0x1c40a5811b113a)) (q (w 0x12bc0b8834900de 0xc1c01f411b8126 0x14b4038872d0426 0x29405385bd0a02) (w 0x13c42f785e102e2 0xd2425780b10bae 0xcc08b839514d2 0x13b427282410e02))) (q (q (w 0x1e044b386bf1392 0x11143bc87850ef6 0x15ac321839f08da 0x2272019c5a7056e) (w 0xc540198349152e 0x37408d81d303ca 0x1c3048591021a 0x1cc0a887708067)) (q (w 0x5ac03885e5007f 0x187c07e802102e2 0x1792052c10b00da 0x36c067877100e6) (w 0x42c036861f014a 0x17ac2838282814f 0x12bc08e8629098a 0x1bc0798171002a)))) (q (q (q (w 0x2440308089028a 0x125407e82d900ee 0x4c200ac0dd062a 0x1d6420a85c516aa) (w 0x17ac10f82d50e2a 0x30c415d86290746 0x169c2ee85d7072a 0x17742078335056e)) (q (w 0x1afc4e4878b0e02 0x1e143bd878112ce 0x190c34c86010ef2 0xf342d382b70ad6) (w 0x21fa058c0fd092a 0x1c40bd81210692 0x2c4010817100de 0xcc05380dd062a))) (q (q (w 0x10c408580fd0156 0x7aa019c103000e 0x13dc03a82fd0d52 0x13b400dcbaf0036) (w 0x2ac5248a67022e 0x15a43ce882b0862 0x1c1cf89591392 0x6c288407588da)) (q (w 0xe7c2b48c5d0a2e 0x90403a401b88da 0x15a423686130ef6 0x42c3218007105a) (w 0x28a03ac0330206 0x1bc20b801503f6 0x1e2c380809100c2 0xb6403b812112ce)))))))) (q (q (q (q (q (q (w 0x346c3bc877b0f02 0xc5441286990c02 0x187c07e8563024e 0x1d40558a490c86) (w 0x40c00384310066 0x2bc09f40158216 0x37c052403388ba 0x54092848d0252)) (q (w 0x231200ac10b06b6 0x1b40fc40618012 0x24e2051c04d00eb 0x2960fc8323054e) (w 0x31cc2b3857b1265 0x292053c0070b1e 0x296030801500da 0x2be00a806d0071))) (q (q (w 0xf1c20784c5039d 0x10e4294855d095e 0x1454566821309e2 0x15ac4e9865d048e) (w 0xbda058c46d073e 0x840b88071001a 0x1c0405880db83a6 0x1afc4ac89c90e06)) (q (w 0x1e143bd87830f02 0x1644471846d0e86 0x1c2b5860901fa 0x2c606e82b70c8e) (w 0x10c44a8d390289 0x1dec1268699041a 0x47c3a589c90d7e 0x3ce15b86470ad6)))) (q (q (q (w 0x9342ee8b5500a5 0x1e143c086bf0e02 0xe8c1d285e10d62 0x191c2b585170a26) (w 0xc5444a4053856e 0x2d6417b41038d32 0x51403880b3001a 0x84021817102d6)) (q (w 0xadc2b580fd049a 0x8ca021c6bf01ba 0xc407c840f0b7a 0x36c0214031898a) (w 0x2c424a81030f0a 0x1c07e887b01ba 0xe421880ab054e 0x10e0578015014a))) (q (q (w 0x1234094806910f5 0x2c402181248163 0x20fa021c015015e 0x5402180af854e) (w 0x11b404587428087 0x16ac30488e301ae 0x2c6003856b08f2 0xf3424a80f300a5)) (q (w 0x16ac0ef811f0162 0x17fc4884053800e 0x4940e380590332 0x21ec3a380dd00a6) (w 0x24d451283530b56 0x29400a80fd118e 0x14e003804303be 0xbe2de81af005d))))) (q (q (q (q (w 0x2bc021809700a5 0x1403a4015802a 0x184021c0010fee 0x145c60088e080a7) (w 0x74c1ce8567056e 0x1fdc4998c790912 0x1407287310092 0x49402c806101d6)) (q (w 0x18403a800700a6 0x15d2029c015054e 0x1bc41e3859102a6 0x69406284750912) (w 0x100c09284f10bde 0x56413786a10a26 0x1afc4ac89c90176 0x188c3c2877b12f6))) (q (q (w 0x78c10b80930e8e 0x169c320856b0c12 0x9fc12f4075800e 0x4dc5d880890096) (w 0x3d40ca81a90362 0xfb436e8367065e 0x2d941bc84370586 0x1e14332843104de)) (q (w 0x2724350824114ca 0x184c3bd810f095e 0x15ac32085a708e2 0x1cc04181208097) (w 0x14ca041c0f505b2 0x9dc2eb85fd047a 0x9e4143856b0b7a 0x6a40d880890656)))) (q (q (q (w 0x43c257804b0106 0x1dec3c0874d0e02 0x10c423886130ef2 0x22cc3d8856b0c12) (w 0x219c2d386410fc6 0x20e4e6826e8097 0x117c1ce81d30255 0x3ac07280490e62)) (q (w 0x219c025812500b2 0x1824461864100ea 0x1ec400380530ad6 0x19aa025c0150fc6) (w 0x5943bd8bbd0c4e 0x15c0648471022a 0xa9c02588c680eb 0x25e073800a8097))) (q (q (w 0x1cc04e8171015a 0x48403781b10042 0x1f741a487e105b2 0x4069821900da) (w 0x20c22240a58862 0x1cc422f839d03a6 0x1f7407580e50092 0x1b42b586090fea)) (q (w 0x5c4074803e8107 0x1bc0d8809d015b 0x219407080910112 0x1b402c809d8692) (w 0x8c418840af8006 0x5bc0f480b304f2 0x9c0e9828f0112 0x12240d481b1073a)))))) (q (w 0x99402d80490e62 0xc05780eb01ca 0x16430486430106 0x14c02580a5024a) (w 0x13c007002a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,12013019161),(2,16711589932),(3,1867876),(4,2039872),(5,10872832132),(6,1135006623913246844),(7,1031441424938508390),(8,1384560),(9,66497819962816876515786780),(10,125355601109020),(11,8412674674294086901788),(12,109959283679257),(13,3969995449464227582077295413620908305783521286),(14,842272647463206956),(15,1305821657358071713353193551888690392379965294245386067974),(16,1810460),(17,6567775012168126529564),(18,16711581748),(19,8412471971071383642140),(20,4612231000715839316012),(21,15973441719),(22,8412278309693088669760),(23,111),(24,7464461589226452307678934189219881),(25,959365686945063031),(26,170436516552711),(27,810746349486055489),(28,1015872),(29,16980410413),(30,959377228394315840),(31,56523923592980962855976988),(32,1818687),(33,684613119762767916),(34,14497259668),(35,513185192341309917337010310462732262572105),(37,8412471937536278994972),(38,99516070953004),(39,103),(41,8412471968322604572700),(42,36573843357957120254689305),(43,974901),(44,14832803868),(45,8412674663848725544988),(46,1135043453592805421),(47,62870636635070971071570060),(48,983104),(49,60755016450745369478135836),(50,7464694295657967330057755931615279),(51,34714633593499626101381148007949480140811706449926),(52,16980287516),(53,136901345607720),(54,532533),(55,79724055724060),(56,77524495597596),(57,102815276302364),(58,309521583664766088884068319257),(59,102816485335084),(60,111225898279994892218540049),(61,316949223900271187357612539909),(62,62641654368836540802130138625210523654),(63,120960709206164),(64,84628054382817221684649992),(66,51513588746857394869739199329856675865),(67,116560447602742),(68,11678236816),(69,7646748228577087122266223074975785),(70,231995117137136835893511597158302801509885988044931076),(71,784729019215419845768148886785834596396015981968627015686),(72,102816283877404),(73,37783396483985288825479204),(74,767592950393370124673956110389),(75,815240602996326428),(76,14295670937),(77,117109263663144),(78,4462657529668332551799746811232284),(79,124257566154930),(80,122060556402833),(81,84120693121068),(82,684593876966932508),(83,1026913082071130153),(84,126035128912322157192298546),(85,1736816),(86,36558090500374746568926114545970544668),(90,1031439775671165030),(91,299615645388086780795621318697),(94,917544),(96,122060287942816),(99,124257364795570),(102,2596457950851595120717243930058772),(103,84122639949852),(105,253),(106,99515802738716),(110,99516071190556),(111,117108257234972),(112,102816284008492),(113,8449581680390569140357),(114,8117540287061851013164),(115,99515802624028),(116,117107988668444),(117,117110136283164),(119,7822320290749328597077),(120,122060287508508),(124,1949911),(125,105015911235728),(126,10805780508),(127,131404458844304),(128,136901345738792),(130,7859168762145954668588),(131,1474672),(132,16643981365),(135,38091813840788493413597612810748546613925682446364),(136,125906229436460),(137,1121522215525195878),(140,299615644871582450331851030557),(144,6899897532966125273116),(145,14228562032),(146,1736788),(148,972894629647450140),(150,968391031363379228),(156,124825944788752548711850034),(157,11275305000),(158,484598648585901890833037175750571410104364),(159,100067638714487),(160,99517145047188),(161,815249399357677612),(163,1031440325292490898),(164,89464347776934416151158801),(165,99517815881786),(167,1693423836756582503),(168,102814740275228),(170,12550627356),(171,125908175773859),(174,837756402512576541),(175,999920078052245532),(176,124826203092707527279206455),(177,99517145063468),(179,855786745484173340),(180,729667262273290268),(181,990879889287708700),(182,990879889287643164),(184,990879888884989980),(185,16912449589),(186,9298203974168252039213),(187,1026913078312542245),(188,954873082366459969),(190,97318121644076),(191,1031448572972048517),(193,63),(194,136347495350312),(195,36574359961388218787110948),(196,10805829785),(197,1135023664531472449),(199,139103523479597),(200,69219342069648768820912290),(203,138550545121325),(205,84121565364252),(207,959369537114906668),(208,124259109658807),(209,70126036357782601903415398),(211,3288703017),(213,564555065774806678957172621357),(214,88520954880028),(215,223),(216,10805714972),(217,11678261401),(218,131404458631321),(220,316949828990609012000148881444),(221,102262970515501),(222,309519165997436646335960891396),(223,266407909624599496283851038661080445146667177115533318),(224,16912957485),(225,5111662433617100128006503873675289),(227,316949224417041256591032426537),(228,8117288052494147354652),(229,299617156545311750139668668441),(230,959369537115160723),(234,89464347821974261319671843),(235,1818814),(236,11678261276),(237,138553297633344),(238,1062946280492531756),(240,122059280818321),(247,95668988559405),(248,102815814148140),(250,14362771542),(251,98964435632173),(252,12080578612),(254,130303604662316),(255,99516742271020),(256,125905424130092),(259,56523960527012504185045016),(260,102816619552812),(261,842272098378350644),(263,117661972496470),(264,116561655562312),(266,116559507161113),(268,138552693424252),(272,1017916332069642284),(274,14430150854),(275,92919941062758),(276,96218610196582),(277,9298149893038833926197),(279,837762449692139585),(282,1121523864859893862),(283,38690090763120170735427609),(284,837753101963763736),(287,163424709428498565612926271492),(289,16040444007),(290,999917328870744262),(292,104466155331628),(293,12819325111),(297,13872514559911377379429),(298,13872496543862459277337),(299,841835801074019975150191583252),(301,6715430092229567479852),(304,1031423832416747564),(305,1031427131152957484),(306,819754649259278380),(307,76469022734171420083429396),(308,97318121750572),(309,841831266753556112111304949780),(310,3813566278777713033836862957217107513436184582),(312,16911867949),(313,138550545227821),(315,16040452198),(317,12819325087),(318,125908175724707),(320,12819325103),(322,10920972448372451778596),(325,1062975417483559014),(329,815240602995654684),(331,54709391030292622562779180),(339,2072604),(345,1693452421843918900),(357,1032480683002407275170045272084),(361,126035018231859363464044579),(385,12080611380),(391,125906229420180),(406,136350717378613),(445,810731501515186228),(456,102262970998848),(458,1603340847951945795),(460,12544740816812287483957),(464,2535551294268739962488431715598340),(469,51509978324425546537373823031492870148),(480,16712007893),(482,118210990497894),(484,15369789542),(485,131406874599526),(514,98962019614745),(523,14027399313),(535,122060555853971),(541,94314959316930022226207688407702866314273112290720920280478733703073058963462),(570,14564384981),(572,299615645720218265906821046313),(573,2072797),(574,14564384969),(576,14564384921),(580,14564368585),(581,16711885013),(582,14564368537),(604,1810645),(605,122059750637661),(608,999917878022242449),(609,14967054497),(610,1827031),(611,911161652310523872563188596781),(613,122060556402896),(616,122060556402848),(619,36574175336301700571234329),(626,1032474637598514425730978979908),(627,933439434455684003739049041988),(643,11437841578103627202582),(645,963886878691082305),(657,124259109626037),(664,16913375277),(666,117112149655684),(671,10201563160),(672,128108474212454),(675,128108473950310),(676,136904835899494),(679,136351723749416),(700,1121526064956604518),(721,1071982616738316390),(722,13134563722822712401961),(728,120960709206212),(732,886420382720331309042683936869),(754,138550948823105),(818,3547417),(820,117110136389781),(844,13872496541113680142391),(856,13872496543863264518185),(863,3547433),(866,16912957493),(896,3481969),(902,1135006073418686504),(913,841869352860943665953132683284),(915,3383639),(920,9150400304462475493524),(931,4722911477805097984036),(934,3383655),(952,810737003167514676),(953,89070240825408),(958,3449209),(965,3416445),(973,12618117933655130808342),(1196,3416405),(1203,3383607),(1213,3547445),(1216,15168348338),(1224,2072789),(1232,99516070494248),(1244,4722911469007931088964),(1252,3416421),(1254,3088741),(1258,1387138925356941332),(1275,138548666081304),(1298,138547123134529),(1300,13872528070708245897257),(1308,8560320698775009304709),(1330,1032473428561955796012945842181),(1337,4464580490782332067860),(1355,102816485245076),(1358,815244452360765504),(1365,113643749955255696165109847),(1374,13872514559911377379369),(1386,117659958976631),(1408,963853891261898837),(1417,9298280537558256238664),(1419,1135009369000779805),(1435,89464679944432381115793433),(1450,111225898279994892218408969),(1455,855784546461073431),(1457,990910679572963476),(1464,6896586310089920551600577051271188),(1465,11437512782895235981337),(1502,36573991008492346287743012),(1507,15168086163),(1511,7221379650771543236786418746949652),(1518,104466155479194),(1520,16911867933),(1522,138550545227805),(1533,16980476117),(1557,990909030103941189),(1564,1135033010379825176),(1572,89464680079549716725309476),(1578,1135006620221620264),(1586,127244054745455832122859556),(1587,316949224232393642728898199577),(1589,2596457950851226167821371431362580),(1597,138550679355445),(1637,963870386016935960),(1641,15168135315),(1652,109959283810345),(1656,102816485113893),(1657,117655865319536),(1659,900812292571865128),(1660,12544330956260780974100),(1679,1117018610058854465),(1694,15168061595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1cc424481d30385 0x24d443d80eb01ca 0x14fc09280590c12 0x494034802700da) (w 0x54029804b014a 0x126030835b004f 0x1afc59b8c491625 0x22541ce85170e96)) (q (w 0x16ac07583170892 0x1b4053893503f2 0x14fc02c848b0c2e 0xa9c024818b1272) (w 0x77c00a8061055a 0x10ea024c007004e 0xa142d283ab047e 0x18040a481d5048e))) (q (q (w 0x199435f89c914ca 0x1e143bd808b12ce 0x184c0dc8bbd0ef2 0x19043a3809308e2) (w 0x31943b384c70b66 0x22ea025c56b03be 0x4940e3812d0bfe 0x319c43388b50096)) (q (w 0x69c46183610c82 0x9c45987b103be 0x543f180070092 0x12c15388c68097) (w 0x41c26b88688097 0x33cc0e5405380da 0x20e15681df09ae 0x1fc041899111c5)))) (q (q (q (w 0x1640ef805301d6 0x22a029c001024a 0x16ac23c80b70356 0x15ac08384050566) (w 0x20e000806d000e 0x24d448885ff038d 0x20c0968991144a 0x14fc000812500a6)) (q (w 0x1c013804906b6 0x4f2013c04b002a 0x315405e8253139a 0xcac17c800700d2) (w 0x1fc41985ff0006 0x20f410a805901d6 0x1f6403688230202 0x1260138829002a))) (q (q (w 0x854024835b0135 0x5401388290fb2 0x9e1b18866802b 0x3e426881b503ad) (w 0x9c01c4049898a 0x1dc07d81d68097 0x5dc45a889903c2 0x230c049802d06a2)) (q (w 0x12d4003804b00c2 0x14e2628125002a 0x230c2b5864100cd 0x18443bd89c90f16) (w 0x17fc5398463017e 0x22cc3d880531176 0x12d400380610ad6 0x2262029c015024a))))) (q (q (q (q (w 0x24c678806786a2 0x14a034c00700c2 0x14e00a804b0132 0x20e32085a718d5) (w 0x12d406184711186 0xcea045c0610ad6 0x22640f8832b0496 0x3b41a887730296)) (q (w 0x5dc004806901b2 0x12c03080070126 0x14c3f1808b024a 0x922034c007002a) (w 0x36419587730496 0x226416c819f027a 0x71c3bd89c906a2 0x242ff846b1556))) (q (q (w 0x1f8c04581250096 0x106a025c0610c82 0x16c426580a107ca 0x22ec262822508ea) (w 0x230c03484af0096 0x14c3f1808b024a 0x122025c007002a 0x12c01c404988f6)) (q (w 0x14e0c181188097 0x541ae83550605 0xd7400a40698096 0x132049c04b0117) (w 0x1a419189390076 0x14c488404d8126 0x1a62029c2b701a6 0xc444a87670efa)))) (q (q (q (w 0x1dc0eb81b30496 0x12424084c5115e 0x14c2408359068e 0x24c02680ab000e) (w 0x1a4092804b002a 0x41ae853e8063 0x12c00a81250062 0x167401785d68063)) (q (w 0x1e043808be517f6 0x15ac15b86470d62 0xc400a8033020e 0x264003804d0096) (w 0x264443d402f8062 0xc42019c35d00da 0x17ec05982430796 0x2f7407082490016))) (q (q (w 0x92c015819f084e 0xd64132404985ae 0x54018802f0066 0x264449c402f8096) (w 0x12458b404d800a 0xc400a80331322 0xd6401780930096 0x9200ac0150096)) (q (w 0x22c414402f80da 0x5600a813b002a 0xc607e816902d5 0xce02b82eb0151) (w 0x3345e7850d0866 0x1f8c23880c900ea 0x226403981550062 0x1dec4ac89c9069a)))))) (q (q (q (q (q (w 0x219c0ed805704a6 0x158c2d381250c3e 0x2682018c0610c82 0xa4c00e40498476) (w 0x9b4135401d80e6 0xb4c5b9813909e6 0x1c9c4b382cd02c2 0x57a025c41f12b2)) (q (w 0x131423e80f904ee 0x22cc3d888bb011e 0x8da029c4af00c2 0x7444c80530096) (w 0x11c417488b30f62 0x180445a80490fc6 0x494024808700c2 0x43c189801d0722))) (q (q (w 0x11c430987790ef6 0xc417480490fc6 0xb42d385630c82 0x1844598015000e) (w 0x12c400d401d824a 0x15a44ac89c909ca 0xb64090401b873e 0x7600e88c2805b)) (q (w 0x11c4041403186c6 0x158c18f87e30186 0x12d40308015000e 0xc44338125003a) (w 0x1904555401d9186 0x12e07e822a8063 0x14e00e80590c3e 0x6c43b980e902e1)))) (q (q (q (w 0xcf4044815100de 0x82412582df0122 0x2264194807300b2 0x14c4338009069a) (w 0x9e013801d10ce 0x130c2b4804100a9 0x22ec45a8881058a 0xc4c17b805b0fc6)) (q (w 0x3ac24684750912 0x7400380610252 0x10600a802702c6 0x141a029c0490029) (w 0x92430082d101ee 0xc4c3b98881037e 0xd4444c819f039a 0x1de43bd89671392))) (q (q (w 0x58c17488b30f62 0x15e03086410b4e 0x53c2ff803d0031 0x190402b860d0c26) (w 0x1f8c46180610ac6 0x9c00e800700a6 0x6601c8041002a 0x5400c804903ed)) (q (w 0x9e01d88c6803b 0x75a00ec019003a 0xe626280f901fe 0x139428881e70741) (w 0x11c42d9818704ae 0x27244ac839f0ad2 0xa9a01dc2550ef6 0xec46382670186))))) (q (q (q (q (w 0x130201dc0610f62 0xe40dd403d8362 0xe6262847d007a 0x6c420b84bb0c51) (w 0x9ec02a80890bd6 0x1e2c0eb83690502 0x8dc3bd8899099a 0x158c3208253069e)) (q (w 0x230c2d980610c02 0x22d446380391176 0x220430081250076 0x6400e87e300c2) (w 0x231c1b282a7000e 0x2a7201cc0d30032 0x7c17b836902ce 0x70403f82d91176))) (q (q (w 0x8ec1b0886701d6 0x1f8c45987b1002a 0x1640308881003a 0x1c00c88c70072) (w 0x7601c89911186 0x7400c8365118d 0x7601c8019031e 0xd8400fc31310cd)) (q (w 0x231c00e8019002a 0xd8c00f4039854e 0x6400e8039004e 0x105c02f4019802a) (w 0x384134808900de 0xdc00ec0fd0122 0x118c00d8869003f 0x1b43d2886f10ca)))) (q (q (q (w 0x1dec4e483950692 0x158c56a823b04a6 0x38404440278b4e 0x9c00840398122) (w 0x21ea013c35d063e 0x21ea01dc31f00da 0xea01ec355063e 0x49418c80a3004e)) (q (w 0x6c40be8062804f 0x1f840bc802d805a 0x1b41a4801b0fba 0x1e543f2823b0b4e) (w 0x14fc321860f0ef6 0x6e1ae80110002 0x14fc665804308c6 0xee28581250002))) (q (q (w 0x10611d831b0a9d 0x13342dc8b5f0f35 0xb7c01581d70b7a 0x1d341a487e10496) (w 0x158c01887790e4e 0x4423185ff0002 0x14fc285803b0082 0x9e0928001004e)) (q (w 0x6e000801b0a7d 0xd24434801f10c9 0x7e1ae831f00da 0x4fc25784e70c21) (w 0xd7407e831f09a2 0x169c00f839f08da 0x120426281250ac6 0x9c05180110632))))))) (q (q (q (q (q (q (w 0xf407e80f0803f 0x9c00f84c50902 0x7e00380150032 0x1f82013c0430249) (w 0xd243ee80ef005a 0x14fc036801b06ba 0x9c00087df0c02 0x1b43ee401b824a)) (q (w 0x5400d83130002 0x7c00c8125000e 0x7e1ad80188037 0x6400a831f04e5) (w 0xd6c29f40278036 0x9c092801b0002 0x28a00dc0d30032 0x54192893906b6))) (q (q (w 0x1b400c40278032 0xb6075825a8057 0x1343fb800306ba 0x6401581f9000a) (w 0xc617c80270036 0x1b40fc80050309 0x6400a823b0062 0x8ec035805c8063)) (q (w 0xc4013806d03f2 0x6c4c880150032 0x8bc00e8016804f 0x3f406f805916c6) (w 0x6c2468019002a 0x21ea00bc01906ba 0x6413980170056 0x5c18f8014802f)))) (q (q (q (w 0x10c41038238802f 0xac3ee816306ba 0x5c3fc801b002a 0x1fe400c835b0032) (w 0xb404e4017802e 0xc036811f00b2 0x6c1ad835d05f2 0x772015c019002e)) (q (w 0x7c413d85b704d2 0x96c4578669020a 0x540168163068e 0xbe4001811f0036) (w 0x5c036802b10f6 0x14d461540318032 0xbdc0e982030a2e 0x1a643bd89c90282))) (q (q (w 0x4407585ab0ac6 0xc00a800700b2 0x1b4015887b004e 0xc400d8019002e) (w 0x1e00c803106b2 0xcf403781b10159 0xd24432824b0072 0xb2008c05910c6)) (q (w 0x6c00a80110626 0x5c001806d023e 0xd7400f8019000e 0xc4c44a40118032) (w 0x1b4003801110f6 0x6c4c88019002a 0x460d780c0800f 0x114217815d0959))))) (q (q (q (q (w 0xe200ac4b9084e 0x25a009c013035a 0x2d8c009401781aa 0x1c401f401381be) (w 0x19a00cc17102d6 0x1e409b401b86ba 0x7e032808d16aa 0x1c2a3820502e9)) (q (w 0x219c0018980804f 0x6ea001c0070792 0x9f4005402b86b6 0x151c51c8427178e) (w 0x47c19580070792 0x16400940038006 0x12341a4886506ba 0xc3ee8867032e))) (q (q (w 0x8e416c89808027 0x26400387e30792 0x1fe2009c0130006 0xc009887b0132) (w 0x1c1e481a08007 0x4e00188670bca 0x1a016c205000d 0x2dc400340318a4a)) (q (w 0xf639180068077 0x1a01fc263000d 0x30e4003404181c6 0x11668f80068087) (w 0x1a024c549000d 0x1504003404d8af2 0x1561e4800680a7 0x1a02bc28b000d)))) (q (q (q (w 0x151c00340598b46 0x1760bf800680b7 0x1a030c147000d 0x44c003406382ae) (w 0x19e088800680cb 0x1a034c261000d 0x3c003406b8402 0x1d61878006801f)) (q (w 0x1a023c047000d 0x6440034077816a 0x4c02a8522800f 0x14c402640038006) (w 0x8d40d14013800a 0x15400280270026 0xc01283170092 0x1603881708007))) (q (q (w 0x4e02b80470061 0xca2012cce919ed 0x22013c00305d2 0x1540094009805e) (w 0x2644013401380b6 0x34f40fe816c804f 0x3c013402f83a2 0xe4c88003065a)) (q (w 0xe00180490781 0x334c03180410015 0x8a402c400f884e 0x62400a80fc804f) (w 0x123400881af001e 0x15a001c00300aa 0x9dc013400f805a 0xd0414081ee8023)))))) (q (q (q (q (q (w 0x1d40308151013e 0x5602a85fb01ba 0x219400e805d0415 0x21ec00087dd0692) (w 0x49402a8867032e 0x1c12240278006 0x1e02a84c5078a 0x275467c841f0065)) (q (w 0x49406481f5007a 0x25643c2897b00d6 0xce09f860f0ef6 0x16c01980430fc5) (w 0x2c0401380870432 0xc0928073000e 0x1c32080aa800f 0x9c13880030432))) (q (q (w 0xb9c02e800a800f 0x1c1388073003a 0x9c362802700aa 0x761bd8866800f) (w 0x7410c806d0051 0x741388003024a 0x4a013c003024a 0x9a4037805f081e)) (q (w 0x15bc01b80910072 0x183c1a488650156 0x21a4321806b08da 0x4fc433819710f6) (w 0xc092801103b2 0xc01481248027 0x4c0b9801300da 0x1c013801304e2)))) (q (q (q (w 0x4e065807a800f 0x640e480cf0ee1 0xd24432802100e6 0x65c00e801981fa) (w 0xc436887b10ce 0xa63868828803b 0xd5c4fb807d1175 0x25640928b010732)) (q (w 0x76c11540338ef6 0xcc01bc0fd00da 0x14c0018055012a 0x31ec55e877912ce) (w 0x2af43bc8967006a 0xc055813f0052 0x2040de403382e6 0x3240288085003e))) (q (q (w 0x4e23686410026 0x22d4009804b0fc5 0xc09288b303b6 0xd40148c7b00da) (w 0x259c33286bf0e02 0x18343bc87850f02 0x2ac012813f0c82 0x7401981730006)) (q (w 0xd744334007800e 0x2f84003801390f6 0xfc3f04007800e 0xba00ec0b90186) (w 0xb402a82db044e 0x39c002401f801e 0x845e3801f0016 0x14c400881d900aa))))) (q (q (q (q (w 0xb6400d4005801e 0x83c02a842b0bf6 0x190400284b51372 0xb4018839d0246) (w 0x1c092805b00aa 0x16003831f0006 0x3e16e80d500d1 0x1dca002c0050655)) (q (w 0x7fc0cd814b0692 0x3e06e800f00d2 0x3a008c2d90029 0x4400380050056) (w 0x3e0038005001e 0x50c06882210015 0x2e03382d9152e 0x1400780550036))) (q (q (w 0x160078365000e 0x374034819b0019 0xd1c00588ae801b 0x1544638219001a) (w 0x2e0018005000e 0xd1445783590021 0x1400588c70432 0x160698003000e)) (q (w 0x1446280451271 0x8543ec400581a6 0x219c1398018800f 0x2e013803710f6) (w 0x2e0058be10025 0x1cc400b82970045 0xc09282d700ce 0x2262006c0050626)))) (q (q (q (w 0x154006834f018e 0x10a006c00505ae 0x864092800d0002 0x2c18a80030016) (w 0x10ac03b400d800a 0xc41ce89b9041e 0xc092805500ce 0x49425a836500a6)) (q (w 0xb2a007c0030c82 0x744ac84b50076 0x1dec1a8836500ce 0x3c10880ef1452) (w 0x49400381230c82 0x34189800300aa 0xc10c80050016 0x34c002800b062a))) (q (w 0x1c08481f8800f 0x418a87f68017 0xc0038901118a 0x24000c0050016) (w 0x13c000800300ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h28 h30 h48 h58 h63 h92 h96 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3962,(R u1 Z6 1),(R u1 Z6 1)⟩,Z903,(R u37 Z1908 37),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z321 71),(R Z4035 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2256,Z3403⟩,⟨⟨Z505,Z4137,Z505,Z505⟩,(R Z1362 u28 28),(R u121 Z2516 121),Z3656⟩,⟨(R u7 Z725 7),Z1594,Z2683,Z3862⟩⟩,⟨⟨⟨Z61,Z3980,Z61,Z61⟩,Z935,(R u57 Z2074 57),(R u30 Z3167 30)⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R u109 (R u101 Z2304 101) 109),Z3470⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,(R u92 Z1435 92),Z2586,Z3712⟩,⟨Z775,Z1727,Z2755,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3998 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z976,(R Z2164 u122 122),Z3275⟩,⟨⟨Z450,(R Z4074 u96 96),Z450,Z450⟩,Z1220,(R u109 Z2362 109),Z3521⟩,⟨(R u92 Z588 92),(R (R Z1498 u94 94) u125 125),Z2633,Z3775⟩,⟨(R u1 Z814 1),Z1788,Z2810,(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z185,(R Z4016 u63 63),Z185,Z185⟩,Z1051,Z2225,Z3336⟩,⟨⟨Z480,Z4111,Z480,Z480⟩,(R u121 Z1276 121),Z2463,Z3610⟩,⟨(R u30 Z664 30),(R u30 Z1518 30),Z2657,Z3825⟩,⟨Z878,Z1843,(R u57 Z2920 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,(R u37 (R u7 Z1971 7) 37),Z3052⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4042,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u7 Z1143 7),Z2260,Z3417⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R Z1366 u28 28),Z2541,Z3663⟩,⟨(R u71 Z740 71),(R Z1604 u96 96),Z2693,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R u121 Z2100 121),(R Z3179 u58 58)⟩,⟨⟨Z410,Z4060,Z410,Z410⟩,Z1189,(R u109 (R u101 Z2317 101) 109),Z3488⟩,⟨⟨Z555,(R Z4157 u63 63),Z555,Z555⟩,(R (R u92 Z1443 92) u96 96),(R Z2593 u122 122),Z3718⟩,⟨Z788,Z1735,Z2765,Z3905⟩⟩,⟨⟨⟨Z157,(R Z4002 u96 96),Z157,Z157⟩,(R Z994 u28 28),(R Z2169 u122 122),Z3317⟩,⟨⟨Z456,(R (R Z4078 u63 63) u96 96),Z456,Z456⟩,(R u57 Z1244 57),Z2371,Z3564⟩,⟨(R (R Z621 u5 5) u45 45),(R u30 Z1504 30),(R Z2645 u123 123),Z3782⟩,⟨(R u65 Z847 65),(R (R Z1814 u97 97) u103 103),(R (R (R Z2855 u103 103) u117 117) u120 120),Z3930⟩⟩,⟨⟨⟨Z191,Z4022,Z191,Z191⟩,Z1076,Z2232,Z3351⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,Z1288,(R Z2484 u128 128),Z3616⟩,⟨(R Z699 u94 94),Z1553,Z2661,Z3829⟩,⟨Z884,Z1852,(R u57 Z2924 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3972,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z913,Z2023,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u7 Z341 7),(R Z4046 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2264,Z3433⟩,⟨⟨Z535,Z4145,Z535,Z535⟩,(R Z1393 u123 123),(R Z2562 u58 58),Z3670⟩,⟨(R u71 Z749 71),(R u30 Z1620 30),(R Z2699 u120 120),Z3877⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,Z961,Z2117,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4064 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1195,Z2346,Z3505⟩,⟨⟨(R Z569 u28 28),(R Z4161 u63 63),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1473,Z2615,Z3746⟩,⟨Z799,Z1758,Z2770,(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,(R u92 Z1011 92),Z2194,Z3322⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,(R u57 Z1251 57),(R u109 Z2409 109),Z3572⟩,⟨Z631,(R u30 Z1510 30),Z2649,Z3789⟩,⟨Z859,Z1825,Z2874,Z3936⟩⟩,⟨⟨⟨Z290,(R Z4027 u48 48),Z290,Z290⟩,Z1109,Z2239,Z3373⟩,⟨⟨Z490,(R Z4124 u120 120),Z490,Z490⟩,(R u92 Z1316 92),Z2488,Z3632⟩,⟨(R Z704 u94 94),Z1559,Z2665,Z3835⟩,⟨Z889,Z1868,(R u57 Z2928 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3976 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R (R (R Z2058 u102 102) u103 103) u120 120),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z363 71),(R Z4050 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),Z2271,Z3439⟩,⟨⟨Z543,(R (R Z4149 u48 48) u120 120),Z543,Z543⟩,(R u92 Z1428 92),Z2568,Z3696⟩,⟨Z764,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R Z2138 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z440,(R Z4070 u96 96),Z440,Z440⟩,Z1201,(R u109 Z2356 109),Z3510⟩,⟨⟨(R u92 Z575 92),Z4165,(R u92 Z575 92),(R u92 Z575 92)⟩,(R Z1494 u94 94),Z2621,Z3756⟩,⟨(R Z808 u96 96),(R (R Z1763 u97 97) u102 102),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3919⟩⟩,⟨⟨⟨Z180,Z4012,Z180,Z180⟩,(R Z1044 u5 5),(R Z2220 u123 123),Z3327⟩,⟨⟨Z476,Z4106,Z476,Z476⟩,(R u121 Z1268 121),Z2415,Z3579⟩,⟨(R u109 Z641 109),(R u30 Z1514 30),Z2653,Z3820⟩,⟨Z868,Z1839,Z2882,Z3940⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4031,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1126 u94 94),Z2252,Z3386⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,Z1341,(R u57 Z2499 57),Z3645⟩,⟨(R u7 Z714 7),(R Z1579 u63 63),Z2676,Z3858⟩,⟨Z895,(R u37 Z1880 37),(R u121 Z2944 121),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,(R u37 Z1910 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),Z2257,Z3408⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,(R Z1363 u28 28),(R u121 Z2523 121),Z3658⟩,⟨(R u71 Z733 71),Z1595,Z2687,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,Z940,(R u57 Z2080 57),(R u30 Z3168 30)⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,Z1182,(R u109 (R u101 Z2307 101) 109),Z3472⟩,⟨⟨Z548,(R Z4154 u120 120),Z548,Z548⟩,(R u92 Z1436 92),(R Z2589 u122 122),Z3713⟩,⟨(R Z780 u48 48),Z1729,Z2758,Z3902⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,Z980,(R Z2166 u122 122),Z3277⟩,⟨⟨Z453,(R (R Z4075 u96 96) u120 120),Z453,Z453⟩,(R (R Z1233 u96 96) u120 120),(R u109 Z2365 109),Z3524⟩,⟨(R u92 Z591 92),(R u30 Z1501 30),(R Z2641 u123 123),Z3776⟩,⟨(R u1 Z828 1),Z1791,Z2813,(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z186,Z4017,Z186,Z186⟩,Z1054,Z2226,Z3337⟩,⟨⟨Z481,Z4112,Z481,Z481⟩,(R u121 Z1277 121),Z2468,Z3613⟩,⟨(R u30 Z668 30),(R u30 Z1519 30),Z2658,Z3826⟩,⟨Z879,Z1844,(R u57 Z2921 57),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,(R u37 (R u7 Z1973 7) 37),(R Z3073 u58 58)⟩,⟨⟨Z334,(R Z4043 u48 48),Z334,Z334⟩,(R u7 Z1146 7),Z2261,Z3424⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,(R u92 Z1372 92),Z2547,Z3665⟩,⟨(R u71 Z742 71),(R u30 Z1608 30),(R Z2695 u120 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,(R u121 (R u109 Z2102 109) 121),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4061 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1191,(R u109 (R u101 Z2320 101) 109),Z3489⟩,⟨⟨Z557,(R Z4158 u120 120),Z557,Z557⟩,(R (R u92 Z1445 92) u96 96),Z2594,Z3721⟩,⟨Z791,Z1752,Z2766,Z3906⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,(R Z995 u28 28),Z2170,Z3318⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R u57 Z1245 57),Z2374,Z3568⟩,⟨(R (R Z623 u5 5) u45 45),(R u30 Z1506 30),(R Z2646 u123 123),Z3783⟩,⟨(R u65 Z849 65),(R (R Z1817 u97 97) u103 103),(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4023,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1105,Z2233,Z3352⟩,⟨⟨Z485,(R Z4118 u48 48),Z485,Z485⟩,(R u30 Z1293 30),(R Z2485 u128 128),Z3617⟩,⟨(R Z701 u94 94),Z1554,Z2662,Z3830⟩,⟨Z885,Z1863,(R u57 Z2925 57),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3973 u48 48),Z35,Z35⟩,Z917,Z2030,(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R u7 Z342 7),Z4047,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),Z2266,Z3434⟩,⟨⟨Z538,(R Z4146 u63 63),Z538,Z538⟩,(R u92 Z1422 92),(R Z2563 u58 58),Z3689⟩,⟨Z754,(R Z1631 u28 28),(R u37 Z2703 37),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3991,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,Z2122,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4065 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,Z2347,Z3506⟩,⟨⟨(R Z570 u28 28),(R Z4162 u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1485,Z2616,Z3750⟩,⟨Z802,(R (R Z1760 u97 97) u102 102),Z2771,(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z163,Z4009,Z163,Z163⟩,(R u92 Z1014 92),Z2195,Z3323⟩,⟨⟨Z470,(R Z4101 u63 63),Z470,Z470⟩,(R u57 Z1253 57),(R u109 Z2411 109),Z3574⟩,⟨(R u109 Z632 109),(R u30 Z1511 30),Z2650,Z3792⟩,⟨Z864,Z1831,Z2875,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4028,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1112,Z2243,Z3382⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,(R u92 Z1317 92),(R u57 Z2490 57),Z3633⟩,⟨(R u7 Z707 7),Z1564,Z2666,Z3840⟩,⟨Z891,Z1869,(R (R u57 Z2929 57) u58 58),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3977,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R (R (R Z2060 u102 102) u103 103) u120 120),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2273,Z3443⟩,⟨⟨Z544,(R Z4150 u48 48),Z544,Z544⟩,(R u92 Z1429 92),Z2573,Z3707⟩,⟨Z769,(R u37 (R u1 Z1678 1) 37),Z2722,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3995 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R Z2140 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z443,(R Z4071 u96 96),Z443,Z443⟩,Z1202,(R u109 Z2358 109),Z3512⟩,⟨⟨(R u92 Z582 92),(R Z4166 u63 63),(R u92 Z582 92),(R u92 Z582 92)⟩,(R (R Z1495 u94 94) u125 125),Z2623,Z3757⟩,⟨(R Z809 u96 96),Z1765,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3922⟩⟩,⟨⟨⟨Z182,(R Z4013 u120 120),Z182,Z182⟩,(R Z1046 u5 5),(R Z2221 u123 123),Z3328⟩,⟨⟨Z477,(R Z4107 u48 48),Z477,Z477⟩,(R u121 Z1270 121),Z2418,Z3589⟩,⟨(R u109 Z644 109),(R u30 Z1515 30),Z2654,Z3821⟩,⟨Z875,Z1840,Z2884,Z3941⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4032,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),Z2253,Z3388⟩,⟨⟨Z499,(R Z4133 u48 48),Z499,Z499⟩,Z1352,(R u57 Z2503 57),Z3651⟩,⟨(R u7 Z716 7),Z1590,Z2677,Z3859⟩,⟨Z899,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z3959 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,Z905,(R u37 Z1913 37),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z328 71),Z4039,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),Z2258,Z3410⟩,⟨⟨Z512,(R Z4139 u63 63),Z512,Z512⟩,(R Z1364 u28 28),(R u121 Z2529 121),Z3660⟩,⟨(R u71 Z736 71),Z1597,Z2688,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,(R u121 Z2093 121),(R u30 Z3174 30)⟩,⟨⟨Z387,(R Z4058 u48 48),Z387,Z387⟩,Z1183,(R u109 (R u101 Z2311 101) 109),Z3477⟩,⟨⟨Z550,Z4155,Z550,Z550⟩,(R u92 Z1440 92),(R Z2591 u122 122),Z3715⟩,⟨(R Z782 u48 48),Z1732,Z2760,Z3903⟩⟩,⟨⟨⟨Z155,Z4000,Z155,Z155⟩,Z982,(R Z2167 u122 122),Z3279⟩,⟨⟨Z454,(R Z4076 u96 96),Z454,Z454⟩,Z1235,Z2367,Z3550⟩,⟨Z594,(R u30 Z1502 30),(R Z2642 u123 123),Z3778⟩,⟨Z833,Z1799,(R Z2832 u63 63),Z3927⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,(R (R Z1072 u69 69) u117 117),Z2227,Z3339⟩,⟨⟨Z482,(R Z4113 u63 63),Z482,Z482⟩,(R u121 Z1279 121),(R Z2482 u128 128),Z3614⟩,⟨Z683,(R u30 Z1520 30),Z2659,Z3827⟩,⟨Z880,Z1845,(R u57 Z2922 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R u37 (R u7 Z1974 7) 37),(R (R Z3074 u28 28) u58 58)⟩,⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2262,Z3425⟩,⟨⟨Z523,(R Z4143 u120 120),Z523,Z523⟩,(R u92 Z1373 92),Z2551,Z3666⟩,⟨(R u71 Z745 71),(R u30 Z1609 30),(R Z2696 u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R u121 Z2106 121),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4062,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1193,(R (R u109 Z2325 109) u125 125),Z3495⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,(R (R u92 Z1446 92) u96 96),Z2607,Z3722⟩,⟨Z795,Z1753,Z2767,Z3907⟩⟩,⟨⟨⟨Z159,Z4005,Z159,Z159⟩,(R Z996 u28 28),Z2191,Z3319⟩,⟨⟨Z461,Z4087,Z461,Z461⟩,(R u57 Z1248 57),Z2382,Z3569⟩,⟨Z628,(R u30 Z1507 30),Z2647,Z3784⟩,⟨(R u65 Z853 65),Z1818,Z2861,Z3934⟩⟩,⟨⟨⟨Z284,Z4025,Z284,Z284⟩,Z1106,Z2237,Z3353⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,(R u30 Z1305 30),(R Z2486 u128 128),Z3619⟩,⟨(R Z702 u94 94),Z1556,Z2663,Z3832⟩,⟨Z886,Z1865,(R u57 Z2926 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3974,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R Z2033 u48 48),(R u92 Z3098 92)⟩,⟨⟨(R u7 Z343 7),Z4048,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),Z2267,Z3436⟩,⟨⟨Z540,(R Z4147 u48 48),Z540,Z540⟩,(R u92 Z1423 92),(R Z2565 u58 58),Z3690⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3992 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,Z2126,Z3257⟩,⟨⟨(R u65 Z428 65),(R Z4067 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1199,Z2348,Z3508⟩,⟨⟨(R Z571 u28 28),(R Z4163 u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1487,Z2618,Z3752⟩,⟨(R Z805 u96 96),(R (R Z1761 u97 97) u102 102),Z2797,Z3913⟩⟩,⟨⟨⟨Z164,(R Z4010 u48 48),Z164,Z164⟩,Z1019,(R Z2217 u123 123),Z3324⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,(R u57 Z1254 57),(R u109 Z2412 109),Z3577⟩,⟨(R u109 Z635 109),(R u30 Z1512 30),Z2651,Z3801⟩,⟨Z865,Z1834,Z2880,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4029,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),Z2250,Z3384⟩,⟨⟨Z494,Z4128,Z494,Z494⟩,(R u92 Z1328 92),(R u57 Z2493 57),Z3635⟩,⟨(R u7 Z710 7),Z1565,Z2667,Z3841⟩,⟨Z892,Z1870,(R u121 Z2942 121),(R Z3956 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z2064,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),Z2274,Z3446⟩,⟨⟨Z545,(R Z4151 u48 48),Z545,Z545⟩,(R u92 Z1430 92),Z2577,Z3708⟩,⟨Z770,Z1712,Z2753,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3996,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,(R Z2141 u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z444,(R (R Z4072 u48 48) u96 96),Z444,Z444⟩,Z1206,(R u109 Z2359 109),Z3514⟩,⟨⟨(R u92 Z584 92),(R Z4167 u63 63),(R u92 Z584 92),(R u92 Z584 92)⟩,(R (R Z1496 u94 94) u125 125),Z2626,Z3763⟩,⟨(R Z810 u96 96),Z1773,Z2806,Z3923⟩⟩,⟨⟨⟨Z183,Z4014,Z183,Z183⟩,(R Z1047 u5 5),(R Z2222 u123 123),Z3331⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,(R u121 Z1271 121),(R u109 Z2420 109),Z3604⟩,⟨(R Z646 u69 69),(R u30 Z1516 30),Z2655,Z3823⟩,⟨Z876,Z1841,Z2885,Z3942⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4033 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),Z2254,Z3390⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,Z1355,(R u57 Z2506 57),Z3653⟩,⟨(R u7 Z722 7),Z1591,Z2681,Z3860⟩,⟨Z901,(R u37 Z1906 37),(R u57 Z3001 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3965 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),Z2259,Z3412⟩,⟨⟨Z515,(R Z4140 u48 48),Z515,Z515⟩,(R Z1365 u28 28),(R (R Z2537 u97 97) u117 117),Z3661⟩,⟨(R u71 Z739 71),Z1598,Z2689,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u121 (R u109 Z2096 109) 121),(R u30 Z3178 30)⟩,⟨⟨(R u1 Z389 1),Z4059,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1187,(R u109 (R u101 Z2313 101) 109),Z3479⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,(R (R u92 Z1441 92) u96 96),(R Z2592 u122 122),Z3716⟩,⟨Z785,Z1734,Z2764,Z3904⟩⟩,⟨⟨⟨Z156,Z4001,Z156,Z156⟩,(R Z992 u28 28),(R Z2168 u122 122),Z3282⟩,⟨⟨Z455,(R Z4077 u96 96),Z455,Z455⟩,(R u57 Z1239 57),Z2368,Z3563⟩,⟨Z599,(R u30 Z1503 30),(R Z2644 u123 123),Z3780⟩,⟨(R u65 Z840 65),(R (R Z1813 u97 97) u103 103),Z2850,Z3928⟩⟩,⟨⟨⟨Z188,(R Z4019 u96 96),Z188,Z188⟩,(R (R Z1075 u69 69) u117 117),Z2231,Z3341⟩,⟨⟨Z483,Z4114,Z483,Z483⟩,(R u121 Z1280 121),Z2483,Z3615⟩,⟨Z689,(R u30 Z1521 30),Z2660,Z3828⟩,⟨Z883,Z1851,(R u57 Z2923 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,Z2011,(R (R Z3075 u28 28) u58 58)⟩,⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),Z2263,Z3432⟩,⟨⟨Z529,Z4144,Z529,Z529⟩,Z1384,Z2560,Z3668⟩,⟨(R u71 Z748 71),Z1614,(R Z2698 u120 120),Z3876⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,Z958,(R u121 (R u109 Z2109 109) 121),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4063,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1194,Z2329,Z3498⟩,⟨⟨(R Z567 u28 28),Z4160,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1447,Z2610,Z3724⟩,⟨Z797,Z1754,Z2768,Z3908⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,(R u92 Z998 92),Z2193,Z3321⟩,⟨⟨Z467,(R Z4089 u48 48),Z467,Z467⟩,(R u57 Z1250 57),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3570⟩,⟨(R u109 Z629 109),(R u30 Z1509 30),Z2648,Z3786⟩,⟨(R u65 Z856 65),Z1822,Z2862,Z3935⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1108,Z2238,Z3359⟩,⟨⟨Z487,Z4122,Z487,Z487⟩,(R (R Z1312 u28 28) u58 58),(R Z2487 u128 128),Z3620⟩,⟨(R Z703 u94 94),Z1558,Z2664,Z3833⟩,⟨Z887,Z1866,(R u57 Z2927 57),(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3975,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z2055,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4049 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),Z2268,Z3437⟩,⟨⟨Z541,(R Z4148 u48 48),Z541,Z541⟩,(R u92 Z1424 92),(R Z2567 u58 58),Z3691⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R u37 Z2714 37),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3993,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z968,Z2135,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z436,(R Z4068 u96 96),Z436,Z436⟩,Z1200,(R (R Z2353 u45 45) u48 48),Z3509⟩,⟨⟨(R Z572 u28 28),(R (R Z4164 u63 63) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1490,Z2619,Z3754⟩,⟨(R Z807 u96 96),(R Z1762 u97 97),(R (R (R Z2800 u102 102) u117 117) u120 120),Z3916⟩⟩,⟨⟨⟨Z178,Z4011,Z178,Z178⟩,Z1041,(R Z2219 u123 123),Z3325⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,(R u121 Z1265 121),Z2414,Z3578⟩,⟨Z637,(R u30 Z1513 30),Z2652,Z3806⟩,⟨Z866,Z1836,Z2881,Z3939⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4030 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1124 u94 94),Z2251,Z3385⟩,⟨⟨Z496,(R Z4130 u63 63),Z496,Z496⟩,(R (R Z1339 u94 94) u122 122),(R u57 Z2497 57),Z3644⟩,⟨(R u7 Z713 7),(R Z1577 u63 63),Z2675,Z3854⟩,⟨Z894,(R u37 Z1873 37),(R u121 Z2943 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3979 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u57 Z2067 57),Z3158⟩,⟨⟨(R u71 Z368 71),Z4054,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2275,Z3469⟩,⟨⟨Z546,(R (R Z4152 u48 48) u63 63),Z546,Z546⟩,(R u92 Z1434 92),Z2579,Z3710⟩,⟨Z772,Z1726,Z2754,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3997,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,(R Z2143 u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z447,(R Z4073 u96 96),Z447,Z447⟩,Z1209,(R u109 Z2361 109),Z3515⟩,⟨(R u92 Z586 92),(R (R Z1497 u94 94) u125 125),Z2627,Z3769⟩,⟨Z811,Z1787,Z2807,Z3924⟩⟩,⟨⟨⟨Z184,Z4015,Z184,Z184⟩,Z1050,Z2223,Z3335⟩,⟨⟨Z479,(R Z4110 u120 120),Z479,Z479⟩,(R u121 Z1274 121),(R u109 Z2424 109),Z3609⟩,⟨Z652,(R u30 Z1517 30),Z2656,Z3824⟩,⟨Z877,Z1842,(R u57 Z2919 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4034,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2255,Z3401⟩,⟨⟨Z503,(R Z4136 u120 120),Z503,Z503⟩,Z1358,Z2511,Z3654⟩,⟨(R u7 Z723 7),Z1592,Z2682,Z3861⟩,⟨Z902,(R u37 Z1907 37),(R u57 Z3002 57),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
