import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1565780 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 89464347826477860678582280) (lf 9003002018649834291348) (lf 69826438225983)) (node (lf 11879456909) (lf 97318390276241) (lf 121510733455517) (lf 3473719)) (node (lf 31338296188937) (lf 140200686117051) (lf 13208364209916567142438) (lf 3506535)) (node (lf 106113677910173) (lf 99135754527527676485861384) (lf 9298240007368016167116) (lf 1884262))) (node (node (lf 11074183301) (lf 129205167022243) (lf 1777753) (lf 3187075)) (node (lf 1220629) (lf 1396146674501730326) (lf 53332690001951) (lf 3227973)) (node (lf 102815008792731) (lf 35738222010417) (lf 57731273269289) (lf 3219847)) (node (lf 15235063971) (lf 1679437) (lf 1974385) (lf 131954281152576))) (node (node (lf 92919001325701) (lf 8707709976289488486540) (lf 14564384969) (lf 3211535)) (node (lf 954848893111279762) (lf 102816351084699) (lf 12986944728738600517664) (lf 3342673)) (node (lf 8117414157133615939732) (lf 11953868503918762827780) (lf 128108474212521) (lf 125354526933016)) (node (lf 125905692565667) (lf 1712209) (lf 2007219) (lf 125358687682646))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 999920078253867162) (lf 3490073)) (node (lf 100615985504407) (lf 139100906021037) (lf 13134568226422339960868) (lf 3408225)) (node (lf 12819095703) (lf 56630687899719) (lf 68727060930661) (lf 125355600674856)) (node (lf 100616656707747) (lf 14430134419) (lf 1024107) (lf 139654889193596)))) (node (node (node (lf 10872832132) (lf 128104447402121) (lf 1540282755513507862) (lf 17114587327)) (node (lf 11879587985) (lf 132503030800529) (lf 123709890863261) (lf 3277117)) (node (lf 84628054252200188107194376) (lf 105015911309471) (lf 127008828350631) (lf 3309935)) (node (lf 106113677893777) (lf 119310502125705) (lf 69826572574827) (lf 105565330604086))) (node (node (lf 1122313) (lf 97318390292645) (lf 53332287348809) (lf 3285391)) (node (lf 46731190542357) (lf 855784546461073558) (lf 140202699612375) (lf 3375433)) (node (lf 120409073868947) (lf 11806208975238779502624) (lf 62129453998121) (lf 3441021)) (node (lf 8338730055520019054755) (lf 5167947789) (lf 62129722695729) (lf 123158724870216))) (node (node (lf 110511187435657) (lf 7449485359) (lf 14564368585) (lf 3457297)) (node (lf 1237015) (lf 846779546229620890) (lf 8302034753247350751392) (lf 3490133)) (node (lf 1302559) (lf 112713432342661) (lf 15638012073) (lf 109961632350236)) (node (lf 125905692565637) (lf 53331750363153) (lf 134155586912434) (lf 139652339056726))) (node (node (lf 1302673) (lf 62125695672361) (lf 53332555816989) (lf 3227941)) (node (lf 118209782210711) (lf 1564735) (lf 130307766132901) (lf 3514795)) (node (lf 35736342749209) (lf 127008023060679) (lf 68727060930605) (lf 109962706092076)) (node (lf 127005875314855) (lf 1531274456747122756) (lf 1040475) (lf 127005875314855)))) (node (node (node (lf 4630618117) (lf 8560081976655523119240) (lf 122610110881943) (lf 2089185)) (node (lf 1543675923) (lf 12282388643) (lf 139103053717661) (lf 3375425)) (node (lf 720660063086346376) (lf 140200551833775) (lf 1071984270166769830) (lf 3441009)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 13503521126143666995246) (lf 123157516910646))) (node (node (lf 40133852274697) (lf 130303739125925) (lf 53332287332377) (lf 3514795)) (node (lf 86321931657363) (lf 104465886920854) (lf 1843297) (lf 3490121)) (node (lf 51131384569877) (lf 12953575585) (lf 16175145191) (lf 3359103)) (node (lf 55528357404707) (lf 14832771277) (lf 13577312605488510795824) (lf 117661971955796))) (node (node (lf 900812294115631236) (lf 16040468655) (lf 15101272217) (lf 3227925)) (node (lf 30238650343447) (lf 68723839311931) (lf 15772475619) (lf 3424599)) (node (lf 6375858207) (lf 125908377247941) (lf 15906726115) (lf 126454307012636)) (node (lf 30239321546787) (lf 123709085556881) (lf 16980549861) (lf 138553498501216))) (node (node (lf 1187857) (lf 62125695639569) (lf 53332555767837) (lf 3424553)) (node (lf 963870386419851410) (lf 35738356211743) (lf 9003056068993060733092) (lf 3424613)) (node (lf 53328528777241) (lf 1646665) (lf 130307900350637) (lf 1490998)) (node (lf 819750800968704162) (lf 121510599237843) (lf 68726792364093) (lf 819750800968704162)))) (node (node (node (lf 13221568645) (lf 102816082665643) (lf 999917878962176150) (lf 2072769)) (node (lf 10403111059) (lf 1499191) (lf 1826911) (lf 3506497)) (node (lf 972865490711134344) (lf 1581121) (lf 57731273498697) (lf 3539313)) (node (lf 1335331) (lf 1794253) (lf 131407411994799) (lf 109964048269376))) (node (node (lf 9740205152083120300036) (lf 130303739076749) (lf 119311441764553) (lf 3326217)) (node (lf 117108525703317) (lf 31339772715033) (lf 53332689952801) (lf 3244363)) (node (lf 88521223397525) (lf 55531042054213) (lf 128108608430249) (lf 3473791)) (node (lf 55528357404677) (lf 15906611405) (lf 16175194289) (lf 131955623329876))) (node (node (lf 9887797121270329483268) (lf 12819226791) (lf 14967087323) (lf 3375385)) (node (lf 47832447049751) (lf 11658900734477227884572) (lf 57731139018789) (lf 3211615)) (node (lf 14966595743) (lf 954875284611965060) (lf 1071986469458690218) (lf 1376296)) (node (lf 56628540137507) (lf 14430150867) (lf 2007257) (lf 139653278580836))) (node (node (lf 5435957257) (lf 106114751783085) (lf 68725718556749) (lf 3178801)) (node (lf 31338296188951) (lf 96114251522628260181950494) (lf 61029942616103) (lf 3359079)) (node (lf 53328528744465) (lf 99135754527527676485877828) (lf 139104127590605) (lf 1736788)) (node (lf 1384489) (lf 8117540287063797563540) (lf 16980353213) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 89464347826477860678565896) (lf 1761367) (lf 1720444884026638398)) (node (lf 10805715081) (lf 106114751766673) (lf 139103053766813) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 106115691372719) (lf 1612349146650951718) (lf 3539303)) (node (lf 123705863954589) (lf 128106595147973) (lf 8855504637150434525356) (lf 1966192))) (node (node (lf 13221666949) (lf 1053937981860438178) (lf 53332287348821) (lf 3195139)) (node (lf 15944596496403) (lf 11437260579666835849238) (lf 69825498701855) (lf 3211591)) (node (lf 102814874558611) (lf 35737953509409) (lf 62129454227529) (lf 3375485)) (node (lf 11476983971) (lf 5436448837) (lf 62129856946225) (lf 138551351017536))) (node (node (lf 110511187370117) (lf 8707709974640019669132) (lf 119311441666201) (lf 3244303)) (node (lf 954846693886673028) (lf 855787295844221098) (lf 12986944728738600452128) (lf 3391829)) (node (lf 8117414157133615939724) (lf 11953940561512800755716) (lf 16175145161) (lf 131951596797976)) (node (lf 95119098552453) (lf 62128917192781) (lf 1859795) (lf 126458199326806))) (node (node (lf 95118293049477) (lf 62125695688745) (lf 1810525) (lf 3522841)) (node (lf 118209782161559) (lf 139100906021021) (lf 1603338648727093284) (lf 3440993)) (node (lf 14966579351) (lf 179226167279687) (lf 62129722662989) (lf 126455112319016)) (node (lf 127004935774371) (lf 981902380739747986) (lf 1024091) (lf 127004935774371)))) (node (node (node (lf 1089541) (lf 128104447385737) (lf 1540279456911376406) (lf 140203706269886)) (node (lf 14027071633) (lf 8855301943827497320592) (lf 139103322218653) (lf 3326269)) (node (lf 88520954929301) (lf 140200551866551) (lf 1071984270166999238) (lf 3342703)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 69826572574823) (lf 109963377180726))) (node (node (lf 22541129293829) (lf 103915728511147) (lf 53332287348761) (lf 3326211)) (node (lf 46730922074117) (lf 104465887019174) (lf 140202699579551) (lf 3408201)) (node (lf 981871590655615122) (lf 11806208975238511067168) (lf 15638257893) (lf 3473789)) (node (lf 1351717) (lf 7315628109) (lf 62129454063665) (lf 125357748158536))) (node (node (lf 110512261177481) (lf 7449600047) (lf 119311307448473) (lf 3490065)) (node (lf 17044108140563) (lf 855786745484361882) (lf 15504023779) (lf 3539285)) (node (lf 4228128799) (lf 125908377215173) (lf 8855486620552901755048) (lf 116558702215196)) (node (lf 774711505958748292) (lf 62128917192721) (lf 2072821) (lf 125359358771296))) (node (node (lf 1433745) (lf 62126769446957) (lf 68725718605853) (lf 3227943)) (node (lf 819742003801809042) (lf 35738356244535) (lf 9003074085041039229124) (lf 3539297)) (node (lf 53330676293663) (lf 14362935495) (lf 68726792429613) (lf 116559775957036)) (node (lf 100617059360931) (lf 12544200349672429617172) (lf 1040443) (lf 100617059360931)))) (node (node (node (lf 4630814725) (lf 1044928033423917192) (lf 119311441649815) (lf 2089153)) (node (lf 1812127763) (lf 12282388627) (lf 139103053652125) (lf 3408193)) (node (lf 7969714099905612644488) (lf 140200551833759) (lf 1071983720075411622) (lf 3457393)) (node (lf 8265006124671624773784) (lf 8560262142083443769480) (lf 13503584176538450182190) (lf 126456051843126))) (node (node (lf 40134926016521) (lf 130303739125901) (lf 48933972287513) (lf 3547567)) (node (lf 117108257235091) (lf 855784546461073558) (lf 53332690051153) (lf 3539273)) (node (lf 85837127537679366701088780) (lf 1613893) (lf 132506789404841) (lf 3383707)) (node (lf 24741763391493) (lf 15906513101) (lf 13577312605488242360368) (lf 123159530176596))) (node (node (lf 900812294652502148) (lf 11745452199) (lf 14564270233) (lf 3211543)) (node (lf 47830836387863) (lf 35738221912093) (lf 15504007331) (lf 3473751)) (node (lf 10805829787) (lf 117111747289221) (lf 15906726059) (lf 131951865233436)) (node (lf 30239724216359) (lf 123709085524113) (lf 16980549845) (lf 126459138850916))) (node (node (lf 3288473613) (lf 62126769446929) (lf 68725987057741) (lf 3457321)) (node (lf 1253401) (lf 69823350956087) (lf 9003074083391570215076) (lf 3457381)) (node (lf 53328528777233) (lf 44535120453701) (lf 139104127639725) (lf 1523770)) (node (lf 1035923583082487970) (lf 121510330785989) (lf 1711436585126035516) (lf 1035923583082487970)))) (node (node (node (lf 10000375941) (lf 102815948431523) (lf 972895731106496662) (lf 1974465)) (node (lf 14161207443) (lf 34638307581975) (lf 53332690034775) (lf 3522881)) (node (lf 972865490711117960) (lf 35738356260913) (lf 57731273498665) (lf 3252619)) (node (lf 2617548835) (lf 1925325) (lf 1080995317913796782) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 6936768500368374268044) (lf 14564384981) (lf 3178765)) (node (lf 117108257235077) (lf 35737953443865) (lf 53332555800657) (lf 3260747)) (node (lf 121506840682651) (lf 46734143692805) (lf 132506789388489) (lf 3506559)) (node (lf 10773348923201055662084) (lf 14832738445) (lf 16174948529) (lf 138552693194836))) (node (node (lf 9887797121271134789636) (lf 16040452263) (lf 14832853203) (lf 3408153)) (node (lf 10256777044239291965458) (lf 106115557187757) (lf 59930162274341) (lf 3277151)) (node (lf 10671579287) (lf 1026932878649892996) (lf 1941613) (lf 100066832859176)) (node (lf 56628540203047) (lf 14698586323) (lf 1908953) (lf 131956831289446))) (node (node (lf 82209907429036952849055752) (lf 132503030849709) (lf 68725718556701) (lf 3359031)) (node (lf 31337759301641) (lf 106115691405495) (lf 1612349146718330950) (lf 3408231)) (node (lf 53330676293657) (lf 99135164195684672269221896) (lf 139104127590573) (lf 1753174)) (node (lf 57727112224777) (lf 9003002018649834406036) (lf 1139544861982818492) (lf 57727112224777))))) (node (node (node (node (lf 1335429) (lf 92919941079177) (lf 52232641372183) (lf 17114718431)) (node (lf 11879456905) (lf 132503030833297) (lf 139103322218709) (lf 3522871)) (node (lf 84628054252196339615170568) (lf 106115691372703) (lf 128108608413863) (lf 3211631)) (node (lf 106113677910169) (lf 110514274869385) (lf 1957999) (lf 2064508))) (node (node (lf 13221798021) (lf 1417261) (lf 48934106603593) (lf 3227907)) (node (lf 46730922074131) (lf 105015642841255) (lf 12913288357382577635358) (lf 3227975)) (node (lf 120407060603027) (lf 11806208975238779568176) (lf 62129454227497) (lf 3391869)) (node (lf 15235080355) (lf 6241787981) (lf 62129856913457) (lf 116561655005256))) (node (node (lf 110512261111941) (lf 8707709976289488437388) (lf 14564384921) (lf 3260687)) (node (lf 954848892909928580) (lf 855787295844221082) (lf 12986944728738332016672) (lf 3424597)) (node (lf 8117414155484147122316) (lf 117111747322053) (lf 16175145129) (lf 94568469331996)) (node (lf 125905692598437) (lf 53331750395921) (lf 1859763) (lf 131955757547606))) (node (node (lf 112711552966797) (lf 62126769446959) (lf 53332555817045) (lf 3391773)) (node (lf 100615985488019) (lf 139100905906333) (lf 1603340847750348836) (lf 3473761)) (node (lf 14966841503) (lf 179227241021511) (lf 62129722662957) (lf 131952670539816)) (node (lf 100617059377319) (lf 1744981) (lf 1024059) (lf 100617059377319)))) (node (node (node (lf 872488965) (lf 792726454291169416) (lf 12617996333166656798742) (lf 2089213)) (node (lf 14027202705) (lf 8855301943827497287824) (lf 139103053717709) (lf 3277119)) (node (lf 119307280507017) (lf 140200551866543) (lf 1071984270166999206) (lf 3375473)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 62129856897071) (lf 116560447045686))) (node (node (lf 22541666164741) (lf 130304007577771) (lf 48934106505241) (lf 3350935)) (node (lf 10182728842672787832836) (lf 104465887019158) (lf 1008928926708973726) (lf 3424585)) (node (lf 1286173) (lf 11806208974138999439392) (lf 128108608659657) (lf 3506557)) (node (lf 24741763391523) (lf 7315496973) (lf 13577312605488510992464) (lf 131954818023496))) (node (node (lf 110512261243017) (lf 11879702695) (lf 14564368537) (lf 3522833)) (node (lf 30238247673875) (lf 1548349) (lf 15772459235) (lf 3359063)) (node (lf 4228112411) (lf 117111478853765) (lf 1925227) (lf 117658213859356)) (node (lf 1026915284114751620) (lf 12396716465226405969936) (lf 2007269) (lf 126458870415456))) (node (node (lf 1433759) (lf 35737416572945) (lf 53332555767885) (lf 3375401)) (node (lf 963857191877664914) (lf 69823350956091) (lf 9003074085041039229092) (lf 3375461)) (node (lf 18143888220177) (lf 15436677319) (lf 132507057873069) (lf 123156845821996)) (node (lf 127005875298467) (lf 1531274456747122708) (lf 2072701) (lf 127005875298467)))) (node (node (node (lf 10000343173) (lf 1044931881915957384) (lf 122609976533143) (lf 2072817)) (node (lf 10134659219) (lf 12550824099) (lf 9298167940976811344076) (lf 3440961)) (node (lf 972865490711134356) (lf 9371810785588751483038) (lf 1908841) (lf 3482023)) (node (lf 8265006124671624741008) (lf 8560262142083443753096) (lf 132507192058031) (lf 131953610063926))) (node (node (lf 40134926082057) (lf 130304007577765) (lf 53332287234073) (lf 3178761)) (node (lf 117108525670547) (lf 35737953558569) (lf 53332690051105) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 46734412161093) (lf 15638257865) (lf 3408255)) (node (lf 55528357437477) (lf 14832738501) (lf 13577312604388730732592) (lf 125358553464916))) (node (node (lf 1155085) (lf 12819226795) (lf 8265118743802991411352) (lf 3227927)) (node (lf 47832447000599) (lf 68723839311917) (lf 15772442787) (lf 3490135)) (node (lf 10805829783) (lf 125908377182341) (lf 16040943787) (lf 138548935098396)) (node (lf 56628003282983) (lf 1080987069898653896) (lf 16443547861) (lf 131956697071716))) (node (node (lf 2214731785) (lf 91882494582086001678942224) (lf 53332555702301) (lf 3506473)) (node (lf 13745439023113) (lf 69823350956079) (lf 9003074085041038983332) (lf 3506533)) (node (lf 53330676293661) (lf 40136939708425) (lf 139104396091621) (lf 1572928)) (node (lf 1035927981531660455) (lf 117112149942421) (lf 16980484317) (lf 1035927981531660455)))) (node (node (node (lf 11074117765) (lf 129205167038635) (lf 999917878962077846) (lf 1843393)) (node (lf 14161240211) (lf 1396149973103861798) (lf 69825498701915) (lf 3547567)) (node (lf 1269787) (lf 35738356260897) (lf 62129454243913) (lf 3449251)) (node (lf 11208532131) (lf 1925339) (lf 1144046262788374702) (lf 117660629778496))) (node (node (lf 92918464454789) (lf 8707709976289488486564) (lf 119311441764505) (lf 3195149)) (node (lf 117108525670533) (lf 1531963) (lf 53332287299617) (lf 3293515)) (node (lf 121506572230805) (lf 55531042086981) (lf 15638241481) (lf 1245208)) (node (lf 95119098552483) (lf 15906480269) (lf 2007267) (lf 139652204838996))) (node (node (lf 95117487743109) (lf 16040583343) (lf 14832853147) (lf 3424537)) (node (lf 100615582834835) (lf 106115557187741) (lf 1603340847951945796) (lf 3318163)) (node (lf 12819095707) (lf 1026937276964839556) (lf 62129722712165) (lf 117659019165736)) (node (lf 10847144912193109418018) (lf 14295916691) (lf 16376463576) (lf 138553901154406))) (node (node (lf 9731940489) (lf 106114751783081) (lf 68725718491165) (lf 3408183)) (node (lf 31338296188949) (lf 106115691405487) (lf 1612349146718330918) (lf 3424615)) (node (lf 53330676293649) (lf 99135754527523827993837576) (lf 130307497500845) (lf 1835104)) (node (lf 89464347826477860678582308) (lf 9002984002601856041108) (lf 2089087) (lf 89464347826477860678582308))))) (node (node (node (node (lf 1335443) (lf 128104447402149) (lf 1540282755513507910) (lf 17114718399)) (node (lf 14026940553) (lf 106114751733905) (lf 123709890928797) (lf 3195197)) (node (lf 84628054252200188107210760) (lf 105015911309487) (lf 131407143526599) (lf 3285391)) (node (lf 88521223381137) (lf 128107132035271) (lf 62129856929895) (lf 2080894))) (node (node (lf 7231862348606289805445) (lf 33538393350181) (lf 48934106603545) (lf 3252619)) (node (lf 15944596496389) (lf 105015642742935) (lf 123710025195735) (lf 3342663)) (node (lf 120409073885339) (lf 11806208975238779568160) (lf 57731139051561) (lf 3416479)) (node (lf 15235113123) (lf 7315497029) (lf 62129856716849) (lf 117661166649416))) (node (node (lf 92919001391241) (lf 4228259887) (lf 15101272277) (lf 3326223)) (node (lf 954848893111279748) (lf 855787295844155546) (lf 12986944727638820388896) (lf 3473749)) (node (lf 8117414157133615890572) (lf 125907840344261) (lf 132506789159081) (lf 1277980)) (node (lf 125905424130181) (lf 62128917192777) (lf 1728691) (lf 138552827412566))) (node (node (lf 148437157003280) (lf 35737416605737) (lf 68725987057755) (lf 3522845)) (node (lf 118209782145171) (lf 1135012671898730668) (lf 13134568226422339960868) (lf 3490145)) (node (lf 1318945) (lf 179227241136199) (lf 68727060930637) (lf 1409068)) (node (lf 127005338443943) (lf 51132995510293) (lf 1040491) (lf 127005338443943)))) (node (node (node (lf 2483101701) (lf 1044931881915957412) (lf 119311441748167) (lf 2089201)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 121510330736797) (lf 3350935)) (node (lf 88520954912905) (lf 140200551866527) (lf 1044962122311188646) (lf 3408241)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 69826572574767) (lf 117659958689846))) (node (node (lf 22541666230281) (lf 103915460059301) (lf 53332287332425) (lf 3449251)) (node (lf 10182981046450943836164) (lf 100617260679318) (lf 1144037465621479582) (lf 3457353)) (node (lf 33537319477269) (lf 12953575601) (lf 128108608659625) (lf 3539325)) (node (lf 55528088969251) (lf 14027432133) (lf 13577312605488510992432) (lf 138551887888456))) (node (node (lf 900803498022609028) (lf 12819243183) (lf 123709622395033) (lf 3195157)) (node (lf 47830433718291) (lf 35738222026781) (lf 15369789603) (lf 3408215)) (node (lf 4228112407) (lf 125907571875973) (lf 16040960235) (lf 123155772080156)) (node (lf 1368103) (lf 114912724066449) (lf 2007253) (lf 131956428636256))) (node (node (lf 11678236816) (lf 62126769446953) (lf 68725987057749) (lf 3408169)) (node (lf 963870386419859607) (lf 35738356211759) (lf 8707908163813707907236) (lf 3391845)) (node (lf 35736342732825) (lf 15436792007) (lf 139104127639781) (lf 126455380754476)) (node (lf 127005875364007) (lf 1531272257522401300) (lf 8389500989) (lf 127005875364007)))) (node (node (node (lf 11074084997) (lf 1044931881915941000) (lf 999917878962176198) (lf 2072801)) (node (lf 10403094675) (lf 12550824083) (lf 9298167940976811278492) (lf 3473729)) (node (lf 972861642219094152) (lf 9371810785588483047582) (lf 62129454243941) (lf 3506545)) (node (lf 8265006124671490523280) (lf 181426532859980) (lf 140203773485287) (lf 138550679928886))) (node (node (lf 9740205143287027277828) (lf 130304812884133) (lf 123709622509781) (lf 3227913)) (node (lf 86321931657349) (lf 35737953558553) (lf 53332690018337) (lf 3195211)) (node (lf 85837127663781805736230924) (lf 55530505183301) (lf 15638257833) (lf 3441023)) (node (lf 55528088969221) (lf 15906480325) (lf 16175194349) (lf 126458065109076))) (node (node (lf 15944059559941) (lf 16040452267) (lf 1794139) (lf 3277079)) (node (lf 47832446984211) (lf 68723839311901) (lf 1053968771944571042) (lf 3539287)) (node (lf 12819112095) (lf 1026937276964864197) (lf 15772442795) (lf 139648446742556)) (node (lf 56628540153895) (lf 1080987069898653840) (lf 2007273) (lf 138553766936676))) (node (node (lf 3288473609) (lf 97318524526761) (lf 68725987057693) (lf 3522857)) (node (lf 31337759301653) (lf 69823350956063) (lf 1892455) (lf 3539301)) (node (lf 35736342700049) (lf 44535120437257) (lf 132507057627309) (lf 1638472)) (node (lf 1035927981531652258) (lf 9003002018649834406084) (lf 16980484285) (lf 1035927981531652258)))) (node (node (node (lf 13221601413) (lf 102816082649251) (lf 999917328870719638) (lf 1144052859925168320)) (node (lf 7748434236364146507923) (lf 1396149973103861782) (lf 69825498701911) (lf 3178821)) (node (lf 87421711769747) (lf 35738356228145) (lf 62129454243881) (lf 3187075)) (node (lf 11476967587) (lf 15705260236) (lf 1144046262788341934) (lf 123158187999296))) (node (node (lf 110510650499205) (lf 8707655931444491223180) (lf 123709622509721) (lf 3162383)) (node (lf 702645114753925252) (lf 105015911211163) (lf 12986944728738600517712) (lf 3342667)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 15638241449) (lf 105563317338136)) (node (lf 125905424130211) (lf 8707854109071898083468) (lf 2007251) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 1450033) (lf 14967070875) (lf 3473689)) (node (lf 118207768879251) (lf 103916399599773) (lf 1603340847951945764) (lf 3375457)) (node (lf 14966579355) (lf 1630279) (lf 68727060930667) (lf 123156577386536)) (node (lf 96218610196643) (lf 14698602707) (lf 1040509) (lf 138554572243056))) (node (node (lf 10805715085) (lf 132503030849705) (lf 139103053766869) (lf 3424567)) (node (lf 31337759285257) (lf 106115691405471) (lf 1612345848116068390) (lf 3457383)) (node (lf 88521357631641) (lf 99135754527527676485877768) (lf 139104127393965) (lf 1867876)) (node (lf 89464347826474012186542088) (lf 9003002017000365523092) (lf 8523735135) (lf 89464347826474012186542088))))))
set_option maxRecDepth 524288 in
private def p1565780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2345c68f0d1518e63478638872f1b741cb466b8e3619aa334c71b0cd1195638d86548ca31c6c32846a58e361a9234ec7211101188e39086228d0f1c84343464f8e42193a31ec7210c7901ee34e807a8cef1a7433b46ad8e3a1ab2315c6e90c551ac637486d48d5f1ba435846438e2a190a326c7150e25192e38a86fe8c931c5435743978d7a0e5a03dc64d00f5190e324807a8c57192c03d40678c86019a000c62b000116de303854f0b6e1672444c28f11112236213891e8a8f151c479487f88822232299c28f10fd079e29981e692470c2c305489f8baa227a364c2530d91229609e88a492430da4285491f81aa1022322c64500cd24762c2860a8c47188c000491b8b0a13f2425c08910950a16140806e84f70a1413d806e9233086c161491786660fa235bc3970b221adc3908704922b03a415643bb87720eec120491381c61072487c28f05be243a488c28f121f0874161490d838a13ba485c36908391ad635a83968e0f188434f46458e0e1912484c3b107ad241e22e82c4920b017c09f490381be1062434c2ad05560384434490183ca0aaa182c305060601ba1c5c3330715211e143884686270c44189806e89eb038c08c44ef89ea16f427748ff8ad615a43ea48fd873a125247dc3c70b6923e6064841891ef17440e384ec91eb06f410d823a8b2b086c0d441e78b7a079c2ca850c91e70a24025821491e316f444a48ef80be061c0a346a18e361a82393c1e90a1a181c15546c38e4e0ccc36183e88c6f1c6c31b48ed88a61524026839491d7134c2e448e98a3a0d841bc84070d9a1aa2368c4c10c5f18bc36848e7883610741ef84ae918f216430f46bf8d7e0e5a2a1c5dd0a86187a399c51b0e66231c26f48e589220fea424c3c906fd1fb615782ad04b22122200c5e30bc21fb21fcc3f90b7e1002471c4530a9201341c848e188de0fb246fc0d1019a189a46ec33909b9205e40b85b491b70784412485581aa0a7a0c5c18b00cd1bce42a86f28cc710d4465465d8e3a1972319c6330cc5190632080668cff1a5433f88a691b3019412148d783d20aaa46ac7f5040519c638e867091a7207c26348d184060cac3fac7f50ce1233e1e3817b07020cac466c7f50d59232e1e384c69193039c15746b98d720e5a339c6730e2a197a353c6a70d85231e377866e918b038c20d48c38672148c27348c1886205ec08148bf88e222f6217833907d522ee07182ac91730ba415548b7886600d408448b584b6167235dc1e1055518a61cb86290d7522ce03282448cc31ba433048b18fea197244bc4cb0a5e225a457c89b038e084c27684f1076e00641ac48ad8a520f1c1bf48ab81c60aba454c4cb06d214b4287488d8a6a2232453c1d705391cce28d81d703f91b3639986cc914b025c346c45d02550be603382f90c8a1c1c34648a38a7e071c10948a1811201ba44fc4cb069614b4278489d86a20e7a44dc5d5038e0d5427844a7894e0f7c20b489981c201ba44bc1bf09d909fe13f806e912b07a4287471f81760ff235ac3430d6a1c7c34f46218c421ad41cb489381c6215a448c58b093e180a447c273079616d212bc54f0b3a097412b82c2911b0da442b85c30a1d065e2c5851f0fd1064e0c98069032d057e0af845f095d222e12d825104291b1638e86c4911321fc037888782420c24162487f843221fa442c58b0b59220e42185b491031adc1cb487f860e0b0a43ec30d061e01ba43dc21b059121e605c88778922174c1ec83fa90a30bf44284865858a0b240ab886490eb09dc037487386160ab2438c30700dd0aa618382a890df112c05c811290db170c1fd486b842a067410b482d88de131a37cc82d0df121a60f2806e90cf0a5c14a800890cb09540374863837e084a430c4cb09d51996393866490bf0c4c156485d83d2084a42dc5cd0bb921662e585dc90af0da420d48558e2a1caa0efc1bd04ee077c108485383c20a44157485185fe01ba427c6f30e2a1b1a426c1e506060ac2425c24f1093055c03746678c66199a423c27d00dd21162da84e710871c3c377c7270ddd21061c98391075e0d72317c62f0dc520fe0e28210907b0da4287483b898e206e40d86c2907314f42ee4541838a150410847ff8ffe199241bc3dd013d1bc638e86f0906b1dd4419c6190f0920c639886de905f19ec336482d8e661c32415c58d0b0e20a603383970c821c8435b4827873a125a412c2ab055e0584076482386660ff2410c7fd0659207e34c86e78dd21b9a40ec44d0bb91c96392881b8e4e1b8240cc3d90835205e3fd870e902b1cc438646fd8e3a1bf2342c6330d09204e238817509811cc6399873090230aec195480f8dfa1c7439b480d82b60264075480b82de0cb2404c4cb0a1919fe38e867e900f102439b88058e3a1b42401c3d9082d1a9e393865a8c7f019c01c863f0e3e18d2323c6a70c5b019c31686469003017c03746c9834607da318c6310d911ffe39386928ffb1a4c3fdc7270e491fe639986f88fef1a4433dc7330cf51fd638e86948c4f000403386230e421902312c0010c4e18923f9c7150de51a6e319869a8fe311fc246839e8fdf1c9c36147ed80020e5c312871b0d711fae10b819d03ed19e609382c8831718fc38f86788307062c0c1806e8fd3075c27e47e783b6163427e47e581b21284204446988d2126c26047e386960fda15bc2b70e79) (ReplayFast.packedGroup 6 0x9640b283149467145c2c584fa93c70a440f682b2881b278c206435986b215e41da85fa94630f1c2624a2f8836105c0b1809501d52056301881513f128b636688050dbe1cdc2d343ab8d2a1b8c38887370656180c0b5817d0b1e16242f4882912b224fc1d584be8d071a0c515c6b1081128a624c84c491cf107420d88e70b8e059448a480785560abc17480c9100e180a513c36f08820db2512c4cb0b960e6c2b78a0192ba280427545a58dbe1bac398869b0c0616941954a23927e131250ec5cb0af62872510c32b139e16c24d8c2f50b1e09944d88602930f11b419a89871037206c1f44a0f8bce283a50fc37909f61fe43544a1d838a257250dc2f504ca0caa50cc0c90231285e1ec83f6942b162c30185e71295284e1e38563066e2214508c84309b9283e2f48828941b190434382d894171cd439d87390dde1abc32684e3070216cc0d5802904be0832504c4d10b91281e05d83fd0032045a502c47f07f524fe1e5893e9407023410b4a01804a0d624ffc175098527f64f985b293f7207c19549f9878e14a42d949f78aca16ba353c6a7118127d63f783ec902305ec40849f38df213ea063c4fb0e021ac420340c18182000c06349f18b46137a4f7c3ed080e1b3e3f786ce93db120c1cf410581aa00d408249eb82de0fb4353810293d30d5401084ee8c030aec30049e188e20f1c217817513c118060bd826f006a0f1c29481090cbe197432686950dc616cc19586010989259e20489670205279e0d285dd041e084c2248085009d27960b881028a430d8429047f7914e1fdc19549e38d621c02339c2030ce6041a4f0c4c712c616d2467c435119d277e32486e493bb0aec137894693b707040e480088feb1fd410049d98ff213fa46ac8d50659275e178816b064d2756168877293a7046408b8187018927461358569065216d44e7c64d0d2d22f621d8802909f0ce429388bd109e139a144c2530511246614a8918939b0a5c09182c48513068c111427f851209fa4e5c96509b9053609a8137029a016431e86409173073c45c46478d4a1ae21b1c4fd09f6075432383629393008c1ad49c7805a029c08449c5860a226615582ad03de22624e1c29113830a4c00440cf81a6033c31345218a42075c15a89bf89fe1c0c34288a6937b17541a584f10b7a170c1fe488d88621b444464821904217ca4ddc8150b5926e632e86e2936f19342da496b8ad625aa12dc50f0a1607c612d81f0936b0fbc353810493670ce429384dc936320542d9480b84de202a4d7c42707d920ae2da85af07960f0c41549ad86d2142c28780e904b60e742ce49ab8eee26a629a8780934f10c447049a58b7e13aa4d1c0f50541092612486b685370a6c10049a184c20bd4192433f8dde0cfc0dbc1b709c509b6136899f82ee0cb2009c013068526760d681d103f924d614e8935053d266e0bb806692eb25d40834999899e00224cbc02d036e080a0cdc203033608020eec1dd040125d64ba8200932b05ec193416d805e05b408449938afe26462b9839e931f06bc26f498d839e06ac0fe49598b6a25641e58640931707f400782009313119426043a3874a0e8c1f54013805a004c1014987878611b425f48458a5a2112315c1790c55261624f877a8c5700bc13883cb0c5525662da85af07862562311c33f0c450f9e13782bb02f60f9c19649838a6a11042ee49818a7a110442d45a7898a169c301497f8aba137a4bec5890aba16ba4bdc6e70ce925e60368069051925de2b785fa8e0f1c1c1a04975839e032415940e981d2106a4b9c6910e62180a4b8c2f505ee019a4b7c6ef0d5525b62bc856f073d25ae0da84de8e9f05ec0b7874e92d30aec137817b07ce0caa4b3c6cd0cb1259642185ae81d303a4257841692c71b9c38b4961886202a423883ec92bf09640f9495d899614ac27643e78d321b9c34a86ad0cba0aec1f348b5869e13aa454c50b116a143a422c369099622a4285825b0b3a07c42a7819d09d909a61348565078e21124adc46508da1afa4acc5890d39255e26586490c9a16d42d9855b0b0a13ac285833306be0de24aac44112a714d4463495180ce1a941b2494f8d5a1c4200ec01d028d253629a850c929712742518828929300bc0bc8108928f00d42948202928b15944614943883a106c3028942919f00d41378529119d250e2e1850a928309bc3c1493f878620a21f3c17b07cd24f643f8776916f0da428585c3082d0f9e21880350a520f1c45b838107ce131a49dc369071924e62bf839e915b00d421a88ac926b074c49a493787d6131c19983c1072924d60e888de9267172c3c249318ce21c42497c64706cd24b613585b4925714ac494c4cb09e213b41db8358924f056c04c80f0924b0b7c02f823a923f09942af882891e7165c268855890db16f443644c98c12132243ac28110e9222614781bd03c20abc15580e1060e01bc0238281041922061aa80250b0209121e9c3d3011d20de2ea84cd0b911f8e147830b05951c862ea87e28413082415546d58daa0b1238ec12106120b1a16dc28f06160b0a141c03d011d09e616d827905061c4a38dc5d509e51c5614b88368e2721440378121058d11ae2f9846b08fa178435c46dd88ba1b7437fc29505911ba62e085c707fd1b7600486d5052e0b2236ac12900111af6120856d073d1a3e16f88888b6f09742db40018d1e)) (q (ReplayFast.packedGroup 6 0x15a42b087670efe07144ae84ef0f020ccc28e836106f1020604080f7064318343c340f989320e2207bc0810f0a1e1c308877d0c1e1e0c07b8a530ef202043c3873d0642152407c877b0882260451f877f0b7a17042df86130ac21c9c3ba87810a2e03f448a82ab055a073c0f2806f00961b0c20b860b06be161428186f98df216ba361c43108de126420a8a6907221b0c37040f98e7a03dc5298779086202043c3840301fa0e2424c80f8871317943058773051e0aac15681e903ca2a242cd8555059503f61858aa881ef020455086130f0d02062ef87850102186455040818e7a15242ef87850c2e1df44998a3f0ef610ac24f85eb0ee617f41478a530c3217743bc87750c2a05ec07b846308e21d1c17185fb04ae201c035804b071202340448081028e050c04b80c3148a008c07e438985c617ec2a486150f060a3c30b877d147e1dec215838910d61e043cd877f0af625dc4b682230cf1201e17186150f06186414786170efa28fc3bd842b093e1a3c55a83890f021e6c2c5877f100e25dc0f281e104461c740374ab58516093c4804aab83d21e02544c099153128b60e78aa2945715ec1114833838e085a367c3b307ad0e3e0ba8471155503f61b7838e81f320cc07e80f90d9e2382419c42b08de03de26086df0dc21b343f7840901ee26ba3d1c3b706b91e6e24f87a30b16073c403476b8f3609ac3b54321956a1cf419088328f47162c5518a2b0dfa032439b82ad05d222421c4c5490bba07a410a83890a22026c54447a18f42186c30c87de8f431e8430a87a28d9f1b3c204432186421e0c407c6150c1e2a32190c54906421e1441a89330c1a185c18f832304d6177451f87870efa1d9c210877b038a070c0de849f0efe002451684090526032415781cf03d2203c3c0432194a61de40d585df0f0e1844309877d0eea10c42378321064609ac3b381c50efe15842f987290e5a1bc4373882d0b56137a55bc5df106920f641e8780956b0adc41a8aa11567184c558c5df0f0d095612a8222955f1584556c51709bd203e2c5880f11212aae52084c0955317943b94a9b9192217e30a878290671524419825f1536083c10b885f008a2a840f081e500de00240728293055a0c24553c5eb0ee520ce42f85df1065294e2e78a5290bf1e1c2a4825f042e01141078a9b0c262a840f2885f00dd2a8615b877490bf07844e081e11542217a552c61b0f0528ae24f858b154628ac380480f901e2a8e28b84fc9543039400442b7856e1dc254fc5cf0ef12a762a4804d042d2a6e2a4804b042d2a0e0bd82bb15052a660ad80ec889702e422583f89527045400a8118882714141b6431580d201ac28785111526186c18a4213841e021410941cd839a170429b85bd0e4e172c54641cd83d214dc2ee8413039a291454a82ab05621714148828f0a1e00243b9836b150e114c1098215111603b40e185b900d20a2c545c61315152a5629b85dd148a07a412e8a970a1e0dac54384530426085441285b915292a5e0f485370a0e2a4c54485b9042929160f48537148a14341b585c508a620920e6c4130a6e17740f48003000e0a4c15782ab02c22a5c522850d150e132c1098215039a093c1424a9783d20a4c155860701361854546c7871193177c3c2409b85260aac12e82af01362a4c2e4441383d2104c14988c8882714dc2ee8a9103d22a341098215111616e40f48a930a1e104c15782b1152b0a44147832f00120c540e1806905152a4e2e284d10556181c2ce4a9183d214dc522850d082617141574a8f838e06fc0044a8d8a6e17740f48a8908260abc15885c5051e14343b98607151717ac3c34a8983d214dc522850f0b8a134c15782ab0012058412e803d00dd2a1e1c4836a950b172c2fd44eb903612fa04ec28f099614ac2e6850f1152142c0f6854f0aaa17244ae84eb059602740128008914314dc47885dc818f0d84214849f018d054e0a988a0950700d421a81089503095412c81a894ff0f1c25f4a7d850e09f4182806f01c20ac253dc0e3087a2062097c12f0262131a53cc11b02aa045a53bc4cb0ba213aa0c0c189030201ba03ac07900ea131253ac36112dd29ce348899494e310ec2ee4a6f8b9e0f6421d83fa94db05ec1964a6b8a6e15241b646db8db612924d3c7ef134d247e31981068cbf0db4532427184e6159c48f417982f209c408385b50c9a197a313c1d303a2189a4dcc9b9020d1b5e06a842d06c2102c36b86850541250e1b4894294d305ec533c43108de1302532c3d90876173c45e8819145e058c1fd8a6388b212ba4e5c561139520be100882f05450a6e15c829a929f16d44a78380853718cc33b829b020d298605c83f894bf173c40e496f89ba25bc1bc4a5d8a7e216a4ebc5b5102e1c6423384730bc21a6c4eb4a5b8fde0fa24ebc325065a275c177817d10512966295885a8c5f18bc25f4a578942126c4144817902e17ca44ac4cb1129295628f858d0b65294e2a48a4e94a309942f08828949f11242ee4a4b8b1e162441446e98006292c52686e91049293600a80210425292e00c80250425292605a8a47817a0022522c5370a210c56303825d0629290e4e182ae948327d43704a3f888228f62a485dc947715841e388dd105a1b9c37a49fd8a3a0d842c689fc947314741b0837e946f038c462841d0b8e1824156462f8c5e101a51ac419055e) (ReplayFast.packedGroup 6 0xae615c893481ff173407f48818342279a134c52904d1007e00f8880881b10b42064929885e261a3fbc2b50fed10ce2e18a4e82e310cc0b8428b85ae0a2a389c2dd0e25224e221889281fb175407e426384c6295248dc5d10bf509b615d826c86b30ae41ac49158a322372478c0f3154122fe2e88976915f17344ae43d380be0f4a357c1a303e5138e23d89ea884b10941b085190672138c37686f50d9a1abc318840b06fa0fbc06480290142045a44bc1cf13a1225633b81fc907701044518217049a07da411ca7901e101460418050901702844114727843a0b22380c0d50856279236bc3c70a3a0de236ac029129d0e06458810286b3075c36b42558ad2246a114c83b0eed017634a832a802f0aec405400380ba000c0128017045e08a411882c5011e0efc09d812a825304a414b800700060e7436a825505910c8e34685fa856f0bec14782aa820326ec30140b5816a002207fc4cb0a1622a41cd854f1401026e182891500dd0206522808106e20adc2d080f30eb2225407f85150a3a148c40387810efe07a426587270b9a22bc04d8a8f125103fe07f85df126503fe1ac877f01fe162c08084fd039e03cc15b8081148a1d6444a83c7086a0dc425885fd143e1de42ef833914261e1445f86190eea05ec2f58773051e0c7c155816105d201bc30180710bce252c13285b30e1e28a4377855b11b9040607f858b06b21dfc07982b7010229143ac8895078e10d41b884b10bfa1c043fc86af0dce1c3444285b30ac215742b189330f0a287c3bc8339070200c4080861914621dd4132894a863f0a3c0f28307055503fe1ac877f01e60adc0408a450eb222541e384350f0214dc39388070b0a1de42ef80ff0dc61c4439b85b30b5a20d4132831f04e60c8c2ae85631296169a44ac3710b421dec1b580c70f0214dc0f488f10a22143c04d85c510490d66522875901020dc415b853f06b21dec1b580c7112a1e021acc2b7148a1d6429f85cd01020f1c21a83710b42201c3bc85df0bd620d43c2877302f6278444b87810b1628a42d9825f04d61d9c0e282e109de0d6400c821694531c3c38b87ef0dce2584263874708c629d24f0c17b078e10d42ad85f512da15ec1ef876704d627842da87470e2e049c3738a2908c129d617185fa912f297429f85cd03d22a442658897115e026c0044a718dea1b9c5184a4f87ee0fec0118095001126de2ad89b6810302043ac8a4585762ada51dc5cf149d28b62e38416810303cc0408776943f201c1ec843b0a7e14dc1b68a0b917a03a41cc8459139329bc4e483f6856f03cc15b8ab6917f1ce4505864b145920ee3bd80c78a3a162c063417182e211c441d80a9117d03fe19c83c70a461ab4362838101fe0fba4f9c4d303c614324e8c51909fd140e003850292371fec2f948db8c2a1e1407b8ab0900f173c538472783d22a4428685bd0bb90f261e4817d098d1c961e484c48e2b0ce427146f3893e101a0b0c2af02c20aaa223c4470ef91ba635886f4881b0d8406a840d09f5104621a83c708a90e264f985ac851711dc0ba828a81ef03dc39e420982461c5207ec89b06aa201c26680fb891e12041cf40f78c2618443be80810eee03dc29f860d0f0a1dfc29b87810c1e1e0c1c4877901fa10d41e38561082202f40018aa10bb6175c28a877501f60b344ea82d506160a3c162876712220824093868f0386017c1cf8353004d03ee2b086e90b8e0f643bd882506c2073c27f83150e0203ec3578a388dd30ff41fd833308c6137437985f288231dd43a382d708a903f630986110efa02043bb80f70a7e18343c2877f0a6e1e04307878307121de455085db0bae104414983dd0d86025407e82ac8d870ff41fd83b506b5104630686130f0a03dc29b808106da1ddc308877d0f0214fc3bf8aa10c1e002414881e10d76209430488bd08221de222ac17108ee0a2e26387250be5084e107821305150c460f28311055503de308860f0c260204550877d01ee16f42e085cf0b9a24cc39387790efe1e043bb84118f060e262188517147605ec3ba40f78c2603dc3ba431589fe1c04358840a81f3083c00b821481ef177421086130c221df4550860f0c1a02040bd87770f0a1e0c1e380f708761de441686df0ff217943b9830b051e0aac15681cf03d210443c089230a3a246a07bc6130c221df404087770c1e1e0c1e3860d0f0a05ec2ee842115420dac3bd845501f20c2c18989d500e203dc231847708e61d1c1c483dd016a0ffc19986c30f0207a418a46c3878e14741b08a1f06f2161c2c686ad14ae1b8c518438985d22a543c0851d13a21d9c1c480090a070a4446d4389850200f40e1821681f318343c28613154203e416689d505ae0a3c1628747055a048c54c40f98c262a8435d80810eee18343c2860f0f0618443be83c70ef60e242ee845502f6108407b846308ee1d1c281877f0a461b0c00486e9039e07a43c0836109fe1c0437380f914611b0e14983dd016a0aac1ff81e9066629d43c045038d860d544e182ab03d21e0428e85028d871aec403800905261b0c15646bb85221aea403c89b017a170c1ff46c387ba02541ff450386c20ccc1aa837913861aa415686cd0192102a1c4c5dd0842156c2b485610ece1dfc0e2895d09da13bc3c085c5066614741b082ab06f2073c4ec86a881ef0f1c26386e10dc61fec35685f30ab6))) (q (q (ReplayFast.packedGroup 6 0x14321eac4e9000a27841ea89930f09050e1dc814287ab0f543c2425184a216721eac21b04720b7c12082790f061dd416f8a8505be086c11c824104f2090c0de82950586093c146808d010a0b240ae82e903420674027800513c21e24003848b09260d741cf85590b96181c18b859f0b920f8c455838707aa1d043d587b50f9625a43b043d58eb20f4e39e87770ef21df419c88ce870f110449d423985be08e448c433183c61652101c87511e904f6120823b0ab606ac26f404f85be0a5410d804f0892287c16485c305860fd40ce82390e7e05741f98241040604f42748a53000a27843c4855b03560cc41c3887d0616061c3ce42038a6a16dc286413d827a00a410d829505be013c161823907ea06ac529800513c21e2417484e911b20e1c43e83010616184402487590f061dd45508202870f173c1ea8a8c85f7177c3e3420384de080c33886950e8504f616f804f0892287c14a821b058608e409e873f059205741f982410ab60fd40ce81ab0b86294c00289e10f1213a42e783d50f320f041d9839f0a9e0e1c1c885130a2a112c1e982fb05d2249c437848706021d643c18aa10eea09bc3be85b5139e014a243c7870bbe1f443ef87c70fba127c2c581008897156c42886cf0d1e121c225879d8eea2a843cf4387870e14341b743f38892212c12783f28f330e541c6853506dd0fd616f804f0892287c2e1829504360b0c11c82c902ba1cfc11d8a8110960fce0378085011a28ec29a836f071a04f61fa83f3028d013e02785cf07aa04f23c4c1c103be090a09ec6111519013e39f85cf07aa0a5410d800513c20b7c02780b9089a04f42e182c3059208e40ae84e90f121e64120823b03be067417d89270f3a21f40c381148f3f04143bf87710eb21ccc3c0479d889a173c1ac854b0bb90bee16d82fb0c3d1e660ae884b049e01bc042811a8f1308e410d82df11ea2224140887d100113a614a821b05be0b0c164815d047200144f0827b0d79013e16f804f12310fc61798770820b25043ac404f8436013c13c877505be08e410d8105048606ac02783f102ba09ec127806f050209e412f82e90b9e0f5430f830b154213a43a1c0530ef913a634a867103031cf43c18777128e1d62082c04f07e2057413d821b04f2173c1ea82df020a0b6c30f4105800a27840ef855b009e0fc40ae827b049e01bc140821b04f2097c174873f0302028408284e90ef904163cf81050f391cfe1ec843b143d13a655080530d2a1a5c32e864d0e7e1ddc1e384e90b691cfe3b2874315061eb2082c78315421ddc21483c709d216d438c869b0c661d64029873f020a1e22029c053065513a62d08a130a461d821f8c21b05be1bfa0efc571145106062ad821b009e09e4425825f0472173c14a800513c20b7c0a3813f08c6123c0ae839f04f613542e483d907e2177428a877b0efa1e0c3bb8429078e16d438b86e7098e1dd4029c17b0e79013e11c82e90b9e0a5410d800513c20b7c027851503be014c120823b0d7a156c274819d0342152c3cc839f091e0edc49283b300d6023c0b38181059217241ac813907b20c2c1fc8aa106d6144c2c289870f7e1f143d3875d0f3a0f1c52249878842059c3ac87830eee1df41e385ad0e3218cc522873f0f1203544c34a4584de2882492c87d06b3172412b83588f870dac28947998a9e17241acc51307b20daa11cc21b000a278416f829500ca017c1cf885110fa135437f815d0d1e0c5c540825d047215620efc21b000a278416f8295037a23d44928065073e135437f8a810f31013e10d800505be0d640de8925009e077c37f879982ba01ba1acc5cf07aa086c00289e105be0d6416d871d05f60c1c037805f0d7a187a1acc5cf06b20f5600289e105be12444c985fa86b3201c1b5800500a6086c16f8a4507aa187c43e805f124a09040d5819d038206842ad850f0eb22a841ac87c50f1e1f043e18a4f0f390d663c08aa106b21eac3c587ad0f32293e137873286b31dc41ac873c87ab0b7c198885100be023c12083b307a9291610d800513c20b7c30d860f0d7a01941cf84d50dfe15b40ae855904ba0c5a35ec2410aee1af2514c57d073d287e2e7800513c20a5409e8a01073e13542e44801849e200246cc8d9143e1f4c28f87d4943f146c29287da91b31d843b285170ec5200613c8316827b173c10d800513c20b7c14a8a1f027a07042678a8111b20d441cf85710dfe090c0ae880091b3133c0e083f709e6123c2b8839e827b173c10d800505be1b0c46c83f7027a1bfa46cc21b05be0a54002835b076e23640d085c8943f0b7c48c4a139426149429487aa94271f5429387ac94030d1424783f693d70d3405e83fc93cf1114229836a93cb1e1c47ec6110ef92126019884887370e6c47e48278736209a4f0c2df024e219c43d455588921c8229cc0a507d909f60f185390352083c286827d0aaa16724e8c301058525962c5896484d30ce413449bf80c609124ddc2190475269609382c49207154c161465787c2240a322c6450cae036a4c3c035020d25de0eb851b137d165614a84d3037a16524aec08304211a1634286f6929f049c230494b8b8626923cdc4230f3505e6017817889c702a42714881800a2202134c1b504d1007e1a9801e8c0310d430048cf8576233a219c5bd086524ae2e6892a8757127c1d5493584e629420bcc3cb02f1) (ReplayFast.packedGroup 6 0x133c2e4435186a215f427740bd891e02f227fc28f10e513a60a781068993132c0e284f0892b2a24162448b84d629b2243c9310401116e14b800887ef0d2c4a5855486b70b9424885fb077a0fdc2bf835a871f0f641c7444b852a23aa219c15f08310d4e01f8349079e0e5205ec0bd06a60fe2207c907073d0fce488839e87a712443f8821d0e890ef61fb802307f50eee3f984dc874b132c45f88a8810f021c0468214873714dc2ee438f88721c82198c5350882260c2de85bf13590c861ef894e860313041d284c485ff195406d42fd851e0aba16ec4d30b860da421c8857100603a422c8432850f14dc40e427d893e1a0a13dc915108616b2110c221065509e61b086d684a305f4139832c849f159c2f9424d80c60512120c26f064908e624f838e8443273c2d9421f8ac61afa109c1cf0fe9074e1338a6c837f05f431641a9838626fa0d0c0910541030e0148a5d0842041c06482ac80fb1e1403e86190ee901f63c2807d037e17f418c82e30b960a542d080c30bf6124c0d484d5044215640d082c28187185c06141a184ba167a061c5a10632030c0d4856f052a172c26a85c9073a156c04281d2818702142e582e3052a0e6424986170bf6156c2bc83bd076e0ecc0e985c9034a06840d382c30592048406183f70bb6113444040c38632084c00280070a9223b40618147032a212c4ae41d3800e074c5298a3f07c5074e0e983d904271dfc18c87810a2e162c109826b0ed61da448a86f10e221db41e388848427145c2d7870f0dde1de448a877683db148c1e3888283a71e04114877c835302142e582e3052a0e7c0938483059217ec0d1821f0352160a0dfc3210f0906a60df853f0425062626982950b96172430682e3052a062203ec5a100fa134c0f185370a1e143414a80070f0a0b8c2e588590b92279c207860d104a062612b81a880fb078c26985370a1a001400382dd0c32074c2e7823906020bfc42882fd108e06242ce861d10d60e6c023807d03d908e616e81e309a614dc28682950586067c110861304a2083a0e9c4d303c614dc28782950c2617740e9840f0b91074e26981e30a1e143414a836b150e09f4435888b033e0a1c38941a989a60a542fd845b09260e7c11086ff0ab216641618121062d04f629a8920810b02141988759010a0eec0d483d303a615dc3c1813d0ee908d61fa87588437053c081420392ca2ab20f6c0c3028d021616f821b010a0b6c11a41bd8ac21dfa042c3d505be086c14a824d03520b7c10d8239010a07b4120884b049e06f410182430242050a127c0850eb1090647a875883db021416f821b04720b1c0908494810b02142748782810b0f5455882df000a278410d82390f1207b43c0829507aa0fcc3bf877103ae013c3bc81a90356090c1d983b90f46156c0fc85a1047625e413783f511b2001c16182c905d2212c43e8147010a028406184870efa11bc245877708a60e341af84ff0e061bec3fc869b13ea1c3419584bd0b6907b61fa82df000a278410d82390f120f543ba826f089506a61ea82df000a278410d82390f120e7c48c84d50dfe04840d48243048215640d5825f04f209ec12784c903da167c16d83f50f06112e3bf87810ee2158439941ed8352086c16f86ff024207b422544c984360b7c37f812104721256101875887e70b7c0d5823b04f21dd20d4c1a907761dd2126c9d1156106a600289e1073e15b43c182df0472086c37f8121040606a43ac41f58cf60a8a0d4c3d5000a27841cf82df0472086c37f81210406246426a8295049a12540d48a8107e607d224ac2df0472086c00289e1073e1bfc09082030f1215b412683d50632156c0d58ab105b60fd43cf424d800a27841cf856d027b093414a821b05be0b0c43e823907a600144f083d5027a08ec027808d010a1e2400287a309ee001c245877713560e1c1ca83e30bb223aa245c7790ac209bc29286110efa0f1c2da870f0dde26ca243c005000e22940618451099109361e983bb0662134c11c821b05be0a54243813d047606a4126828c890f0b7c0f683bb00d601a418b891887a70b7c00289e1043608e43c4877e83a708e410d82df048606740e9413d833a0eec09e41ed85be086c38e83d304f60a5426981ed03520eec198800513c208e43c4877f0f0604f43ac43d385be00144f0821b04721e2435e804f04360b7c120829509a607b40d481ab06621dfc3c184870eb10eee16f821b052a274411acab107a904f60d081d3046a156c1dd85350a1a086c16f8585047214943ba826f0b5e1c3c377813c877708e402783d505be00144f0821b03a608d42ad85ed052a001c55882c305d20c3443e83bb0916030c0a3818307a61dd2245c1ab030e051c05086110eee1df43bc846f109d0eee1dd86110929121e2ad821b05be0a5416d82b7090e14943ba8779020a1ddc46186f70de219dc38889dd0b5e1cf42c288ab0f85121e14a853504ae14320e9c2df04360f540e983f385b62ac20e9c21b04720b7c12083f303a61e0a225c21b04720b7c120800513c20e7c48c88f31001074e29283d50ac2086c11c82df048209e41fa825f09ee00144f081ab052a1dc422585fd11e60b0c1cf82e90742178c2f084df0d3a1bb437887050cf61c4414e85af03a6164a225c21b04720b7c1208279037a0fcc4bc880112310fd63ba82b50ee10fce0d085310b72)) (q (ReplayFast.packedGroup 6 0x127c15785210dbe1bac37085e70bd21cc434d87ef0c060cac12483e8836f177c3aa417387ea279c229844508421d1c1f8855902ea17fc3d887a5093e14843db825b0f6a149c32886910d261a6433d86cd0dde1b9c3f286f302e613141948373036d19460ba832b04de18543dc45ff8b761a643738985102516ee0ba832b0c2a04122acc1750f1a1e3c3c58471093e130436f86eb0dc2179c2f486cd0e621a6c3f786f30c060cac1f48361049309bc19a8248837f05ac0df443d889a1df43ac80890eea10f4464425b8a56096a21ec77113ce114c222843d09a30b8c553443d8bda0bcc3bd849f0eee1484390878081ff185407f4161852e037c0b04413852e05821ddc157062d07c60938724833b143c285819d03e10d761dd86c684b7132c12d850f000a067449540ad8ca202b2194c29d053e035c313425d8cf6229a0b0c3e10e25044e361802507f902263c387750e7e044c0b080890ef9058612e81608113044c39f878106521de40448041008e01341b687770fba10bc21e86d08653173c52f8a5306521514114408982261cfc52e808906de0d742a488e3118e21041c980250b762a721aec7790ef6108c52e877f0f021ddc11486d1084a151420981ab01c217fa044ca5d01c61f7408c8a6b06da17742e085bf0fda10640348089011612bc10b88ed073200941ae443d8e7e044c21e80e100de0c7c553443d90a616dc08a89c10fd909fe2a2827e8827045c42985b68653038c3e583d910a602cc21e43078a5e2a3c42e427f84fe085217ec0b911c908a611487808227044c3be42af8846204a089c77511921d6439f841302261854157877b020a127c55386150f0613dc52f89ab078e044c3bd842914b21dfc28a82fd0e8e05d451886e50c9a15e42da85850ab615943b382e1150a11fc246839f09a2156217ec2e3051e297c29a86150b9e02e424885b9110e0fec4368a850f3e0f6c1db8359054e240c1cf42af954e297c30a8781045214f43bf87830b1604143bd8515051e0bf43a38175055e0c1c348870d065216bc17485650d5e0c261708766860f162c3fc8731154622e444842af8c2a1e0411482fd0e8e0a3c52f853d0efe1e0c2c581050ef614542e782cd05a61abc3b382e9060e0c2444885950e72192c3268aa30b5e16cc0e7855b07820abc2fd879901ba1a341a6887b00110bf614780b905c6221c2be88710d5d06963a88753018e1d22089c5cf01c60f642828113140e02cc0d282fc882723243ac873f0b96177430a879d09ee296429a877913561e0c3bf8339085e09a41e3876708261dec24f84eb08e21d1c172871d154d104e07187dd08261eb4157479d8b9618542ee87810ef21e0c3ce877b045214f43bf87ad0f351e763ce8aa68fbb038c473474b8ba60f94504874b07f51f2e07188e7070a045c3e5836c85fb038c1ec89c3146a0ab20d2c28f01c60f6417e8009034a1f0a3e8c51b12d51e7614780e311ce1e7417e82ad06da001c00281eb061201bc2ca89d28f97010c4e1479f851e045c08a879f010601ba1c2c0e3022e045404187ec82b3174c24882e50bf5044e071881907b20db420c83fb07fa11641c284af02b2044a3e1c5d30b911d2e3f8874a83e70a3c0f947ad851e2a9a3d5c49d13111e8e2e884f08da31dec3bb87790e8e127c3684655818e1ee2114c2290f050b3e16787468bff09fc10b417f82fe195227ec5ff09f91b461b0817508e21b44379473f8efa1cfc3c38781088a114c1148a9a8f3b0a3c17e895f05591abe14782c30556094e12986ae8ab308742ac41f38f3a07ca3cfc3070562094c161457582462414037453b8aea14ec276479d8566068c1614725890605020f9c2b30586094c0f9417382e61c923c4c1af0c491db63c282d50ecd1dae0b584c08ed327543c247438bbe1eea3a0c81b11951cfe39f81e783d2279c29b81e68e7f1084222845313ce113439f877d0eea1e1c3bd87790e8e127c0ba847109821b7c37586cd0d3610242f580c90ee60a3c15682e90bbe1e143908615059a0414194473f889a279c229873f0efa1e1c3ac87770ef2177c3c282e50c2a1d9c3c180ff04d21dfa39fc7870efa11344f384530eea1dec24f85df0e431de43bb875908421e1430a81050f0603fc1e385290efe0ce42758463150a156c50885b48e3f0ce452d40ff8a5603fa38ec28f010a1a3c2db805f030e23bc09f84830926048c1f18a09073d16de05885b685530f6c4a741ef83de0aa2219c29307c2039c219809e8e27048c04f443d81c610f450380088e0b15fc1224703816e00ec0c381128df7175437d435b8ba60d6a2bbc1e90aee290a37fc1e905611bee1aa871e8daf07a453e46bd83d229f410a4415882a182a341c4a90c1506160c6818500dd19560c3806e8c0b181420b45b9892229822dbc0b7001116b648e85b08b3f0c4c434459d83c2218a2ccc313113115f6024857c8b2b0124037457d830e046a2bcc26f13f115de02081e905620abc07c8a4d109604422a3c0411526045c4258021041909760f4839b0b8222aa0f3c50f0a22171415782ab01ba097454b416183d214dc1cd88a1118e17040f3836b02c2151c037450581c6173c40383d914f6281c28289c311550d6e1ec835a8adb124c54240f983d203e44e1454f824e0e7a298c2e3058910e61ec84391401144e1f085c8886f10dc44e8a168a1b) (ReplayFast.packedGroup 6 0x74650d832b141e128c2d341a583ee08420b9c4930afe17ea0b1c12701e2051402f8233032a055c16340ff8b9a14f427784ed069e266200ec01d0f0d0236002808c816f162c3fc84fa803b00743be408d8a7e20ea044c4cd0ade23da043c5d307b6281200ec087011a00740448a530b9e0a1c114854514bd022607f8806810f023400e80890ba611341438615016e0404043822882b306943a64087889a01342a488e307260d140434101816e174c1ec8a3f117a206452e8163095e0e6423f89c881ff151430f408d811a232205ec085001102360468778816f29ac42c408d816e1dd2043c3d700d602343f58086816f172c00e8173087a0bcc00e80b701fe185405e81010ef61e0c0ac8780820318540ba84710b96040205bc0b709a21d1a0cbc5230aca0f1c49640b78b96007405b8173884610bc0aec77b147e1dda05bc43d05e6172c00e80b702ea11c407f8615017a1e0c3c081010ef605664488831055d04063c18a3f14ba1ddc3bf88cb0672206a07fc471025a111422989e70da21dec3bb8781055e03fc370871f0efd02de21e82f3003a02240808615017a1e043a38783016e0dbc3bd8229093e2244026854911c61cec1c986b1075e0f5c2048187143102de30a87830b16172c51f85dd14ba1ddc28a877f078e09ec2b28767016e2a9a05ec537118d02de2e580bd0bda0f5400481c3016d0406179844508a6279c3bd849f0eee172c30a878304520f1c07f877f12520ce429184eb1362118c23285fb0ab604042c486bf037e29c426e413b89461daa078c2e303e1035e2b2826b03da251205ec3e101be1774535841a816f0b9452e85cb008202dc0318a790236045c013818701e201bc51f82770e0a0d5a059c2771375015e15a82f300ad007600e877c80af04ec0cb404f8b9e29bc1fe834b06da22f420d816314c500763ba801d119100ae02782df0b8e0f6c1ee8009058602f410e839e803b1d6404483f5016600740b98089154e1dec3b8849f05e605641d587470d221a5c34c81750cf61cc4373860310be0a7414f85e70bd2163c13781d101ae036449f84c308ea292c35c862500ae00aa0acc7710b9e0bf42dc849105c605642e185c707b618542fd878312da095c1db81970b061e0448185530592057418b8259129a0d6212ec2e10b8e0f6c1ee819d07a6087449c85fa833b0b0c0ce82c883970edc2c1415985fa05641ed8992816702241fa801d02e621e41ec85cf01121dc43a382f302ea0eac34886990cf60974373878110be072c3bb83c706e629bc1de80b300120d8c553437387b2118c23f848d09860e7c24c837314110eae2dd874686c7134c194c2950f8509a60ba82d7064d093649f85910d6e1c2c1e2862c8397093442b401d8eea00743ac40658c0617a4525401d82e6007421e88c90ef2019424f8499056a05d4238861503960bcc3c0877b10be041419586910d320ca43738777049310bc46541cb856a0bcc09d878280cb1de430a81cb0f060ad4179817504de0cac34886990cf61b9c157829f053a03240e780650ef5072e0cb8782833b0574095418984de10bc4fc8963119505862c5826f093e128c19582210d220f1c1e587f906c504fe137858b12e60caa09dc1cb114d00763a388c90ef2007455341298f021ddc2958128803b007424f84990b9610f415a82f302e6022430a877b0f0604140c4877f027619f433d81cb0d221484195842f096a1c7a09dc6150f061dfc3bd8161020a172c15a82f306e604fc29082690ece02140048063049a02dc19c83c7085e1494171841d0e060d7c09d8379028e1aac231871e8313127c3bd8615020a1e0c24c85cb056a0bcc0c486810cf61a4419584b70972072c3c0852b033a04a43bb41cb8d02192c0eb851f09f9062617185cb056a0bcc1b9813f0f02132c295819d0b9228941ef839f12da15b209fc2b505e6229a09dc2e302ce2194195813b0d2e26dc2fd41298a52255a00ec01d154d01963c0806510fe10bc3bb4065880609bc3c0813f127900762f6843d056a0bcc0b98089057a18543c18105032e1e041dd877b084600743bf8525075619c440286f10fca102437980d702521ddc1b286a30d0e06243b382d9010a019419280090d321b9c12441898a4a06d42b2899d0c46139a094c2b505e606dc1e38339102a24a40be84eb08ca292a00ec2e30c2a132c12d801d031201940038129039625b4457418985c618542e581890011007629584cb016e0d3c0218a770f321e8c2fa86cf0116007212dc36b04b50eee2e5840304de065c1dd85218f02260c3bb43bb885e04fa0cbc2f30b16180c39c864b032d04fe15a82f30a5206dc1e3881502d605f44d8858b0b1224bc31683c712b629fc37186ad06f20cd4507406585c602c414b8123139a0b2410e8219077604fc0a0806513d9068e14b81230e4e0e7a0c4c295031217244a683e3034619e2124c2e30b96148423185fb049215fc2b9854e8a43010c05b84c102ce046a21ec0890ee10abe24f82ae805700ac3214025908200941c843298cf60ca21b9c5c711f20a7a01bc201131600da194c90b049b032414f4249816e09320cec3690a5a132c422819d0a750586058816082e711340b941b784de27ec51841738efa1dd43ac843d08420224222845302e606dc19482f3056a0922194c5df0f2d09262ac874302ea11c42ef87c70f5e)))) (q (q (q (ReplayFast.packedGroup 6 0x14944be888f12b6019400080a5019604ea02cc1f9025a02a423880d70755004e040873d05d20bb417987730ee20a3c00982ad0c2a03243c18059059a0b8c17087470ece02a424588b11181016617987710eb218543c182ed0ee60a3c17482ab03d21e042c582ad0d760c7c17b82f50e7a05ec16282c302b62a24037840300e205744b8862d078e14743348059044a09ac11185b30a9a1c5c4ad86e7049101663ac86150f060f1c35d828f055a0b1404c800900161d9c0dd820f02e21d1a009c2ed0ee60bdc17a82f3086205ec00982cd05c60b843a38767015211c40c081b304ce06b406989490206024c067864480270bcc3b882ed0ee60a3c174843102f617f416282c3023a057c0098267036a1dfc30a878300b21d1c4e6812712da09645428463025101660bd80a908e2034a009c2e905da1dcc1798771051e0b1408e81f905ee0bd4218817b0ece083c48c86150e8e1e0c08280a908e2180402c86eb0dc21b942f486330cce19dc3f7864d005a2524084813307d625c40fd821107521a840094059815218043bb847105e61dc417b82f5086205ec3d582af03e2131c3bd83cb127e11044b8864104721a8431e800900b2002c365871907d60d0c292897c831305ec4ca8227065504a63bb8249078e0624372858b02510206040873c80f317f418c83e500f22322016c0ab0059020604082bb0f06236c3ac423987c2039c20c416d8cda19bc33d833f057104ee1c0832a80bb197402e413584e60f2c469832a8257290409d40d78d261fbc21883ec81a70b4c19687ff026901663198667138e016409940c18bd6179c2f482d90d161afa03cc257003a1df40608079059a004417482f305da1dc43b9828f05c60b8430a82ad0e8e1d9c3c180c9015209ac04088c1116229b2008c2cd0b961d640bd84d10e8e00443c1808102da207c193401188e202a40bd84310b42236c19386930d2a1a6433287ef0cba1b9c09b801107d501e62e580c10eb21df412b801d0c2a1e0c06982e905e60bb43b88773051e0b0c156831f0d760b140ad809902be2a24201815d078e01e43a3812b0d1a05c41ce8a8514561dfa03cc5cb0806057410780790ece035c3bf40d38efa095c06087590c2a1e0c2e580d30e8e07460b686e10fde25820b6c47102f610c415788cb02b9034e3be825701821d6430a8783010205ec11c846308da034c36f86eb0dc21cc434d86ef0656286c1358273141e1d9c251823d0b4a180c4f8877e81a71df412b80c10eb2185411c846508da118c096816d0eee09b43bf8aa70efa1e0c04085cb02f610c42f682bd150a156c0e886910d261b3439886ef155a28fc3bd849f0812131430180d30bce163c12641d182f6265419581d104d609cc39a82d901121bbc34484a30c5213142d5897e84db1d642a4877d0f0602040bd8431047a01f43b3826b06561a4436687310c06162c3c0827b074905b63be825701821d6430a823908c61e0c2e5817b086228c424c849f0ef601f43bf80d70ece2a9c542816d02e6264203ec77d093e1dec24c87830eb22a9c03cc53f0b9617b403e816d00f108e60968783010205ec2f682390dbe1bac37087310d361bbc195826b04e61d9c55382bd0112128c30185a50b16168c3c084df143a1dfa11cc5cb02f610c426088cb0407127c0ae408982f626541958a1b04d6283203cc96d0bf6124c1cf84cd0112002414b85128023004403c41d1865609cc0e8416d89060c82060c2570efa05ec21881f9057603041668615020a0cb434986950d32199432e86e7154e0b8c3a380a908e205b415788c102c204d409d82f312e2024c17f418181520aec32d865d0cca1fbc34a813707d60cb419389a104da00441d48267029905e640487808183172c12b82bb03f21df40bd8431003a05e40608747015211c430a81050f0606040b082e905e60bb43b8877304ea1dfc11c85250ef611042198955051e0b143c081f30406056c2ad832284eb1df40bd81f9057611c40c08105015210c413a82390ef509d629e878303f21df4218844112aa1e040f9851f019219cc08180290cb619743f786e3126d05860b0877c82f3095c15d877d086218543c1827508c611b417282e905e60bb417b82f50ee21dcc1078a85051e156c48185310586049c144896d05661dfc064852502f2283a172c4630f0607e408282bb02f610c440889690d221a543bb86cd0e6219c409f8781135609ec1d2877f0a4a07f40e785110b0a0884259860284f70d7c1b486f30ef509d600e877d04ae05ec0fc82bb0c2a06043c181050b96058417482f305da1dc43b9828f139a14c410782c3024e1d9c12c877f0a4a1594101878112aa0a3c1f18a891412278c0f7822284b3172c29e896d0bf603fc249819f073e00242ab88b483031e0c0828777030225ec12441618f0607e408282bb02f610c440889690d261a643bb87ef0dce131c26083c1093e05843bd8781135611041b4838b07d1095e00e873c80f310c41f584c7021201e41d18377079a00e431c86c0847b15ec48d41958072179c3108634805b00b4084413f82c204fa078c12701e2051402f819482c3147c0b042338d420d0210fc573043a08f2108c62d042225644be821e8423148c292863e841f172c0b9828f0a62049c1f9418b831609d20f8c46d0786131a0f6c53703d2083a032ca4b141e019413284b31441) (ReplayFast.packedGroup 6 0x1bbc32e864d0dce271c23483010c2a1e0c292856512fa1c1c270416982c6007209dc02d0ef904c62fe802d013a05dc2e784490632150a080c74705be1d9a073c2f301aa068a04fc267036a234204ec8c90bfa027c0bb8101013e0274464801d005a18540c080e70eee1e0c0e680810ef61df40bd849f14621b7c044877081cf08a43be408181e602043be409f8eb204c404f809d1192007407985fd02ee10ec30b813b01ce0d7c3bb86150f06066c3be413b887604ea0a3ca5906d904c63ac88c90c2a007404f809d119200b43c181310eee10ec0a38877014218043be41478e9e0aec137832b0d321b9c3be8435033628c41af81b28263284c0988783006a0aec007826f0f6a1ecc408817b086a0f1c467869711a206dc110833709b61934251849d111e292a098c00f0f49027e04e88c9003a185430b81810eee1e0c3ac81630ef61df424f817b036d027600e88c905da1dcc04f80f30bfa02740bb843b0262185c09dca590cbd04c61ec843b051e1f0c265836d03ba121409d409d803a23241768773013e0bcc17487710c2e1df430a836b0bfa0274114409f8bfa027c09881770203185c0804131813e0bcc1748771051e185446b822902d1027e3bb813103ce0bd417982e90b9605dc21d86170c2a051c04f83d9087617f43b887590efa03a43c187470312284c1e3860106be04bc0d886e2813f05dc1ec809e828f0f64248835b05c602d42fd8a17065213540e5409f8ee21d643bf81ad051e00d4293876706121f0c48c81470c2a244426b87470f06041427b80170d2a1974338809f0c2e03a2098c1ef03ce0bcc174831b063a1ddc00780f3059a1dc43ac877f0ef61de414781e9006a149c2168615058a1d1c3c18a890566073c10086750cc21b9c0848131119605a20fdc2d30ee21de40f4874683df079c17982e903de07ec3bb41e98b96051c0f441fb81e61dc43ac877f0ece0c2414780350a4e051c30a82c50e8e1e0c0828a89002e084c15941ef8eee079c0d6c16902f61d643bf8527006a06b20f4c28f09220b8c29885fb05862a2448182890565079e079808102d106b60da81ac81d31ddc21a877c81cf0f642e68819117a03a40738459077a00244e1850c83bb0f6414785cd06da013c40c88bd01d2025422c83bd133217220c0c1810f52060421587a683a30a542e4413b87b2129c41b813a838f0c6447841bb917a1dea0d9c499117902d605a83fa836310d401a865d0d5a2a0c405837c80bb017408341ad84ce23520d1c27d10a9066e13788ad119a20420cac4c513be0dfa05ac3bd016906262e7843b07b2282a0c0c435085a1efa05dc35501760fe200ec73d063217f4016801c82ef003c3bc4173891e04ae240812a82e3013402086c282db07343c041698c2e1df20b1c2bb0eb1030629188dc813f0a6415d8975013e19ac060416181ce104a0afc1e70735000e1cc800281af14f406b40d38a7a034a09ac17d026902360e3808c800701a400140d785be035a069c2df01a501e616f8078820310ec080415b85be15d20a4c52f0aed051e171820e827f146c3f4413b8baa10da099c4450a0901661498058825b0a3c443412b85be068a094c53d07ed047e29784c8823b0a3c0f740ff8b9e0a1a078c5d112da17ea072c17704e60caa06bc1df01a713bc07f83470345032e0b481770c4e20bc13080cb0f120302065c62702da07fa060c1691335027e0cd81dc81330c94049c691011319ec42a407d812e002203cc085028e05040318123001101d6122824304320a32032c0850b6d00de31b803680b3039408f809e80730f04476403184d627da016c6171191003e2ef800f0c2e1e12009c0970595003e007877c80230edc013400f863217f400e80810e7a10c40bd85df0f0a01e44998013005a1d6400886150f0602240c486910d2a1a64398865d0dce1eac0f8809908c601f402c8109001e00e4018820300e900e603285e7094618845188635007101f62ad85fa80b30c642fe801d0e7a02ac052817b086202042ef893300f21e14009802d0eb2004430a87830112062434c86e701321a5c326826b00b21d1c04983cb0b6213142c4807d12b61dfc0d8800081270c642fe801d0e7a02ac052817b086202042ef893300f21e14009802d0eb2004430a87830112062434886990dce026423181f10f561cc402c874700ca179c251895b146200043bb81b104da1dfa044caa7012617f418c876700f2007439e80810bbe24cc3c28013005a004430a878300b210c40bd82bd0112118c232846d150a08f42ad877f01821a4c34a86970fde1974326810907de003c19c84d9111e0652060c0c113290226218817b0256035c09a808881271d9c0508aa70bfa0c6403c801d0e7a177c4998785002600b400886150f0601643a381730126118c542857302c60e7a049c5df0bfa0c643c28079003a1cf40408933002600b43ac80110c2a1e0c02c874702e610c40bd81ab026a024c34c86e701331304124820281270af43a380810e7a05ec3c283190656022412f8149043e0e7c24180f080b307443ac402d863217f400e80790bbe1e14499801301021cf402c874709a217f418c85df0f0a007439e808100f224cc00981f9086205ec30a8783020a25a409f88110eee1e044d586910d2a1a5c0b086cd0e621974326846308ca11b413d802d150a0e942ad877f035e)) (q (ReplayFast.packedGroup 6 0x4203dc3cb098d01d628b882a80c3135c2e4400d801a013e3068784801b00140068786805f03cc03a400d8bca18443be800d084e100c01782e901e61dcc147860f009e0b341628a890559013e3c1846f02f6013c0b181050eb229b441083e70d26159c2b0855f134e296c2f180ab0d69013e14780f301ee0ab40648a8909c60b14080826b0ad22082018c06110ea06a41d98282801b03cc03a85e50c221dec30787830efa11bc218817b005e17b41748773051e003416682d70eda0b6c16289110a6624643a381270242048c1cf806f001200c453384c7049212641e087770c160d2401f83870b3500c616b87470ee60ba414782cd058a04842f6876d0a6601bc038812712220e7c02f812312320024218817b0532001437586e10dca18cc326804f05f2092c4d380a100221d642bc8777079e0d2401f80308023017c01e8010809f1db43b982e9051e0b3416281210a6601bc02f8123123200240938911073e053c03d8107014200a40088759006a1ddc1e783490063000c013401190ea070c00888b2801b18443bd860f0f061df4237843102f600bc1748005009e12640a8860b001a0cb434980310bc61b6a027c46f02f629a402786eb0dc20284054869b0ff61d1c536848b0be6058412f81050ece04042ad81a9017901ee0a5821a80eb03dc0b1405b8bda0b3416b89d50eda0b6c3a3828f0a661a3c488808500be27344d28183073e002424483d100f2008c00a83bf045a023a006c78305d2091c135800d051e1e0c13581050ece040446b85331222166a017c02f05d61dc2017c31901e62a842f682e9000a1dcc308877105de0bc401782cd06360c7416b82d50eda24643a3877d139a10c42378009001617842f185ef0c1e1e0c49f84c70dbe1bac37086e50cf61fbc4fa864d07d216c42da85850c161264446877b0952016c1d08929067a0e7c3bb877f0ae2276c069405b905218841cb863b0e12016c2c9807b09f2268a017c6110ee20bc4177831901e62a8430787830bc617843be817b086211bc49f84c70dd61b8434d87fb005e01d203ec60f0f0501d62f185e100e901de28d87d1036a225437b4075905224d44cf40578576074a02ac1b909c9003623d80a9001a0cb44fa8692801b11ec05480550e5e1ca431986670d8a042409b83eb00ee00341d4814c80ab11ec05485f307da1b2c3198667021204dc03b800d075a0532027c9a70dc2299a018c7fb0bc617cc52d85e1074e18a2017c479049d00b616b8784803b1e041b4877a801f0a7414f81db03b2237a002c09d0312027400e80f30bfa2324016817700fa185400281c714ca0d7c1b4800f0ebe1d6c179898102f61d943b1876111b228cc05b86fd0d221c3439b80e5143628541e185631109003e04e807d003a03cc01681770bfa0014532836906be071c46486150892172c007804f1302201c1c18a17092201540178773059e00c202ac79505e60152017c17b07e200ba02ac7d50f2a25dc3ed402f91b20c6413788110d221a5434b86990cf602dc338864d0f261f4c4cb82b900e200bc315888f013e234402a855b0ede06ac03a404f80ae1f3a002c07d013a232430a802d0bfa0cc40bb807d07b20274224802d119217f4002853d071e013c246847f0bea27a41cf89c3106d001600e802d013a232403e861502ee11242e5800f01e617f455383d9051e1f0c002849108722a1405a8551010a160a002c28f0102135c0038005034e02fc043819c81030a3c1ce8557033a0b2404b843280fb02740bb8449005a23242fe83190c2a254c464801d00fa1854016816301ce0fc40cf407d8eb205dc04e819b0a6a2324007807d069629dc2fa855507b603c203ec8c90c2a1e0c00e813b02f601f40cd84f7013a0dc413788110d221a6436686e701021f04215849f0de60c041b285e702d1020603e809d0276007413788110d221a6437386970c9a1b340bd819b09ee0dc4292897d0ef610ac24f86f3060205a41b2407d813a066c29a81771192003c00e80f305d20bb43b9807d0696227c0408a7680fb007404e802d02ee232430a819b01e60ba4176877303d21df4147800f058a2a2415981cf13c61d3c161829902c611243c1877b0efe10ac13782f505ee0ba41f285cb01e604c453681fb01461d141e9825d0e960ef403e40a38a4a10ac24f826f05ea0bdc0948997040207f401781af12e2033c31280a312cd04a624f86750ce21b9c3888128826314940988746833700b44648615001e066c3ac819f8efa1e0c00e826f10221a44398877b11221e020cdc01d01e60ba41768773051e0b1454481f282d317a43234131893e1a5c34c864d0dce04a64be84691445039e3af875d0eb610ac07340578f9a015c3c8411d805602d2040c28f12060b141618a89033e08c408e8222801f027409885cb02d2110451e800e80631dfc3b887810f060bcc28b80b714e5003e04e8169088204c42e5802d003a03cc2fe800f0ef204a40188a65100e17e41c18a16806304c40b4802d001e1de430a813b154e0f6400e8081013a17f414787c305ba2364166877f06121e043c1848b139e162c0184169813a05a40c4c1310b9628f4224817682d304c404e817702d204a62fb85f9025105a604e8177027600740bd816907ca04c416683710eb21dec3bf85eb0856127c3b982e306121d1c0da8267065a1a4c34a86970d32) (ReplayFast.packedGroup 6 0x9a4196846900e60bbc138818a801b021416f89cd007a0054006800900f2070c03180b3028a0b040a9823a8027173c18c843b07b2004c16682d712321d1c00a80b48027173c21d860f0f0618443be83d9002629bc1fe83b5002a1d1c413849709521a0c22e88bd14d6006c2e2886711360d34018c77f00621dda00dc5c90596141c10c859a802b021416f89cd01f6002410e81c300c60b1c11d80b302420a12009c5cf0876183c3c180f30c221df41ec8a2f14d600f43a38193002602fc1de80150046209c00d806d00d212ac484860b072a166c3bb811f037a104200dc0bf00360f641de803f01d601bc007828105060ec424b4013807a1d1c1ec843b0b9e001c14b8095012e004c2e4800f058a08bc10e839f06a21dfc26b85610a1221fc2088776807f0f6413b8219002602fc07581c3077a006c0078497077208fa009c297002500f604282df139a291a014c28f061613fc16f849480030004308860d00fa1d1c3b3877d00521e12018c561082100a616984770ad2122c3fe85f2800318343b3875900020044014860f14a623f43b687770f061dfc24589cf032d00a62e7831901e614fc07e88070a06292400483dd0526016441b831100de088c07d83dd07fe227409287e305ce002a000c60d0ee21d9c47e876d0f0a05ec01483270d2219ec0088031000221543bd400188760f6434987fb0bc2173c377877f0ad617cc231847308ce028c50b80b50d7e0334199819900aa0002018c03d00622aa201ec60f0ef6023c3c140318b9e05ec19386930ff603cc21d803d08c617cc2b4807c80530bac3b98011008a012c2e782f101e610ec1ec860f00621e0c01f88ff0d2e09ac23184670c9a29bc0148a2f06d21e0403a877e808b0bac3b9804500971dec21580d505d2183c0188783007e1a4434b856904d61b343268409093212cc2d640458b9e03cc21d860f007a118c01fc0310f060954349403d871e00a2018c48b0f0500a61ec83fb016a28bc225836c80231de4001c0050f0e00bc001400d80521d62005c14500fe0502001c60d000624cc04e802d0ed2000c16680f30e8e002c018800d061604b44e680ed09fd003604e87590ef617343bf802d0e8e1db43b482cd001a03cc3b880d5007a183c082801110fa01c4308877d02f611bc44680b7017a014a008c5d9002100f63bd877101aa109c0068777006a0ce429389b5014a02ac30780cb020a0172018c09d005a1d1c3b68769000617041668029061602743b68769059a000c2e0802d0e8e00a443e807103f2002c3bd8427001a1dc406a803106e2183c3c186110efa05ec23780608063000c005877b084e17343bf87770672183c3c186110efa05ec2378740805302144e682c3134a0b140048219043a0e7c090806300de0a040d483b3076e0a0c09c803c8017000c00587590b9a1dfc00680f30c221df40bd843108de183c3c181050ac2149402986930d321fbc377833f0dce14e44c781f1080100462e085d70051002e04e876d0ed200b43a3808500061704166800b06161a3c096890f139a2694162800900220e7a005c09d000617343b68769005a1d1c04285c1059a0f940058549088200a4186887d0502012c018802506d207dc10a403180960a0410b4029810a273416189a5058a002410c821d02420e7c1a9806e80171dc40fc87770c1e1e0c00588fc80071e1404e8769005a1db430782cd001a03cc3c18747010a00a4147830b05b614cc347812d00b6243c4e689a5058a017c3be839f001211bc0088759020a25a402987770d260f3c1a4803f0fde000c0138031014226bc3bd40298f0600340798771005209bc308877d02f625a402987770d2219ec42a80e50ef6260c3c040298ee21e0c00680290ef6109c06a804506e218443be817b08de04d4030c88d016e1284055808902f603cc32c8691020e034c029404581aa1e0c00687770c221df40bd846f0492027c36f4029813a1d643b8802d0e8e1e0c3b4876d059a03cc308877d00161ddc2208029050209dc037887d0956048416282c70c1628b410e83690b3500a62208549010a03044068029008a002407581c300c606a40aa823b0aa6050c2c04045939a033c0304029888202140e2802907be12a4230841706d2021c0318045016607dc2a0408790ce1b744d286c9010e21f2060c4410a9202144a1800f0052018400481c300c6011405981a480c30a5c0304029838a035a007c3df09521062005c431001a11bc09a817b013a1d6401687470eda1da407982490dbe1bac37086e30cf61a6c31986ef0d5a014c12f826500160a8c08381cf0052003c3bf85610181003e29f883e80170f1c23784310806032406880670c5a1a94005836713ea03d42f085e306f60cd435f400b88de10c404280e70012002c00740e7882602844fa40e584de1fda05ec4a1014a02f2069c2650c7d033e3048607116d0186042812307c21c9c03040bd81561a4431381f4807b00f40e18026816f1a9c4d7409d800a02743c340a98b7e1064513841e81471a4404fc67b053d020e425808304290276017860d0f0a1844006877d02f610c423783270bc2178c34986990ff6269c52d86e70be602ac1d384c70c421a7c30787830ac20f1c1a1409986160aaa047c26b0131021e0258540810300143c3400d800a00343c3403188820e1c1c6859b082a07ca008c0310272))) (q (q (ReplayFast.packedGroup 6 0x1bc3bd8157013602c446283df02060512058c09700de212c3bd80af070a043c0108a6b042d02be04b877b01c60a942a389c280df025c3bd80e302322a4c0268047138622ac0f28aab016601ba04dc0970ef6038c09e809b138622ac0f28aab01621fb403780af0167059404489128163011c0a1811881371dec09e809701c62a4c2a38143054a1fb204bc77b117617042228a3f01c622ec07285c70112231203ac77501621ddc04d8097009a01d42a48a530262114c0478024816302cc071884d01b6061405840b38166037404d8a8f0166031430d80970c2604dc22684210192026c0d5877b018e03541b0840b0dd2146438a40c5816603841b8809b0356025c07580c5028204940c6818502160c140f28a5d04fe21a42e081130c26186407a87b10f8a1f0404387c681eb031c21280d4818f1f6406387d481d7026c023820b060a039e2ee85c110d1031609a809b0236008405980e1108e03740628207056e184c3b980970c322a9407385e50fc1039e06382fa818b21ac52f85b7018902ce426818501b6046421080db089a02cc09b40db813608140238305056102ce42681850222186c309809701661ec406ac6550f7902ce4298787012e0dc42db80b308e202843bd8361093e27ba059c0f50ead02c62228118815f013409c81188137184c3c381350c3202c405981e5015e061404d80d5012e0c642ef87a114ba031c3eb87af0f36294c3dd40d58c26186417d87c88137038c093809a816729f41068047060a02bc43440b181620c141978047016502c605880e1021a211c059c5db042d02c615680af851e2a2c3b9409781d603dc0758097008e082c07380b2812f025c06a40a785be02c44e6887d061a0c3c0c3815a8147028c053883c812309944fe4011857610d401a826f078e148c38c87110e2e1a6c31986770d5a1b9c408832d1506041c4cb88ad098a004414d812f080a024406d86530c9e02ba0acc09d02f1026e1828901013503be1c983af0721034e06980dd01dd05560bd82e90fed054e030869282a30b44175814f856a19fc120414d8bc2178c49f40f393521772039c2bb00e5016628f805880af0b5402b400181e600020a5c48105510526258861e828f12c41eb4145896212ba0a1c18f0ef905060c8877c827b10fc3be4139889e1df209bc4510ef904d630e877c823b021408e41338e521bc426f41238a7e113442d406d824601b2098c5cd08a620e2096c445028e040a095c51d06c20c5204cc28f013104a615a8240802f0b5c13785610576005c41086930d2a11f437787fb0ce213742358997046500060fc8000824f011c08c41258b8e06140c6830310d10036015800c8243198c4ef88ac823f0d8420586e9122904261ec85c88207111451b40ff8b9a024c04e84f0810f148c2b08086815313dc05440fd93e61e0207cc15f0f0103de0f6878081eb13dc0ac408d89ee0232078c4f70d5d03be183878081db096c3c040eb8dae1e02074c5990f01039e07c878081cb1bfc3c040d990c21e0206bc11f0f01035635e878081a705243c040d182661e02067c13d0f01033607f8780819713dc12940c388961e02060c39b0f0102fe4498780817b24ac3c040b792421e0205aca590f0102ce4e28780815722bc3c040a783c61e02052c5970f01028e2698780813f13dc2a5409d8a561e0204bc5370f01025628787808127132c3c0408f89ee0dba044c4f706d9021e19c842f08de0d741f44075809a038c03a884d030901fe0e484f280f312ec25e8820803705d400d4075888613d2039c26f14d901b60b9814080d30104419400181ee0002030c6ef12d5017e2b0852309b901761f080df0835016e34282a080271614491845f002501662c681d50a01015607184fe80a7108c470404b8a8a1772022c58709f500fe29f890c807b111452e40318812101c06c8950803f113452986c2802b208c08b40138c1618442564011829613a2000c60d00010036147808505be243c05a848f081d0006000875880170b7c0318027003e087411d400180220004005861114a6183c0068015002500a62858780802b0604079828f061613fc01487850efa1ddc3c18a890e8e1d3c1e387e3058a0b5c23b828b045e08ac01888cb0ac2085c375877f0c66030a006c5cf0c1e294c30884030876201c52e8a6b117a18243c2815d0efa03a43c1877f078e15841458747001a2aa2005c00b00271dcc2f28784801700540508011000203cc3c2801300161d1c053877b0ee218443be803d012609a201ec77b00020bbc01f84490eee00f403e403f85e20bbc21582d702de0354000860f0f0600c401e8777007e15843bf81c5137900fe23b84550be60f2c397863f123d00f616b8477085605bc20888cb0ab6159c2b0855f0dd61dfc34d81c5115e0cb412887810b4616a452b840c8063152429f80308017021416f800d061e21f4077828100be002c11d81c304120022005c2df043a0afc07d800a80271e14079803d002500560088785002a2aa4174800101e61dc401e877b11fa03540bd842b0206022432c403d8ee20c3c17485cf08760f6430886090efa106406480eb012a29bc1fe83b502561d1c0518268802b0054554401b88ee232a00ac011000208943b880130ef600343a3816f05ae18443be842b0e0211dc32c865b0cba1b3433287fb0d2a1b8c3f281370be6) (ReplayFast.packedGroup 6 0x561e384bf098a118c0b383f902360ccc36a400b8efe001c4998a9f101e004c3c18787010e04ea002c77f000e002c002877500f604d2002c007000a1e1c009ca9f1266203c47e80870f05002e005800d826a23f4013400b8efe001c011880f001a00b43098775004a12640098aa90efe001c3c180870ef20f1c2b085230bda0dc400a86e10e1e23ec0cb825f0ece005c3a380b90056007c0b881130015005e23b89fe802b021c3bc85610dde1fec02f8333002a17cc2318477002e0fe200ac5ed059a0b5c3b689190e8e00ac2db83fc80271dd43c180870ef20f1c2b085230bda041411a80150b6a004c16689d50eda1c5c3a38919014e047401586e70172002423184c307fa00640524025805a184c003877f0046203c3c180870ef20f1c2b08523001a177401280c114d622f43bd8361123a0e22012c7750f060f1c3bf85610a4617b41b8809f020a08d400a89d500e20092016cab10045009e0408774804b1e142b08523010e0f1c0098779002a1d1c3b680fb0239003600680238f0a18340408834801b003400ecab30ee9005e05c8746801b1dfc0028787001a01f40028787000e148c2b085dd11fa182404383c70ef200540608a6b117a1dec21483610516178c4b7874706660cdc05c83f908c618bc2508040802b168418c8771046a04144eb400d800a1e1c2f689d505ae1db4186887d0e8e0214053817f0b6e002401d811a800f1ddc003800d01e5004e0168022801b1ddc003802501061dd400287870c1a1e1447e80150eee001c51e87590c1e1e0c28f80270616004c39e800302f61de400b8747001a1d9c0a980568027020c3ba80050f0e0054013830b051e18343c288fd0eee001c51e87590c1e1e0c28f810500aa026427f80f1019603843f18031078200741998013139500c616685610b6a205c387847700c20402013c08300de1dd200ec77711760aac156879901ba0384021801c802b020c3ba80050f0e183c3c1804f0eee020c3ba8007147a16840828777000e0054012c8390efd008e23b809a802b1dc43bb8007147a1d642b085170122001c2ee858d0a2e158404187750ee2001c00287870eee15243ac823503ae054403b87330ee61d9c0d588fd002a008c0a789d705e20532011c767059a0b5c48c8747139a002403180230ef2000c39e85b70086045c01380c90666016c26e4023805627aa00ac2e910fa05540a7873d05ae1d1c032857c800f175c0418775153e000c39e85c1000a1e1c3bb80070ee20054024804306260aac15680dd01c2007600481eb0b2900560418775000a1e1c47e8a9f0eee000c39e80070ee200543bd84230b9a1dfc30787830b9e00943ac8525020a24cc2b0846f0b820074074806b004617cc40b872907821b1448b8394804724cc0418775008e275200ec423011e0e4c07788410722051c0458022802b16fc2e080bf01c622ec30480a8800f24cc2e6877f01061dd400287870c1e1e0c2b08a9f11fa11bc001873d0b7e16f43bb829900621d6402680970be600dc394872d0d8a1b9c00380a5002a1dec00e8605019d005621183e9098e0ccc01c4007809a001c05180150ef6028402940a582ce05d408d85b70e8d025e49985cb0b82020c3ba80050f0e0b344ea876d008e086418682c2806f145c02685610be61ca43788aaf09ba06ac199821711da097c1e0881680630a6449985cd0efe020c3ba80050f0e183c3c18561153e23f423780030b8216f41fa852504de17943b980a5008e17cc04b881700621cbc17782f10796075c33b803700cd011e0418775153e000c39e89330b9600143c387770eda0b5c3a3817f014e02142db80090086046a018c26f0a4a158423787770be6011c04b881710421c8c39582ef079612e4366864d0b5e161405b80310ef5029613785250ac20c3405281b505aa04cc2f940a58ece086416182cd0202026e0ba8820812f17cc3fe812881231be409f40838c322acc3c2407b92662a7c2e6877f010e2a92028c11500a2045a03cc7f90fcd01d60be807a80e30294305404b899e0742008c01111f5011e03c8816808317cc40b872304e61fe413280451051008e199802309ba044437686f50de2032436686310e2210241f484b30b690086010800513c9008601283e50042033454f844d0246297c529800500961dfc28a87770f0e1e0c2148361078e183404887850ac225bc145838906660cdc3a3858701720fe41fe84630b8e18bc2cf807114ad009603a80e101921de40028787008e0104057877f004a0a9c189827f00e21e0c04d877708a615245268083023500960578047008200143c3807501c203240b6877f00421de42118403011e00943bb83610816025c36987830c96225c13f402588a615240738393004a280a057c04700821de400287870042108c03a80c9114604c406981cf0c1e1ddc0958782808f00143c3807501ba0024148859f008e02bc29f859c815f01d406e800903c203843bc80050f0e0a442cf804704fe1e0c038802101921aec201877f01361ddc22985491082181c04780fc81370f1c01084230672021c49980f9023e23a42ae85630122295a04bc087009d01be3b9806f010101d604084ff0ee601be2f2804e80431dec222877b0042038c42980090cae025c03a80050c121e1a010c77b015e01bc1c2810f012e212c0108217013629ac489409b812e)) (q (ReplayFast.packedGroup 5 0xb343b687690d5a01b40a58379073e077c19984cd13b61c6a004c0010e7a000c3bc844d016a0012001c60f0f06000439e800711fa0f1c306878506e2184c3ba808708de1dfc00487670eda09ac2b488170be614a428e872b0eb2193401e85b106d6161400140098c1a1e14307878311fa000439e8007010e1dfc1b886130eea17f40088333002a1dec222812d007a1dc411a8759020a002c04e80ff01b207040e481df0012037c007400b878e0064294877b06760cd4199846f06e21cf4044815103ae01743b9800b06ea0804336866f0cea19ec03c87ef0dce238400d8075034202b4033400b86e20224294877b010e1dfc23783c70016115c0ef801d003612fc3a38499010a105c00485c300fd00760eb89d90dbd0066178816b0656207c416400b8a520f1c005857904c6161c35f869d105206fc36c8033094a065200ac0010e7a001c0088335066618343c2860f0f0623f4043877f08de0f1c30987750806005428e83610c5e128424d80170eb2008429f81c5007e0234278855b099e0a2c02080090e8e029c4ea4017893612841b0851d078e002c2bc82630b0e295c1e489df1091002e28e870d0e221fe435680450015005630687850c1e1e0c47e80010e7a001c043877f08de0f941e383710c261dd404e80d701da03fc06c8759020a08c42ad82370a52205c16d8768802318343c2860f0f0623f4000873d000e021c3bf846f07ca0f1c1b883e90d8e192432680110eb200f429f81c50ef60dac13c8003015602f42c2855b00d2097c2d8401191fa184c3ba860f0f06000439e80070c1a1e1423783e90d8a1b8c465816b00ea1b1c3268649010e1dfc1e3826f0a5215e447d83790b0a157c2b3835f0006098c2f18828800f1ddc2298006801b01741ec86fb00960022005c69d00b2212432040018c260002001c093013a00a2000c77500021d640018779001a11243bb80350c1e1e0c294844700220dac3bd8105005e176c306800b0f0a1dfc00a8093005202542c281cf090e15e2006c775001a183447e8785016a05ec003843500021d6401a83710c1e04140018779005e1e0c04480150ef622f440c8499019226e4518401582f60f1c21a80350a520d8451c819502421acc35684a109361a6c388882b0be201ca008c43b088a1de4001873c801b00343bf80070046001439e801d0017008c4078783010e158429185ed063205ec0a480010eb2041400840058efe001c1b8800500161774011880f0a2a1e0c2b0800d010e0f1c3bc802d0c261dd4010809f020a034447d877b0e1e1c5c21486ef0dce0a2c3a380b9002a126400b833300bd005e1fc846301f6205c038830b13a9) (ReplayFast.packedGroup 4 0x2d00021cf400380030b9a004c3bf40038c1a23f4000873d000e0dc430987750c1e1e0c0018421085e10a400287790ef6297409683d90eb204143b882350df614a4004809300161dcc3b482eb02521a5434b86710c9a15e447d85850ab605644c680aa80170f64061845b02110026000873d00061084002800706e223f4214877b025a1dc452e8759085e1de430687850c261dd4307878301120032001c6130eea000439e860f00061de4226800500122974008877b001e0414005400f801200443bd80010e7a001c1b080030ef211340028a5d0c1e1e0c28e88fd078e18343c2837108c611dc05d874701720fe419983790d521b3420580c900a1002e000873d000e0d843bc860f0f06147447e83c70c1a1e14005864d11f6159c007862e8023000439e80030ef211340028a5d0eb2001c1b88009011218343c286130eea183c3c18a7b0ee200360a8800d0ee5003e000873d089a001452e8759000e0dc404488fd0c261dd430787830932005c0dd400b80021cf4226800514ba1d6400383710112183c3c1851d11fa0f1c30687850c261dd439586e5003612fc46587470932059c45e877b06c2005c000873d01721134002860f0f06001c47e83c70c1a1e1430987750742159c47d85f30e22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1565780 : (runProg 6 (evenMask 217) (s1565780,get4 s1565780 0) p1565780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h60 h61 h64 h90 h92 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1565780 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z995,Z2169,Z3231⟩,⟨(R u71 Z363 71),Z1220,Z2362,Z3577⟩,⟨Z563,Z1583,(R Z2619 u59 59),Z3791⟩,⟨Z787,Z1844,Z2800,(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z69 65),Z1067,Z2223,Z3318⟩,⟨Z440,(R (R Z1365 u25 25) u59 59),Z2389,Z3635⟩,⟨Z628,Z1617,Z2657,Z3868⟩,⟨(R u65 Z847 65),Z1905,Z2859,Z4075⟩⟩,⟨⟨Z181,Z1126,(R u124 Z2257 124),Z3384⟩,⟨(R Z489 u90 90),Z1490,(R Z2458 u64 64),Z3696⟩,⟨Z701,(R Z1734 u33 33),Z2689,Z3954⟩,⟨Z897,Z2011,(R u121 Z2934 121),Z4141⟩⟩,⟨⟨Z289,Z1187,(R Z2325 u125 125),Z3437⟩,⟨Z525,Z1535,(R Z2564 u49 49),Z3759⟩,⟨(R u71 Z748 71),Z1773,Z2764,Z3993⟩,⟨Z945,(R u121 Z2106 121),(R u61 (R u57 Z3110 57) 61),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1006,(R (R Z2193 u41 41) u59 59),(R u128 Z3247 128)⟩,⟨(R u71 Z368 71),Z1227,Z2370,Z3602⟩,⟨Z572,Z1591,Z2636,Z3824⟩,⟨Z798,Z1853,Z2808,Z4035⟩⟩,⟨⟨Z141,Z1103,Z2228,Z3324⟩,⟨Z453,(R Z1388 u92 92),Z2420,Z3652⟩,⟨Z644,(R Z1630 u64 64),Z2666,Z3876⟩,⟨Z859,(R u37 Z1912 37),Z2872,Z4107⟩⟩,⟨⟨Z185,(R u7 Z1139 7),(R u124 Z2263 124),Z3395⟩,⟨Z493,(R Z1498 u125 125),Z2483,Z3713⟩,⟨Z705,Z1751,(R u124 Z2693 124),Z3968⟩,⟨Z909,Z2029,(R (R (R u121 Z2945 121) u123 123) u125 125),Z4146⟩⟩,⟨⟨(R u71 Z320 71),Z1195,Z2333,Z3491⟩,⟨Z538,Z1553,Z2580,Z3763⟩,⟨Z764,Z1799,Z2768,Z4005⟩,⟨Z952,(R (R Z2138 u41 41) u58 58),(R u61 (R u57 Z3117 57) 61),Z952⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1019,Z2203,(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u1 Z389 1),(R u121 Z1276 121),Z2374,Z3614⟩,⟨(R Z593 u92 92),Z1597,(R Z2645 u123 123),Z3828⟩,⟨Z803,Z1868,(R Z2829 u39 39),Z4043⟩⟩,⟨⟨Z159,Z1109,Z2236,Z3337⟩,⟨Z467,(R (R Z1392 u92 92) u123 123),Z2435,Z3658⟩,⟨Z671,(R u128 Z1642 128),(R u124 Z2678 124),Z3880⟩,⟨Z871,(R u101 Z1933 101),(R Z2883 u64 64),Z4132⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1165 71),(R u124 Z2268 124),Z3415⟩,⟨Z499,Z1504,(R u121 Z2525 121),Z3719⟩,⟨(R u7 Z725 7),Z1755,(R u101 Z2732 101),Z3975⟩,⟨Z919,Z2052,(R u121 Z2977 121),Z4151⟩⟩,⟨⟨Z334,Z1201,Z2342,Z3510⟩,⟨(R Z545 u67 67),Z1559,Z2591,Z3778⟩,⟨Z771,Z1818,Z2786,(R (R Z4017 u26 26) u90 90)⟩,⟨(R Z964 u67 67),Z2144,Z3178,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1051,(R Z2219 u123 123),(R u128 (R u124 Z3303 124) 128)⟩,⟨(R u65 Z424 65),Z1341,Z2382,Z3618⟩,⟨(R Z597 u92 92),Z1606,Z2650,Z3832⟩,⟨Z811,(R u101 Z1891 101),Z2845,Z4067⟩⟩,⟨⟨(R Z164 u3 3),Z1121,Z2251,Z3359⟩,⟨Z479,Z1402,Z2444,Z3665⟩,⟨Z679,Z1726,Z2683,Z3884⟩,⟨Z883,(R u101 Z1939 101),(R u128 Z2894 128),Z4136⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1172 71),(R u101 Z2304 101),Z3432⟩,⟨Z512,(R Z1525 u26 26),Z2557,Z3752⟩,⟨(R u71 Z740 71),(R Z1760 u97 97),(R Z2748 u125 125),(R (R Z3981 u26 26) u90 90)⟩,⟨Z932,(R u121 Z2093 121),(R u128 (R u124 Z3090 124) 128),Z4157⟩⟩,⟨⟨(R u7 Z341 7),Z1210,Z2346,Z3545⟩,⟨Z552,Z1579,Z2601,Z3784⟩,⟨Z776,Z1839,Z2796,(R (R Z4025 u26 26) u90 90)⟩,⟨Z970,Z2165,(R u128 Z3200 128),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z996,Z2170,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z365 71),Z1222,Z2365,Z3578⟩,⟨Z569,Z1584,(R (R Z2620 u49 49) u59 59),Z3792⟩,⟨Z788,Z1847,Z2802,(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1072 u69 69),Z2224,Z3319⟩,⟨Z441,(R Z1366 u59 59),Z2392,Z3644⟩,⟨Z631,Z1623,Z2659,Z3873⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),Z2863,Z4077⟩⟩,⟨⟨Z182,Z1127,Z2258,Z3385⟩,⟨(R Z490 u90 90),(R Z1495 u125 125),(R Z2459 u64 64),Z3708⟩,⟨Z702,(R Z1735 u33 33),(R u124 Z2690 124),Z3956⟩,⟨Z902,Z2025,(R u121 Z2942 121),Z4142⟩⟩,⟨⟨Z290,Z1189,Z2329,Z3439⟩,⟨Z529,Z1536,(R (R Z2565 u49 49) u58 58),Z3760⟩,⟨(R u71 Z749 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2765,Z3994⟩,⟨Z947,(R Z2112 u97 97),(R u61 (R u57 Z3111 57) 61),Z947⟩⟩⟩,⟨⟨⟨Z35,Z1012,(R (R Z2194 u41 41) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z369 71),Z1232,Z2371,Z3604⟩,⟨Z573,Z1592,(R Z2641 u123 123),Z3825⟩,⟨Z799,Z1865,Z2811,Z4038⟩⟩,⟨⟨Z153,Z1104,Z2230,Z3327⟩,⟨Z455,(R (R Z1389 u92 92) u123 123),Z2427,Z3653⟩,⟨(R Z647 u69 69),(R Z1631 u64 64),(R u124 Z2675 124),Z3877⟩,⟨Z864,(R u37 Z1913 37),Z2878,Z4108⟩⟩,⟨⟨Z186,(R u7 Z1149 7),Z2264,Z3397⟩,⟨Z494,(R Z1499 u125 125),(R u121 Z2516 121),Z3715⟩,⟨(R u7 Z713 7),Z1752,Z2696,Z3971⟩,⟨(R Z911 u90 90),Z2031,(R u124 (R u121 Z2973 121) 124),Z4147⟩⟩,⟨⟨(R u71 Z321 71),Z1197,Z2339,Z3501⟩,⟨(R Z540 u67 67),Z1554,Z2588,Z3764⟩,⟨Z768,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2771,Z4008⟩,⟨Z954,(R Z2139 u41 41),(R u61 (R u57 Z3118 57) 61),Z954⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1020 u92 92),Z2205,(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u1 Z398 1),(R u121 Z1277 121),Z2375,Z3615⟩,⟨Z594,Z1598,(R Z2646 u123 123),Z3829⟩,⟨Z807,Z1869,(R Z2832 u39 39),Z4045⟩⟩,⟨⟨Z160,Z1112,Z2238,Z3339⟩,⟨Z470,(R Z1393 u123 123),Z2437,Z3660⟩,⟨Z674,Z1712,Z2680,Z3881⟩,⟨Z876,(R u101 Z1934 101),(R Z2884 u64 64),Z4133⟩⟩,⟨⟨(R Z191 u67 67),(R u71 Z1167 71),(R u124 Z2269 124),Z3424⟩,⟨Z500,Z1514,(R u121 Z2529 121),Z3721⟩,⟨(R u71 Z733 71),Z1756,(R u101 Z2736 101),Z3976⟩,⟨Z922,Z2055,(R u121 Z2978 121),Z4153⟩⟩,⟨⟨(R u7 Z337 7),Z1202,Z2343,Z3512⟩,⟨Z546,Z1560,Z2592,Z3780⟩,⟨Z773,Z1819,Z2788,(R (R Z4018 u26 26) u90 90)⟩,⟨(R Z966 u67 67),Z2148,(R (R Z3184 u58 58) u64 64),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1054,(R Z2220 u123 123),(R u128 (R u124 Z3308 124) 128)⟩,⟨(R u65 Z428 65),Z1358,Z2383,Z3619⟩,⟨(R Z598 u92 92),Z1608,Z2651,Z3854⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R Z2855 u103 103),Z4070⟩⟩,⟨⟨Z178,Z1123,(R u124 Z2252 124),Z3372⟩,⟨Z481,Z1411,Z2446,Z3666⟩,⟨Z682,Z1727,Z2685,Z3885⟩,⟨(R Z890 u26 26),(R u101 Z1940 101),(R u128 Z2905 128),Z4138⟩⟩,⟨⟨(R Z272 u5 5),(R u71 Z1174 71),(R u101 Z2307 101),Z3433⟩,⟨(R Z519 u3 3),Z1528,Z2560,Z3754⟩,⟨(R u71 Z742 71),(R Z1761 u97 97),Z2753,Z3982⟩,⟨Z935,(R u121 Z2096 121),(R u128 (R u124 Z3095 124) 128),Z4158⟩⟩,⟨⟨Z360,Z1212,Z2348,Z3572⟩,⟨Z554,Z1580,(R (R Z2615 u49 49) u59 59),Z3786⟩,⟨Z777,Z1840,Z2797,(R (R Z4026 u26 26) u90 90)⟩,⟨Z986,Z2166,(R Z3209 u125 125),Z986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z999,Z2188,(R u128 Z3245 128)⟩,⟨(R u71 Z366 71),Z1224,Z2367,Z3579⟩,⟨Z570,Z1585,Z2630,Z3820⟩,⟨Z790,Z1848,Z2806,(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z71 65),Z1076,Z2225,Z3321⟩,⟨Z444,Z1378,(R Z2408 u39 39),Z3645⟩,⟨Z632,(R Z1628 u64 64),Z2660,Z3874⟩,⟨(R u65 Z853 65),(R u37 Z1907 37),Z2866,Z4105⟩⟩,⟨⟨Z183,Z1128,(R u124 Z2259 124),Z3386⟩,⟨(R Z491 u90 90),(R Z1496 u125 125),(R Z2460 u64 64),Z3710⟩,⟨Z703,Z1749,(R u124 Z2691 124),Z3961⟩,⟨Z903,Z2026,(R u121 Z2943 121),Z4143⟩⟩,⟨⟨Z293,Z1191,Z2330,Z3452⟩,⟨Z531,Z1546,(R (R Z2566 u49 49) u58 58),Z3761⟩,⟨(R u71 Z751 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2766,Z3995⟩,⟨Z948,Z2117,(R u61 (R u57 Z3112 57) 61),Z948⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1017 u92 92),(R Z2195 u59 59),(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u71 Z370 71),Z1233,Z2372,Z3610⟩,⟨Z581,Z1594,(R Z2642 u123 123),Z3826⟩,⟨Z801,Z1866,Z2813,Z4041⟩⟩,⟨⟨Z155,Z1106,Z2232,Z3328⟩,⟨(R Z461 u26 26),(R (R Z1390 u92 92) u123 123),(R Z2430 u103 103),Z3654⟩,⟨Z652,(R Z1632 u64 64),Z2676,Z3878⟩,⟨Z865,(R u37 Z1915 37),(R Z2880 u64 64),Z4110⟩⟩,⟨⟨Z187,(R u71 Z1161 71),(R u124 Z2265 124),Z3399⟩,⟨Z496,Z1500,(R u121 Z2519 121),Z3716⟩,⟨(R u7 Z719 7),Z1753,Z2700,Z3972⟩,⟨(R Z915 u90 90),(R Z2034 u39 39),(R u124 (R u121 Z2974 121) 124),Z4148⟩⟩,⟨⟨(R u71 Z330 71),Z1199,Z2340,Z3508⟩,⟨(R Z541 u67 67),Z1557,Z2589,Z3775⟩,⟨Z769,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2783,Z4010⟩,⟨Z958,(R (R Z2140 u41 41) u58 58),Z3158,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1021 u92 92),Z2214,(R u128 (R u124 Z3301 124) 128)⟩,⟨(R u65 Z415 65),(R u121 Z1279 121),Z2376,Z3616⟩,⟨(R Z595 u92 92),Z1603,Z2647,Z3830⟩,⟨Z809,Z1870,Z2839,Z4046⟩⟩,⟨⟨Z161,Z1115,Z2241,Z3351⟩,⟨Z473,Z1399,Z2439,Z3661⟩,⟨Z675,Z1723,(R u124 Z2681 124),Z3882⟩,⟨Z877,(R u101 Z1936 101),(R Z2885 u64 64),Z4134⟩⟩,⟨⟨Z247,(R u71 Z1169 71),Z2271,Z3425⟩,⟨Z503,Z1515,(R u121 Z2532 121),Z3722⟩,⟨(R u71 Z736 71),Z1758,(R u101 Z2742 101),Z3978⟩,⟨Z924,(R Z2058 u103 103),(R u121 Z2980 121),Z4154⟩⟩,⟨⟨(R u7 Z339 7),Z1205,Z2344,Z3514⟩,⟨Z548,Z1562,Z2593,Z3782⟩,⟨Z774,Z1822,Z2790,(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z968 u67 67),Z2152,(R u128 Z3198 128),(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1058,(R Z2221 u123 123),(R u128 (R u124 Z3309 124) 128)⟩,⟨(R u65 Z431 65),(R (R Z1363 u25 25) u59 59),Z2385,Z3620⟩,⟨Z599,Z1609,Z2653,Z3861⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R Z2856 u103 103),Z4071⟩⟩,⟨⟨Z179,Z1124,Z2253,Z3373⟩,⟨Z484,Z1447,Z2453,Z3668⟩,⟨Z685,Z1729,(R u124 Z2687 124),(R (R Z3942 u26 26) u90 90)⟩,⟨Z891,(R u101 Z1941 101),(R u121 Z2932 121),Z4139⟩⟩,⟨⟨Z285,(R u71 Z1175 71),(R u101 Z2311 101),Z3434⟩,⟨Z522,Z1529,(R (R Z2562 u49 49) u58 58),Z3756⟩,⟨(R u71 Z745 71),(R Z1763 u97 97),Z2754,Z3991⟩,⟨(R Z943 u3 3),(R u121 Z2100 121),(R u124 (R (R Z3102 u92 92) u123 123) 124),Z4160⟩⟩,⟨⟨(R u71 Z361 71),Z1213,Z2349,Z3574⟩,⟨Z558,Z1581,(R (R Z2616 u49 49) u59 59),Z3787⟩,⟨Z778,Z1842,Z2798,(R (R Z4027 u26 26) u90 90)⟩,⟨Z992,Z2167,Z3211,Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1000,(R (R Z2191 u41 41) u59 59),(R u128 Z3246 128)⟩,⟨(R u71 Z367 71),Z1225,Z2368,Z3599⟩,⟨Z571,Z1590,Z2632,Z3823⟩,⟨Z795,Z1850,Z2807,(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z87,Z1087,Z2227,Z3322⟩,⟨Z451,Z1384,Z2409,Z3651⟩,⟨Z635,(R Z1629 u64 64),Z2663,Z3875⟩,⟨(R u65 Z856 65),(R u37 Z1911 37),Z2869,Z4106⟩⟩,⟨⟨Z184,(R u7 Z1137 7),(R u124 Z2261 124),Z3390⟩,⟨(R Z492 u90 90),(R Z1497 u125 125),(R Z2461 u64 64),Z3712⟩,⟨Z704,Z1750,Z2692,(R (R Z3962 u26 26) u90 90)⟩,⟨Z906,Z2028,(R u121 Z2944 121),Z4145⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1193,Z2332,Z3458⟩,⟨Z535,(R Z1548 u90 90),(R Z2567 u58 58),Z3762⟩,⟨Z758,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2767,(R (R Z3999 u26 26) u90 90)⟩,⟨Z950,Z2135,(R u61 (R u57 Z3116 57) 61),Z950⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1018 u92 92),Z2198,(R u128 (R u124 Z3295 124) 128)⟩,⟨Z386,(R u121 Z1274 121),Z2373,Z3613⟩,⟨Z583,Z1595,(R Z2644 u123 123),Z3827⟩,⟨Z802,Z1867,Z2815,Z4042⟩⟩,⟨⟨Z158,Z1107,Z2234,Z3333⟩,⟨(R Z465 u26 26),(R (R Z1391 u92 92) u123 123),(R Z2432 u103 103),Z3656⟩,⟨Z664,(R u128 Z1641 128),Z2677,Z3879⟩,⟨Z868,(R u101 Z1932 101),(R Z2881 u64 64),Z4112⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1163 71),Z2267,Z3413⟩,⟨Z497,Z1503,(R u121 Z2523 121),Z3718⟩,⟨(R u7 Z722 7),Z1754,(R u101 Z2729 101),Z3973⟩,⟨Z917,Z2050,(R u124 (R u121 Z2975 121) 124),Z4149⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1200,Z2341,Z3509⟩,⟨(R Z544 u67 67),Z1558,Z2590,Z3776⟩,⟨Z770,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2784,Z4012⟩,⟨Z961,(R (R Z2141 u41 41) u58 58),(R u61 Z3167 61),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1022 u92 92),(R Z2217 u123 123),(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u65 Z418 65),(R u121 Z1280 121),Z2379,Z3617⟩,⟨(R Z596 u92 92),Z1604,Z2648,Z3831⟩,⟨Z810,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2843,Z4048⟩⟩,⟨⟨(R Z163 u3 3),Z1120,Z2250,Z3353⟩,⟨Z477,Z1400,Z2442,Z3663⟩,⟨Z678,Z1724,(R u124 Z2682 124),Z3883⟩,⟨Z880,(R u101 Z1937 101),(R u128 Z2887 128),Z4135⟩⟩,⟨⟨Z258,(R u71 Z1171 71),Z2276,Z3427⟩,⟨Z509,Z1516,(R Z2537 u97 97),Z3724⟩,⟨(R u71 Z739 71),(R Z1759 u97 97),(R u101 Z2745 101),Z3979⟩,⟨Z926,(R Z2061 u103 103),(R u128 (R u124 Z3089 124) 128),Z4156⟩⟩,⟨⟨(R u7 Z340 7),Z1209,Z2345,Z3515⟩,⟨Z549,Z1563,Z2594,Z3783⟩,⟨Z775,Z1831,Z2795,(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z969 u67 67),Z2164,(R u128 Z3199 128),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1060,(R Z2222 u123 123),(R u128 Z3314 128)⟩,⟨Z436,(R (R Z1364 u25 25) u59 59),Z2388,Z3632⟩,⟨Z626,Z1611,Z2654,Z3866⟩,⟨(R u65 Z843 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2857 u103 103),Z4072⟩⟩,⟨⟨Z180,Z1125,Z2256,Z3382⟩,⟨(R Z487 u90 90),Z1487,(R Z2456 u64 64),Z3670⟩,⟨Z699,Z1732,(R u124 Z2688 124),Z3945⟩,⟨Z894,Z1957,(R u121 Z2933 121),Z4140⟩⟩,⟨⟨Z287,Z1182,(R u101 Z2317 101),Z3436⟩,⟨Z523,Z1534,(R (R Z2563 u49 49) u58 58),Z3758⟩,⟨(R u71 Z746 71),Z1765,Z2755,Z3992⟩,⟨Z944,(R u121 Z2102 121),(R u61 (R u57 Z3106 57) 61),Z4163⟩⟩,⟨⟨(R u71 Z362 71),Z1215,Z2361,Z3575⟩,⟨Z560,Z1582,(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨Z785,Z1843,Z2799,(R (R Z4028 u26 26) u90 90)⟩,⟨Z994,Z2168,(R u61 Z3225 61),Z994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1565780 ok1565780)
