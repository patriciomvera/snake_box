import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 1548349) (lf 1080992019110461608) (lf 16912679036)) (node (lf 100615985504407) (lf 117111747322053) (lf 974899) (lf 131954281152576)) (node (lf 88858040197222780681601030) (lf 53331750363153) (lf 3244303) (lf 131956697071716)) (node (lf 16040452267) (lf 1843297) (lf 3359091) (lf 16040452267))) (node (node (lf 319495) (lf 139101174472891) (lf 139104396091627) (lf 139649252048936)) (node (lf 2080595991) (lf 48933166964805) (lf 2072763) (lf 16912449603)) (node (lf 128104447402149) (lf 14765695172) (lf 3391797) (lf 128104447402149)) (node (lf 132504104607919) (lf 13134568226422340206628) (lf 3473789) (lf 132504104607919))) (node (node (lf 110512261177481) (lf 106115691372719) (lf 9298226494919463764140) (lf 109963377180726)) (node (lf 123708011454609) (lf 876635) (lf 140203773386943) (lf 14362001487)) (node (lf 32438613270563) (lf 6510288983) (lf 3227975) (lf 32438613270563)) (node (lf 3959840803) (lf 131407143297191) (lf 1105999) (lf 3959840803))) (node (node (lf 3288473609) (lf 106115557171361) (lf 7584211025) (lf 14228602938)) (node (lf 125905424130211) (lf 15906513101) (lf 3162371) (lf 15436775526)) (node (lf 8707709976289488486564) (lf 1135030266232520908) (lf 3514795) (lf 8707709976289488486564)) (node (lf 4362543159) (lf 7047258185) (lf 17046757502) (lf 4362543159)))) (node (node (node (lf 1335431) (lf 8389107771) (lf 7449960547) (lf 105564391079976)) (node (lf 7896026205551422750854) (lf 125907571875973) (lf 1666396739890462770) (lf 13423370312)) (node (lf 127005875314855) (lf 132506252353741) (lf 3211543) (lf 138553901154406)) (node (lf 8781505959783715651750) (lf 123709958095056) (lf 3252619) (lf 8781505959783715651750))) (node (node (lf 1368199) (lf 35738356244535) (lf 139104127639725) (lf 13892943916)) (node (lf 10805829783) (lf 99135754527527676485877828) (lf 1925307) (lf 13422420040)) (node (lf 128105521160359) (lf 1761367) (lf 3522869) (lf 128105521160359)) (node (lf 106114751766673) (lf 130307497435301) (lf 1245319) (lf 106114751766673))) (node (node (lf 112711552868493) (lf 140200686117023) (lf 69826438291503) (lf 117659958689846)) (node (lf 11476967587) (lf 1794253) (lf 1040497) (lf 15301640271)) (node (lf 129204361732267) (lf 6241869851) (lf 3195211) (lf 129204361732267)) (node (lf 30239992635415) (lf 1071984270166769830) (lf 14362001415) (lf 30239992635415))) (node (node (lf 11879456905) (lf 869299194305052832) (lf 132507192074449) (lf 131953878499386)) (node (lf 125905424130181) (lf 13758931085) (lf 3252619) (lf 123159664394326)) (node (lf 1433647) (lf 105784551419033653416149022) (lf 3506533) (lf 1433647)) (node (lf 3825655849) (lf 7047028777) (lf 12886147136) (lf 3825655849)))) (node (node (node (lf 873787397950718084) (lf 4362575917) (lf 1958123) (lf 13892911144)) (node (lf 87971199107208) (lf 1630279) (lf 974903) (lf 1736899)) (node (lf 6715398561535624495238) (lf 132505178546321) (lf 3227943) (lf 139654889193596)) (node (lf 26941055115281) (lf 123709823778976) (lf 3473785) (lf 26941055115281))) (node (node (lf 1188972292932182022) (lf 69823216672815) (lf 139104396091597) (lf 125355869110316)) (node (lf 14966579351) (lf 128107132035271) (lf 16980484285) (lf 123158724870216)) (node (lf 6789194545579406164104) (lf 103367511432038939215151174) (lf 3473719) (lf 6789194545579406164104)) (node (lf 132504104607913) (lf 129757741613220) (lf 12214919222) (lf 132504104607913))) (node (node (lf 9961593105864873607174) (lf 140200551833759) (lf 132507192090799) (lf 131953610063926)) (node (lf 3020202019) (lf 1794243) (lf 8523751489) (lf 16107823216)) (node (lf 1053944579064422562) (lf 1810525) (lf 3195219) (lf 1053944579064422562)) (node (lf 93696104703966975552176150) (lf 7047274597) (lf 15301640199) (lf 93696104703966975552176150))) (node (node (lf 14027202705) (lf 581699) (lf 132506789224625) (lf 109964048269376)) (node (lf 1026915284114751620) (lf 647239) (lf 3350935) (lf 138552827412566)) (node (lf 3154468903) (lf 123710025195679) (lf 3424615) (lf 3154468903)) (node (lf 106115288719513) (lf 132506789404873) (lf 1245263) (lf 106115288719513)))) (node (node (node (lf 13221798021) (lf 8389107757) (lf 62129722662957) (lf 125355600674856)) (node (lf 101165808427144) (lf 7896134315035445444742) (lf 1693418338057388088) (lf 15033983072)) (node (lf 89464347826474012186542088) (lf 8855446076609906966672) (lf 3244331) (lf 89464347826474012186542088)) (node (lf 106114751783085) (lf 6913024035) (lf 3219847) (lf 106114751783085))) (node (node (lf 92919001325701) (lf 106115691405495) (lf 139104127590573) (lf 102266795671606)) (node (lf 123708011454623) (lf 1044949476249747592) (lf 8523735135) (lf 138551887888456)) (node (lf 8560118009301034123400) (lf 14899929238) (lf 3244351) (lf 8560118009301034123400)) (node (lf 450611) (lf 108203214782563847118798886) (lf 1597575) (lf 450611))) (node (node (lf 1433759) (lf 106115691421873) (lf 140203773485287) (lf 13087752250)) (node (lf 6778331173) (lf 7315529805) (lf 8389533761) (lf 17047347326)) (node (lf 130304812884139) (lf 123709890928845) (lf 3277145) (lf 130304812884139)) (node (lf 101167352037526) (lf 7047274537) (lf 16107233392) (lf 101167352037526))) (node (node (lf 1252030385236402182) (lf 1630403) (lf 1085498367919390896) (lf 117660629778496)) (node (lf 30239724216359) (lf 1695943) (lf 3211529) (lf 131956428636256)) (node (lf 11879702695) (lf 140202699612375) (lf 3285391) (lf 11879702695)) (node (lf 1531963) (lf 132506789388457) (lf 15033630816) (lf 1531963))))) (node (node (node (node (lf 1204357) (lf 4362575931) (lf 1049465172316979368) (lf 17046896766)) (node (lf 118208171548823) (lf 125907840344261) (lf 811091) (lf 138551351017536)) (node (lf 100616656707747) (lf 101553901350691461298487312) (lf 3260687) (lf 138553766936676)) (node (lf 12819226791) (lf 123710025212113) (lf 3391859) (lf 12819226791))) (node (node (lf 581639) (lf 139101174472877) (lf 132507057873069) (lf 105564659515436)) (node (lf 4228112411) (lf 40136939708425) (lf 2089195) (lf 16913031292)) (node (lf 101716705222823) (lf 1802453) (lf 3424565) (lf 101716705222823)) (node (lf 106114751766697) (lf 13134550210374361710628) (lf 3383707) (lf 106114751766697))) (node (node (lf 110512261243017) (lf 106115691372703) (lf 9298240007367613317292) (lf 12214460470)) (node (lf 1335331) (lf 12175328519692063703106) (lf 140203706269886) (lf 14362992726)) (node (lf 58827831877675) (lf 5973401673) (lf 3260743) (lf 58827831877675)) (node (lf 499749) (lf 130857454854342) (lf 1695879) (lf 499749))) (node (node (lf 5435957257) (lf 106115557105825) (lf 132507192107241) (lf 117660227125306)) (node (lf 125905692565667) (lf 14027432077) (lf 3195139) (lf 16107864176)) (node (lf 8707655931444491223180) (lf 1135028616763703500) (lf 3375461) (lf 8707655931444491223180)) (node (lf 3825655849) (lf 7047258153) (lf 11275534376) (lf 3825655849)))) (node (node (node (lf 1335443) (lf 4094124077) (lf 7449960491) (lf 13087604776)) (node (lf 88520954929289) (lf 125908377247941) (lf 1040503) (lf 647235)) (node (lf 100617059360931) (lf 132505178579089) (lf 3277079) (lf 139653412798566)) (node (lf 1450033) (lf 123709958095008) (lf 3375481) (lf 1450033))) (node (node (lf 1630343) (lf 34638576148527) (lf 139104396091621) (lf 14228488236)) (node (lf 12819112095) (lf 99135754491495030974873608) (lf 2072701) (lf 13893173320)) (node (lf 97318121808009) (lf 48934106587159) (lf 3359031) (lf 97318121808009)) (node (lf 132504104607917) (lf 129757943210180) (lf 11275395112) (lf 132504104607917))) (node (node (lf 112159850864772) (lf 140200551866551) (lf 110621361578709332567638062) (lf 123157516910646)) (node (lf 11476983971) (lf 1925325) (lf 1040481) (lf 15302516836)) (node (lf 129205167055019) (lf 14967087323) (lf 3293515) (lf 129205167055019)) (node (lf 34638307581975) (lf 130857387475110) (lf 14362402902) (lf 34638307581975))) (node (node (lf 14026940553) (lf 869299194036617376) (lf 132507192074417) (lf 138550948364346)) (node (lf 125905692565637) (lf 15906611405) (lf 3260675) (lf 125358687682646)) (node (lf 3288719399) (lf 105785658228184424664121374) (lf 3539301) (lf 3288719399)) (node (lf 532537) (lf 132506789404901) (lf 1245251) (lf 532537)))) (node (node (node (lf 9463472261) (lf 532541) (lf 1941613) (lf 14228455464)) (node (lf 101165808427158) (lf 56630687899719) (lf 8523800631) (lf 14362001475)) (node (lf 8486322024707295297670) (lf 132506252353681) (lf 3375401) (lf 8486322024707295297670)) (node (lf 62125695672361) (lf 6913040483) (lf 3506553) (lf 62125695672361))) (node (node (lf 1188989885118226438) (lf 69823216672799) (lf 139104396091565) (lf 131952938975276)) (node (lf 14966841503) (lf 1044949476249747652) (lf 16980353213) (lf 125357748158536)) (node (lf 8560118009301034123428) (lf 103367511405016791359471638) (lf 3522871) (lf 8560118009301034123428)) (node (lf 132503030800529) (lf 1062977070777794724) (lf 12483354682) (lf 132503030800529))) (node (node (lf 1302673) (lf 9371806279240076607646) (lf 140203907735783) (lf 138550679928886)) (node (lf 6778298403) (lf 1925315) (lf 1024113) (lf 16912449615)) (node (lf 1417261) (lf 123709890978005) (lf 3342675) (lf 1417261)) (node (lf 105015642742935) (lf 57731273498697) (lf 15301927012) (lf 105015642742935))) (node (node (lf 7674638256168252833928) (lf 680003) (lf 1085498367919587536) (lf 12885549120)) (node (lf 1026915284316102788) (lf 778319) (lf 3449251) (lf 139652339056726)) (node (lf 7449468971) (lf 140202833862871) (lf 3457383) (lf 7449468971)) (node (lf 101717107875993) (lf 132506789404841) (lf 1695896) (lf 101717107875993)))) (node (node (node (lf 882795696314450053) (lf 1024061) (lf 68726792429645) (lf 126455112319016)) (node (lf 3959676955) (lf 8486430125394151096454) (lf 2089213) (lf 15302418532)) (node (lf 89464347826477860678582280) (lf 6107619411) (lf 3309867) (lf 89464347826477860678582280)) (node (lf 132503030849709) (lf 1876069) (lf 3391869) (lf 132503030849709))) (node (node (lf 110511187370117) (lf 106115691405487) (lf 130307497500845) (lf 105565330604086)) (node (lf 106113677861009) (lf 1044949476249731208) (lf 8523735103) (lf 139651399532616)) (node (lf 8560118009301034107016) (lf 14430027926) (lf 3277119) (lf 8560118009301034107016)) (node (lf 483379) (lf 108203214755541699262988326) (lf 13422362631) (lf 483379))) (node (node (lf 1695919) (lf 106115691421857) (lf 8855513644349823500462) (lf 109963645616186)) (node (lf 6778363941) (lf 6241755205) (lf 925793) (lf 14363033686)) (node (lf 130304812884133) (lf 139103322218709) (lf 3244383) (lf 130304812884133)) (node (lf 855785096552431766) (lf 57731273269289) (lf 16912449543) (lf 855785096552431766))) (node (node (lf 1252047977422446598) (lf 1613893) (lf 1085498367650955440) (lf 123158187999296)) (node (lf 56628003282983) (lf 1827023) (lf 3227913) (lf 138553498501216)) (node (lf 12819243183) (lf 140202699579551) (lf 3309935) (lf 12819243183)) (node (lf 11584834534455804051498) (lf 128108474212521) (lf 15302066276) (lf 11584834534455804051498))))) (node (node (node (node (lf 1335429) (lf 4094124077) (lf 1925227) (lf 94569274638376)) (node (lf 118209782161559) (lf 125908377215173) (lf 811059) (lf 139650862661696)) (node (lf 100617059377319) (lf 123709085556937) (lf 3293455) (lf 139653278580836)) (node (lf 16040452263) (lf 123710025212065) (lf 3473779) (lf 16040452263))) (node (node (lf 1122439) (lf 138551150198956) (lf 139104127639781) (lf 13087637548)) (node (lf 4228112407) (lf 48933166964745) (lf 2089179) (lf 17046683715)) (node (lf 97318121824393) (lf 1745092) (lf 3473717) (lf 97318121824393)) (node (lf 97318390276241) (lf 13134568226422339960868) (lf 3441023) (lf 97318390276241))) (node (node (lf 7379382255801213173892) (lf 140200686117047) (lf 1957999) (lf 13893025846)) (node (lf 2886000675) (lf 1695949) (lf 1040509) (lf 15033172047)) (node (lf 10994736874783114616866) (lf 6510288969) (lf 3375433) (lf 10994736874783114616866)) (node (lf 1387141674337452068) (lf 130857454854310) (lf 1736711) (lf 1387141674337452068))) (node (node (lf 14026940557) (lf 869299194305118384) (lf 132507192107217) (lf 123157785346106)) (node (lf 95119098552453) (lf 14832738501) (lf 3219847) (lf 16913170556)) (node (lf 8707709976289488486540) (lf 1826911) (lf 3391845) (lf 8707709976289488486540)) (node (lf 466999) (lf 7584161865) (lf 12215058486) (lf 466999)))) (node (node (node (lf 1597587) (lf 68723570860077) (lf 16040960235) (lf 109962437656616)) (node (lf 101715631349911) (lf 125908377182341) (lf 974951) (lf 1597519)) (node (lf 127005875298467) (lf 132506252353737) (lf 3178789) (lf 138554572243056)) (node (lf 26941189365801) (lf 1013431976714698912) (lf 3408249) (lf 26941189365801))) (node (node (lf 1122313) (lf 34638576148511) (lf 132507057823949) (lf 117659287601196)) (node (lf 14966595743) (lf 99135754527523827993837576) (lf 8389500989) (lf 14228717640)) (node (lf 128104984289445) (lf 52232775721031) (lf 3408183) (lf 128104984289445)) (node (lf 132503030833297) (lf 129757943210148) (lf 11543830572) (lf 132503030833297))) (node (node (lf 112161729937549) (lf 140200551866527) (lf 132507192090855) (lf 125356540198966)) (node (lf 1351717) (lf 1794255) (lf 1040449) (lf 15436734566)) (node (lf 1053944579064430763) (lf 1810651) (lf 3342667) (lf 1053944579064430763)) (node (lf 93696104730989123407855654) (lf 1908841) (lf 15033171975) (lf 93696104730989123407855654))) (node (node (lf 11879587985) (lf 869298094524989600) (lf 132507057856721) (lf 139650460008506)) (node (lf 774711505958748292) (lf 15906480269) (lf 3293443) (lf 126458199326806)) (node (lf 4228259887) (lf 123710025195735) (lf 3359079) (lf 4228259887)) (node (lf 466985) (lf 128108608659657) (lf 1597592) (lf 466985)))) (node (node (node (lf 11074084997) (lf 8389140541) (lf 68726792478821) (lf 117659019165736)) (node (lf 101165338640520) (lf 98530627489893313900199942) (lf 7986798679) (lf 14362894422)) (node (lf 1384489) (lf 8265082710607389065360) (lf 3457321) (lf 1384489)) (node (lf 91882494649641645491191824) (lf 7181475939) (lf 3539321) (lf 91882494649641645491191824))) (node (node (lf 84122371432581) (lf 96114251527134608856825886) (lf 132507057627309) (lf 138550008840236)) (node (lf 106113677910169) (lf 936859236700815496) (lf 139104060407996) (lf 126457259802696)) (node (lf 8560081976655523119240) (lf 103367511432038939215052822) (lf 3359035) (lf 8560081976655523119240)) (node (lf 132504104607889) (lf 1892455) (lf 12885426183) (lf 132504104607889))) (node (node (lf 1433745) (lf 1581121) (lf 132507192058031) (lf 139650191573046)) (node (lf 3020234789) (lf 1053962173398220994) (lf 1024097) (lf 16913129596)) (node (lf 59926403964965) (lf 139103322218715) (lf 3359063) (lf 59926403964965)) (node (lf 104465954168998) (lf 57731273498665) (lf 15436144742) (lf 104465954168998))) (node (node (lf 1237015) (lf 811075) (lf 1085498367919587504) (lf 13893107776)) (node (lf 1368103) (lf 909391) (lf 3482023) (lf 125359358771296)) (node (lf 7449468967) (lf 123710025162911) (lf 3539303) (lf 7449468967)) (node (lf 106115288604825) (lf 128108608430249) (lf 1736856) (lf 106115288604825)))) (node (node (node (lf 73735) (lf 8389107757) (lf 68726792429613) (lf 131952670539816)) (node (lf 6107389979) (lf 8486466157489704943750) (lf 2072811) (lf 15436636262)) (node (lf 89464347826477860678565896) (lf 1522266157846519874) (lf 3309873) (lf 89464347826477860678565896)) (node (lf 106114751783081) (lf 59930162520101) (lf 3416479) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 106115691405471) (lf 139104127393965) (lf 12214362166)) (node (lf 123705863905425) (lf 647245) (lf 14093884494345342271550) (lf 1736783)) (node (lf 1400875) (lf 122060220711062) (lf 3547567) (lf 1400875)) (node (lf 417827) (lf 108203214782563847118569510) (lf 13422878792) (lf 417827))) (node (node (lf 927837191354318982) (lf 106115691389105) (lf 9372022478413690945710) (lf 12482895930)) (node (lf 10773348923201055662114) (lf 14027432133) (lf 925761) (lf 15034122336)) (node (lf 130304812884109) (lf 139103322218701) (lf 3318163) (lf 130304812884109)) (node (lf 104465886920854) (lf 7584161893) (lf 16912539772) (lf 104465886920854))) (node (node (lf 100615582834835) (lf 55530505183301) (lf 1085497268139327664) (lf 125357211287616)) (node (lf 56628540153895) (lf 1958095) (lf 3162383) (lf 139653010145376)) (node (lf 11745452199) (lf 8265145767599913156766) (lf 3342703) (lf 11745452199)) (node (lf 11584834534455804051482) (lf 132506789159081) (lf 15436284006) (lf 11584834534455804051482))))) (node (node (node (node (lf 1597573) (lf 499771) (lf 7315742763) (lf 100066832859176)) (node (lf 7895918115861830975622) (lf 117111478853765) (lf 679987) (lf 13422362691)) (node (lf 127005338443943) (lf 132505178579145) (lf 3326223) (lf 131956831289446)) (node (lf 16040583343) (lf 123710025113761) (lf 3506547) (lf 16040583343))) (node (node (lf 1237127) (lf 1564735) (lf 130307900350637) (lf 11543371820)) (node (lf 6375596055) (lf 48933166948361) (lf 2089147) (lf 17047249022)) (node (lf 101716168335497) (lf 14765695172) (lf 3506485) (lf 101716168335497)) (node (lf 132503030833321) (lf 128108474179749) (lf 1245191) (lf 132503030833321))) (node (node (lf 7379454313395251101828) (lf 140200686117039) (lf 69826438324327) (lf 14228570166)) (node (lf 11208532131) (lf 1679555) (lf 8523849793) (lf 15034081376)) (node (lf 96218878664867) (lf 1549291054346977352) (lf 3490121) (lf 96218878664867)) (node (lf 1499191) (lf 127558852591782) (lf 1736839) (lf 1499191))) (node (node (lf 10805715081) (lf 869299194305118368) (lf 132507192107185) (lf 125356808634426)) (node (lf 125905692598437) (lf 15906480325) (lf 3227907) (lf 17047388286)) (node (lf 8707709976289488437388) (lf 53332690001951) (lf 3457381) (lf 8707709976289488437388)) (node (lf 4362543159) (lf 7584161833) (lf 12483493946) (lf 4362543159)))) (node (node (node (lf 1597603) (lf 8389107771) (lf 1941739) (lf 11274936360)) (node (lf 828750302635278472) (lf 8412634141899923931268) (lf 974935) (lf 1736771)) (node (lf 127005875364007) (lf 123709085524113) (lf 3211559) (lf 139654083887216)) (node (lf 35737416605737) (lf 123709957996704) (lf 3449251) (lf 35737416605737))) (node (node (lf 40134926016521) (lf 69823216705591) (lf 132507057823917) (lf 123156845821996)) (node (lf 12819095703) (lf 99135754527527676485877768) (lf 1711436585126035516) (lf 117661166649416)) (node (lf 128105521160329) (lf 48934106488855) (lf 3424567) (lf 128105521160329)) (node (lf 106114751733905) (lf 127558718357668) (lf 12214255623) (lf 106114751733905))) (node (node (lf 112161729912964) (lf 140200551833775) (lf 140203907735787) (lf 126456051843126)) (node (lf 2751766563) (lf 1925327) (lf 8523751521) (lf 16107044943)) (node (lf 1053944578930204834) (lf 1827035) (lf 3178833) (lf 1053944578930204834)) (node (lf 93696104730989123407855638) (lf 62129454243941) (lf 15033491552) (lf 93696104730989123407855638))) (node (node (lf 14027071633) (lf 565315) (lf 132507057856689) (lf 13087801408)) (node (lf 1026915284316102818) (lf 663631) (lf 3326211) (lf 131955757547606)) (node (lf 7449485359) (lf 140202833862875) (lf 3408231) (lf 7449485359)) (node (lf 106115288719529) (lf 128108608659625) (lf 13423018056) (lf 106115288719529)))) (node (node (node (lf 13221568645) (lf 499757) (lf 59930565189677) (lf 123156577386536)) (node (lf 828750302635278472) (lf 127008023060679) (lf 7986798647) (lf 15033172035)) (node (lf 89464347826477860678582308) (lf 8855378520966094717072) (lf 3522857) (lf 89464347826477860678582308)) (node (lf 97318524526761) (lf 7181492323) (lf 3187075) (lf 97318524526761))) (node (node (lf 92918464454789) (lf 96114251527134608588390430) (lf 139104127590605) (lf 139649520484396)) (node (lf 123705863954585) (lf 1044945627757707400) (lf 2089087) (lf 131954818023496)) (node (lf 8560118005452542083208) (lf 14899929286) (lf 3391803) (lf 8560118005452542083208)) (node (lf 7084346957107568115856) (lf 108203214782563847118798918) (lf 12886007872) (lf 7084346957107568115856))) (node (node (lf 1695889) (lf 106115691421881) (lf 140203907735727) (lf 105565599039546)) (node (lf 55528357437477) (lf 1679437) (lf 1024065) (lf 17046683727)) (node (lf 130304007577771) (lf 139103053766869) (lf 3490135) (lf 130304007577771)) (node (lf 104465954168982) (lf 7047274569) (lf 16107044871) (lf 104465954168982))) (node (node (lf 47832447049751) (lf 1614019) (lf 8892402629997261095088) (lf 14228652096)) (node (lf 30239321546787) (lf 1712335) (lf 3547567) (lf 126458870415456)) (node (lf 7449600047) (lf 140202833862815) (lf 3244399) (lf 7449600047)) (node (lf 101717040758936) (lf 132506789388489) (lf 14362542166) (lf 101717040758936)))) (node (node (node (lf 188423) (lf 106115557187757) (lf 132507057873125) (lf 138549740404776)) (node (lf 761883) (lf 1646665) (lf 2072795) (lf 16107724912)) (node (lf 92919941079177) (lf 14765695172) (lf 3375413) (lf 92919941079177)) (node (lf 132503030849705) (lf 13134568226422340206660) (lf 3441021) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 140200686117051) (lf 9298240007368016167084) (lf 13087719478)) (node (lf 123708011454617) (lf 745549) (lf 17114587327) (lf 1736911)) (node (lf 32438747504683) (lf 53332287348809) (lf 3178821) (lf 32438747504683)) (node (lf 3959873587) (lf 128108608413863) (lf 647175) (lf 3959873587))) (node (node (lf 1187857) (lf 106115691323553) (lf 1974385) (lf 13893058618)) (node (lf 95119098552483) (lf 14832771277) (lf 794689) (lf 15302557796)) (node (lf 6936768500368374268044) (lf 139103053717709) (lf 3342687) (lf 6936768500368374268044)) (node (lf 1515577) (lf 62129454227497) (lf 17046683655) (lf 1515577))) (node (node (lf 118207768879251) (lf 1459221259950268482) (lf 974947) (lf 126456722931776)) (node (lf 56628540203047) (lf 1712209) (lf 3211535) (lf 126459138850916)) (node (lf 12819226795) (lf 9371950412022486253726) (lf 3482023) (lf 12819226795)) (node (lf 11584825526706189451290) (lf 1080992019110461640) (lf 16107372656) (lf 11584825526706189451290))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145a282c59d0a0914de2ce85368aa715842ab45478ac2151a2a8c57f0ae512262c284888a97161c24445058b06122218ec553063914062a8831c8587152c16140518a0a014227ec4fd00a113b62808050800313b400044eb89d600023b7c1f30edd1e5e3ef87e88e3f09dc38f477986b21de23c3c3590f791d160fa87448f0b0f443c3477f84f21e12101c1eb04051d660df877e889707bc3ac41018042040203cc01f00f10c76139831c86d70bd4225436985e60da213fc2f306d500ce137827e803b00740194031803a00c214ac02305290c0e177830280f7007c03d473f85f61e5a023c025008d01160128044862f0bdc18b431585ee0c5218cc2f70631021e01380868113009c044417d82fa1cfa22dc2fd08b504460148110822700a4089428f84ee0a3a1bfc2fb06fd0df617d837c853b09e414e429984f20a6222ec2fd08b90a6e13c829a905f0e4c1dc482d848a09aa3e7c37307151d6e14b83c28b470a5c3e744e38002138c2844037806e04c229ac3e307ce1c02286c445077113862d1853480db01b43ad40dd8002037427085970a1920ae1f4849890530dcc18683888b03168c2c04827835a066c02e4825807a0262411c4d3098a1c3a410c1ed0bc5207e042833c903b010c04c481b85be0bac23c43b3885e0eca40cc23f0985205e22984748a070bec17b838e846b08d428180508f6f122c3db481581b218c2409c1b90f41204624784910c911ff621a84788fd31fa43fe480f83ca1792406c21f047e09a2405c3f108a611ea404c44f084611e2403c1f504d920160dc81e509220f8c06c85548e5b089c39645158a2a045a401c07f06711dbe0eb81d501021dba400c1ed0e851ffe08281d48ffb11ec23e82eb081a0b523fdc0af00b91fe61a583368f63122c3d847f785ca0b7c15947f58486090402e47f383ca07b430347f185fa0bec32286110d9a130c11387a08fdf159c27981c48fdb036c06a86188fd706e43a146b58d6a0fa41eb861a8fd309dc13c82b28d6b1ad43064755835e1d523f3c24f04a201723f2c085012d1f8e079858a8fc300f403947df85fa0bdc23d47dd87ee0eaa38dc1b104d5196625386590e3514fe29f859709c200023edc1e50c751f66021813889f7162427d47d788a60f0a3afc1ef0ebd1f56206847a87bf03641ef811c8fa706e40e847d189be1a12180c301055d02ae0ec81d7030602aa2b3c485095e159c1d047cf80860ada3abc1b90f3114563ab85148f9b0a4c1dd47cb8352066402e45a1888a11e22b3c5a10acd13fe27f80508f930b7423e47c787260eda3e2c27b063d1de605f87bc8e5f126c36c849d0d4e1b9c39787950ef11f0e24d87c18dce127435386d90e5e0c8a2aac55509311efe34284df0df91ef61c882dd063d1d9e3b3851489eb13d428a47358e6a12623ddc10903a91ee61f583ac8f6f124432a47b5805a04723d9c08503ad1ec6246870a8ec31d8410147af87ae12623d6c08b02611eae08181d48f530a2c1d847a781f208ac0e6452382fa032c0a844f38a4613cc2cf84ae8f4b08140dd87428f4702140ec47a1892e03f40e6479f892207941a284988f3b007c01081d08f370f5407e81168eef03f41ed81188e3f1ddc17287788aab1c7c0e240f38b461552077c0ef000a03ca3ccc219038914ee05d81af03ea09aa281c5030af214ea3cbc0ad00da01723cac28b063d1e4e14283ed075d1e4604183388f1f020402e419f833e01723c6c41f07551e2e01d8287056d1e260da81a100b9080e0dd820303891e1e1c983a089c716642714785853a0fd414c4777896a1084218877680c70ab403182a88f070e8c3c0c73303891dfe249822f039d1df605f826c8ef70a141d5423d847608f23bcc49d0eef127c16a4775848e092402e47738272031c09d47718472075a3b7c10500b91db610882150c691dae21583ac8ed309440eb4137821204da2a1c5790a851d9e27a85908b4315fc2d04765850a0eba3b1c39307a20e8a3b0c73307450bb60af816105da012a11ec23d00b91d7e082875d8482076a3adc17b015702ac02e4759833a041409c475789ea1492390c2f705f20ae22b2c7210ac91d560ce805c8ea716742b240f1827604e406380f08ea302fc04846238c46068c0d386808c47188c0d886328d231a4400845b38cb216cc008474f8cfa02fc37a474d836211d23a5c1b108f5152602882c309fe16642a4458f84f60c922b8c35b064514ce2c7857089ef13dc29947498a56162a297c58f0a5d1d1e07e83b88a5313dc29446b587b21ad2393c2450e4d16062c084888e8b06c405a826a8a0f125c1dc848503a113c602884f10a0d1d0e06a81c48e83036c0e2473f8196044a39ec0b901820172393c1f5049206c402e803d0e4d1cee21783ac8e7306e40e6473781b207120b3c16702ca03240a8459b8b3a166a39ac4e90b1515b62b1852b8b4615b2274c5a30a55139e00084e909cd1cce29287318afe159a397c35706be0b52396c075039d1cae06d83a08e5307d405d803d011d1c9e09c813b018e044a392c4f30a451c8e18981b308f51536161854d09df000427884ee8e4316742c6471f8b1a14862ce85208e3b014427f84e589ca138c000471b8946129416a471987e6042409c42d385a60042357c71906820d1435747198dd20d0c3584717868217da38ac6db06821b72389c285063d) (ReplayFast.packedGroup 6 0x9b405f836106421afa29ac0d90f021a720f0c1b903c20712046c5350c39021e06c86fe80170434005885103aa023404344e3890a11fc0e6407989c601e23d4c0e308761ea2180c02f0601124e1178492916f011c04842e188f60b8423a48b58e621e12459c44f098515ee028857a916309b413381b50ee91fee20f83ac82f7089c0fd4069804a09b4133817b00d21fea273c0cf09cd228e216841f0efd223e0f881d690af078c06c83930372125c07e81d10a5a14c43a984f50aa2215c1d147b587aa0e4c06c84f50e621a741d1841304f611f415d818b0f69221e22b847490d710d4211877e8a17078c285485d894e128c25285b288870be417e83c8887f10fc165844290af0f6c42b426f84de228a421c02110b90ee624b83b89077125c4214333892a0cca139c273107502ae44e80aa8ec30fbc447401583de0052346c1e5110d00de0d28036850710b4141463188521a3221ec42b10d510a6214843c884b10943b04439887218c22aec6290ab916ce32f85b28b3b00ac2ce429d80560a7214dc02b0535213e36c8007109d22be1468324915b019c02347dd8fba0712455c285064922a61a98359001d213e36c800f001a15ca199c0f30a56213c19948a582122292453c23903a900de0728036914b0fbc1e34015889604140ce88a5002a04ca14cc02b0531229602a804508950f3e06d8419079d1a561e986948f9b0f4c1c987cc914709f42a6456d83b202bc0ea406f88ea11ec170806f0629154e2b683b68a970ccc2a9854a91430a4c2fb489f864a0c8c172828e913b009c01481d89137041412781d49133039409d4815902a0cca44bc0e902750f3e1c983cf07412256021813a8e3f10ac38f83b0912711341e54891821a0762447c0e901c209e41e3488d89b6132437e488b801a003c13c88390b05222606a8606910f06e424885548acb120424285650931221626587c290db12440f281b9042e21b2441c1f5035e06743fa805d110302040ed487f80fa025243ec081012521ee26487c290ef045c3b3c767093121be43b86650996135443745658aca0e8243cc069013121de32b866b0ae2198209bc1f3026d21d602181f3010a0252439c1f30102025a438c6570cd521be335849b0cd921b606d855490d70fac1d54869889a0f12218c4310cc1219e1f587d690cb0a5c3fe4779902a0cc232cc73d08ae11e41c384c287731e8407e84850771195e262866d09ae195c26a86650cc2197c32c87790bcd218e3c288618aca12623b4c0810ed1217e3a483bc90bb03e407b871c90b713a429581d1077601d442cc2910675215e24b80fd0eee0a8c1dd483190620daa42ac5290389214e06c83a490a304340ee484f89060eda00bc325002e0252426c52b076d1a7606c869c8e6f0a4c1db450b83721cda218c65f0a161084218849f0b65212e0d7826c909317b40e8450b896a127432f83570a15211e215871f075521161ab83228ed7038c07582d28a170d7c2d944eb87f21daa0d9c1d1039a13ac052850b00f5067e0d9819e908703f43d083bd0aa214c2420c35906120e4241fc20104d120f61a9836f07151e3e0f887f503aa075c087878e9067105c419483b863615323fec08506750c2e0d6830b0ff920e61b98336906f0614088483588121602115c22d045613b2419c3950d3520c60ba816f022d1e9e0df87a6902b120c1dd47e987e204341e247dd819e139228ec1bf0f41065628e81948f7b1e742d7477f8daa003c003800d0b2d170635f85c08d131d84344443d886610f40084761885610dc008c6d1001e001c00680108d131c043658431001e001c3444439886610e2318c633085618c221cc4390e011c9e13982750b0115863088007001e00342b0471784461c5a141c2830fb9170600385c08e2f09b413382430f95161633a85848d4f0f2c36646a381aa205234fc5510a491a761c983d507411a6e06b83a08b0f19140078007001a161a34cc49701fa0f5434ac393077516ce00385b28d23088c21984b48d1b18a431984310abb001c2ae4689801a15e22c2c00f001a001c2c240018816000428d81448abb0034007855c8b67003c00685b28b83003c2e0413f827e1c72249c493039919be22c83c28c7f1bd41f18616824f03d40e880750122049c04946258d560d14363460b8e2e17e22f6c5210a5917662f783430bed17562fc83450bdd174e01f831100e5172e0de84e68b8f0bac17383268b8706e40e745c1801a16aa2dec277064d16e612387268b5b07ac3b040118bb200422ccc5cf0b31165e2ee85968b1316a42c445878b62161a2c2c5b70b0916ae2e386908b07172c2c1457f8baa15fa2bcc5d30af115ce2f085728ac316ac2b0455d8b5a15722abc5bd0aad167617c877e85ab170c16a45418b82150213cc02b04f105f6014817c853b0be414e429985f20a6214dc2f905350a56178827105290b562dc82d4801f003c16a4007800e0b52006c00d05a9004634f80108b331a6400845978d4600422c4c5ed0021161e31f80108b0b19bc00845838d2a00422bfc69d002115e634d80108ae71a9c00845618c1600422aec6250021155e34480108a831a3400842d185a2004213cc27900210b1e163801084ef09dc00842c38aba0b0a028c55d00a100062ae800089d715e427545118b12144229ec5890a8114062cc850089fb165c27e45178a7a)) (q (ReplayFast.packedGroup 6 0x163c33d87df0fcf135434147df89361b423bac4df09ae1bea2c7c775042607b408a84df0c7e1bd436e80d908ff163c23f47758da21f7c3ba86768fbf1f7c26f86dc8fbf1b443bac4a30ee91f4626f86e88f1f17a42fa878f0ae21f2e26b86008f1f137c2fc46d189161edc30185e1091e1bcc042878f0da21d760f8876f021e1d723c7c48b0c061edc36881f1091e1bcc3c4c08501251b4624586850da2135c38846d189161b4424586fd09161f423c1c1f30212076a3bec31110150dee13582ed06f6130a3b4c76905d913ee08484fa8eeb0c94191834d0c510a3614680eb07611dbe05d80b500b91d5604287708e7b041c02e473b801a1622390c0930132020c01e805c8af3001c006800f0af1133e00384ce8e3f075c25f83388e33067c38c46ed83e61bb238bc7fd11560a6a376c89d05fa0be236cc365098514fe3148324806714fc019447f88fe12043c14035806a026236ac03f00b91b462b886e68d9b07cc08481d88d97042412281ef03a91b1e22983f3078916761e5859d0789140e1a985028d870fcc22983c88d7f1bc410486628d571b9410486608d4f123424786ec8d470d7c32c469584960772344c629075d19d6251850386b2140c003800d04f20cda32fc007001a003c2c14659801a001c00785988c8b001c0764629851a0a2c16a8625801a003c13b457f801a003c003857e8c230a1c1904605801e155a0b5c52902d50f9e1f483e70d6d00ae013802b067500a6013802903b5044606381108be7114c1e245cb80ea0cea2dcc7ed0d461812034c0e70e75001600280688b6700143aa453d800a22c2281c005115113ee002888289a3001438f44cf800a222a263c0050cb112c60028846892700143c7419f800a067a221c0050e2d001e0028006801b00140064439800a1f2a007c005001d0e8600287f480db001403642fd800a1f9a17dc0050ee90be6002876e85ef001441340ab800a02aa176c0050f110b3e002873c847b001411e42cd800a16e202ec00500b90b16217877a84bf18dc10c871080e301ac038813882d708040e24123887218d4217870c800b001412f816b024619d212fc25f08861b52150c53d0529098e0f2875684bf134c002420d85260cc2101c4e70b9607120dbc2170e8505ee0df81cc8247133c091409f813e12ba0b5c00502d61b6424d84d90da905ae2688004823b036408e415780fa0762002c00502ae1b5426687c282bf007427d84ec82af135c0024045836211e2002c675000a1b4417b82fd02ae1b1c23c815f0daa05ec022415f85f60bf426286d90986097c281415789aa1b5424d84cb0db104a60df849280b7035408b405782d60462022c2f705f612d4131838c800b1b441668413000a045402b8129085e10941f586290daa135c33a81ed05ee0bec26284d504061b64363804500b6197c296820d0b3612bc1a883888253055c33a815f025218a20afc1570cea1b44166842909ae21aa094c2cf058a054c094415782ae126c0af41578daa1354091c1570d8d016e32280450fe206fc32f4057800a1b4409180570d960f8c20982cf05ee0b1417e847b031606ac314844101ae06dc366848d0f0a15ac3a985170b1a07b424c811d00b600b43908624836f0be417e83c282bf1b6426586c700b70bdc17d86bf06b60e2202bc005022a1b44166805b00ae0bdc17e867509ae11ec36a8429036d048e36882cd084a1b541d082f705f60bf426286d908f6130c12f84d50245055e2f980bf0a05048e28186c6819303640f181188027078c40940058da2032421786cb059a10a44358611000a104c09181570d9a080c32282a102be079400980cd0f0a15ac0dc885482bf0bdc17d82fd09ae131426a86750db21b1c261825b071d004e30883a1034e057c02b82ed0026214409842a18da203241668429043621aa091c6d1019210bc36582cd085221ac30884130246080e17d82fd09ae131433a86d9048a130a091c1a705fa0bdc23d83fd0d560fcc36683cd0246080c07a82cd059e0bec162864503ca06e41508739044e130c36c84c7092619d42d9821f04c90a861c9852d0a6213a43a985510b160e7c34a82a10931080e246849104050326064861084071b3408486448193080c07a862908261b4417c82cf05ee0bec16282fd096219d40d880c908f61b2c22083cd07e60ff436686ab07261284246865f01b606ec10287850ac615ac29585290776071414981e50d86191440f85f289631b4416682cf09621b2c34484d7114512c616782c5073604a622084cd0885048e09481230fbd110e24d86d8840718a43688203059e0b1422086d501920e8626b867484071b4416682cf0d12128432f84430cea055c36684130726036c1e883a10ad614a4101444382ae1b3420982f705fa1d2c0d883cd0962197c1c987c30376036c10283a10ad614a40e281df0be61df426586c6829b22d42924005859a016c1678005085212840a6417b86b61afa0abc3f30885054610c80cb83c61faa064c3f903621f7a022c2fb05fa2062002c6d1000a1b5426284a70db1001636a813d05f2016c16782fd0cbe05440a680050192032c0ab815909ae19d4353842f0daa1b2c20981bb041205ec29a8611008a21460fa85f282f71b5410481bb0d96104c0ef80450c22078c34e86450ac613840bd81d4808b0b3402b82c5026204cc1fe828f008a) (ReplayFast.packedGroup 6 0x16de3c9857e821f043c2bf4107820e15fa1e0c3c10afd0efe1df857e821b04342bf445588aa15fa22cc4590afd1136226857e821304242bf42cd876a0b321f9c3f30afd0fbe1f7857e88070ed420143ed87da15fa1f8c3f10afd05f61da817c88b70ed422d4113876a044a1e5c3cb0afd0f261e4857e878b0f142bf43c7878e15fa1e1c3c30afd114e229857e853b0ed414e445d876a1172200c3b508010ffe1da83fe85370ed414d43eb87d615fa012c5e10bba13542e784d7004a16da0a6c1b903ca1d0406d814c879f1d0439983ce8bc3126c2f084cd099616dc01285ce8dc3107c23945a983620fe423e402781aa0f643464025804a009c3a885a88cff21dc03081188bfb0d042aa457f8dc21c242bf87070992221a2bfc89b0dee17f445c867f017e21042bf47098bfa226c37b88b90cfe02fc38484c50e3a1c2a45ec0af012522ee0fa822110a2099c0d7823c917322e426b87088acf107427985670e8522e6266888789361c2a3c3c19b110d1c7644d86f70f0e1c7245ac043010a1f943af876e9163010c0fa813a915309b413381a90479228e0dd82090389227e0fa8850912f00e444b4631820618c2394c1b100fa1d7c3b7826b0e520e8244ec1bb03fd226e26584d50f861c22268c22309a1222e11381ce90d70d2c1b1457f893e12742bf485784da099c12185b28e3b1294251857e89c7107c216800686cf0fc42268474867f0fa424780fd05260cfc40c83bd06ce0e6427181770e39215603f833a8e3b0c0438e485184da099405d823c827f07f40fd809b027d189605d826c88370b7c18a4047808e0262139c31b04e609bc20d407b83a20734052807a8b7b18e40e24281850e0a0431242d585aa003c003800d0b7921361f184988aa700a41c983d50aa61a7228ac0d50372078c07e85150f31211e0dd80db040a07122a7c35b0a9d20de21d8427001920b61a184988013040c004418187f206020eec1dd03aa01d40ef83350fc6126228ec2290a390d3e1a7837c859f06c4416889b059d20be06381d4905302f43b783f49033123c14983d707751cf61a1848d0e921da22bdc2f50af60daa015c373067200ac41c84a30a061f3c414838901520a6c189873d0d8d2046216847c8f7f109c1d646c38c521efa319c1090d8518c6070813283c3036c0f04429885218c4210863286f30de419c47498e921262033c06d00ce04e231cc1b9037618e2125c24b03a915962b285548fbf1994114864a8fa308a432941c18936129c3354141838205040fd44a989521dfa3e6c3fd08f519d6426858a8a9f127433a4519893a0d5a27ec51902890c0e27e854f06051f1e31486590f7f10b41d5478f803209da3c1c50b0bda004a3bcc03901311c7e1eb83d10d65106e20d839e832f125c0cb46d1913a1c7a19fc495067d15560148554832f0f5436840098012065a2d1c3db10ad010602085a28ed312543e6475583e21d52034c3eb00d10b161f582c48b8700a42e1473980521ce21abc35b06ad048e1cd81228ec310cc43546058856228a2adc00d000e18121b4c55b06d11c8e1388275076d1a6e1c983d50d350606217847c82cf06040b3471f8ada067c098402f805e210a38bc3d10f8d1bfe0d286b0867f0cfc1ed82930ef11b5621085c08da303f441746cb81fa04a2353c019056d1a8e284807a86af0d5c3514675893e18a4193464f878e0f0c06388368c37227c00c832487eb0fd43df45b18a1e19f209bc10907de1d8409b43fb80860a141fd82b68b470ff418882b887eb132c1fa450f850a0fdc159447f810a02540498067015506961fb877a832f037c0988197034a01721fac4cd0cf50ab6272850f02010a5e01286d4810f10ac1fb83ac805300a4353848d0922193c2fe80850f62021c0ecc245111d021e01486a7091a124432785fd010e07cc04287fd0536010c04a4087891a00a43708029091a186c0ec86ff010e19fc1f181eb042611fa0ecc029091a1b8424684910052193c2fe87170d4d00a624886d100520ab40ec88110bca181c2d88373052e167432883f503ea02fc3e7838f05be0c5c02a87208b3b0dcc22983f30d8e1c8c26181830f2201721fac1d90922137431d41d987ea04242ce85a3010a07cc0ec45a38da20fd436581090d8e17fc26e85e88b3b0fd4368848f0bee167437785a30cdf091429d86ec8b3b0424229859c8b47123c2c7c4dd0cf10fd615680290da2123c2f188190c290ab624882ad0fbe222a156c7df00521b441fa88470b1e021412287830c3e135430b4031855a018c01843f58fbe123c4284297852e010c1fa85a30cde0ae416e858706f20cda2c7c029091e1e3c04286cd0c12137c30b4017810a1ff400b827880531b44247858f10aa1f7c33a82450fa207c405f802904d61da438f883d8de2134c37747d18bee18041b984d30fa2130a33ac58f0da2215424888110bca0dcc05f87cf0c8e20f433a471f810a1c7a42ac4910fbe2154445c64b110713543294855891e1f7c42888470b1e1b441228085111d214637484d50de1211e2fc87ed89aa180239dc007001e1cea3e8c4530bfd1e3e3e886788b1f1b44248848f0f1e163c3f68679103218ea3f6c58f0f1e12443ef87ed09ae194a413c30907111fb636887ed10330dcc04283389027128c252800e8feb135c3f8c4dd0e191fb624784d70de11fae26e86ee8b1f))) (q (q (ReplayFast.packedGroup 6 0x1bc32585f90c5e0a6c3fe82390d620f5c00d821909561ba4357829302aa035430b866f08490556014801b09321654294858b0a56155445184850cca05541dd423983da07ac30b866f0cf5055607a824a80df18bc17483c90472118403785f90c2e1b741fc81e50036086401486970b9a0554374829d07f61ac410583d70526164c3468547019a034427284f9006209ec1d743a982ee0daa0aac3f911561ac414d83d70d1a0c8c06687fb064a1fe4314406f8dba0ba41e48617047205542b485d506460c94172822700de19ec1fa822910b901be1fc81b103ea1d1429d826b08360174037847d030a0ea40994569915608e2230c2e90792185c230823889f7131400d446180360d7c1fc837988a6006c26b84a30cf612940d8837884730f2430b862f05d2006c25586f5029a0fcc26b84c50cf61bf40d88453094608e21e4c62f022a118437a863f0791118631782e908c2006c36e84c50dfa128c25287c689e722ac36e44618036086406585210b1a147c27481e5037200a41e6849907921bd41f583f701fa0a6c357843d8b9607421e4c1e50036086406585250e62035420e83a50ace09ec1a8831f0db90ba600d81b789a61be20aac1e5003618bc255815505d206dc06684d30df20f24212c7750cf50f2600d87390792053437a80f503620fe409981f50bf106de00d862f005206e40aa81cf0e720ba41e4814d0dea03d413185210b1a135c33d84d30df206c41fc81b709320f5c35884190bf10de61708658829b086420e814c836f006c26986f907f2006c26986f900ea131437e81b7060f214435741b78362106430583790dba1c4c3cb8307036d10660fa87d88793006c26980f500361be4363835f898a1bf2174c1550e7203d40dc801b0c5e086430b80d501961e8426985250df21cc426286fd05ae1bd431f841d09e60d4402686dc85af0fac2f941558036055433d84ab0ee905560aa86650372006c31782190a5a14843a186170f3203343a086f505621be41fc85f9036207d44588133027600f411e826b00de06143b542b189a6006a0aac01b0c5e08640dc852d0a421e642cd853703f607f40aa809e84731bdc1708440836f128c32c413f90ee042e05a82ec81df0fcc1e4401b8df61b74422801a809b1f141d2401b803617e2022c479056211d200dc88d0c5e224433d86fb0dba00a42e686970d8a011430b81ed01aa06dc43d86f905ae147c292852109c213d4398858d0832006c11382390742199402f81bb040a04fa00dc6f903e2185c3d986af05d2109437a80ef003601f40eb401b803609ec14082870ec6113435a8598803707c421e80f50216045c08c8599031600b4308826b00360d7c05d804c887b07c40ea410b83e203d408581170ed6062c1354425884a0692174c61707b20ba431f44198c2e126441583d90c7e1ac4174c28508790b5e3d282e8836f223431786fb0dba2244022861703da192c0dc81b70df61b74448888d008a185c0f6851f09d21bec2508665111a18bc10284e10372173434b86c50f8604a411780f703f607f40a1849d0cb20b5c04e854c85d3128433240458c5e19ec014832504f6127432c862905020b9c17482dd0dea036c022864b03ca106437c81b108fa12841f986650ec61ccc44940458d620f8413d84fb07261d8c44d85630ad21ba4357852b0a8e0a4c1db82a9088a118402286f889f713ec24980bb0fc1227e10b81c4883306e40f280db07ba10641d2856b0a5221020a0c0bb104904fe0a0813e812f1dac04b488d912219ec37d86dd0d22223244dc87505361ff2348c5190d21223637c849b1119224e0dd820703890d5e1ab832291231bec24d825507e9221e1e683d10ded21de432826504821daa434c2210fad219e1d0826a90cb07c4133826d036a0e8202dc19300b51eee0f987ba90af020402e485185360cea40ac0f30a5620520afc0fd03c606e401481d1002602943cd80c902da01840af476f8fd21dbc05a8438835f06bc3f0443f82a610fa420c2170e8120a6411870c804b009442b4817804a22ea405c02511691fa601288a88faf009444f4729804a1ca23d7c02510510a0601282808f1f00943c7476f804a2142167c025059d019e012806689f7009427d476b804a1dba390c0250e411c6601287188ebb00943ae437b804a0dea2cec0250b3916ce01285b28a7b009429e44c7804a131a39fc0250ed5124e0128492833f00940cf4443804a110a21cc025087109de0128276858f009416343a1804a0e82036c02500d90bf601282fc85f7009417d42f9804a0be217bc02505ed0bb601282ec8db3009439f423d804a08f2166c02505990176012805c84170d0c3d7413f841604fa2d5c08505ab07c404942d386b60c7a168c02504aa0b1c16882d3096e0fd42d5838106ae0b521e3c3f302120f1a0eec6d903b915fe22b824709850d9e1b3857e8d8f1b1c2bf45f38be615fa319c6330afd1eee3dd857e8f7322942bf4137826e15fa327c64f0afd1ec6432857e8f2722442bf44fb89f615fa3bec77d0afd01a6034857e8e331c642bf43b5876a1ec23aec75d0afd16762ce857e8d9b1b342bf400b801615fa162c2c50afd1d6e449857e8e3b1d6c2bf470b90d215fa384c7b90afd10f621e857e8e0f219c2bf4493892615fa37bc8170afd1ad63f4857e8bc30ed435a45dd901615fa2e7c7d70afd) (ReplayFast.packedGroup 6 0x5ae01586d703da07940f5860f0be2190c33786728057077405383930d9206b413f8485085600ac30781790ce6128432e816b0996006c15f82010446189c400851f09d205ec2f842bf893e10ac25a849d06b60d742e0416b8b2a14a43d2862709a20334449402b814e0e4c3648485005613ac1fc8595019a05ac25841ad84fe07ac33981e50c8617c40f6860f03be029c1c986c9035a077626486ce835b13ac1fc8729085603843c783aa814f029c0bc8672814f056c3678029035a1b241e880a70a66169417982f503ba077c0f681e50c1e17c432181b10cde1b5c265801b017e09ac11384bc83bb056c36781dd04fe132c15f86270d221af215fc1ad0d920f4401480a70aea14a442382be83bb06b436483d10052029c0ad86cf0ade1d4c2ba85290dae1f0c36984d500360774313841d0e55077617a82f103560b34321824503ba183c06c85531146104c32e84c710190b3610d850b0c1e17c40fa80bf02820bec13542bf89421972158c35b0f9d06b60d682a38d9e056e26984c902b506b60d6860f07f20a8c0ef81e503d617c43218673036218c444b87290a810a8e0d6860f005200ac2c5852b014e0f5c12686a884ff1314369425183621062015c3f90be200ac00d84df09aa132c33986d30dae06c40fa82cd085609ac23a84570ed500ae014824d0d52082c35e86c100561b5c262854f0da5093645586bc83bb07bc16741ad80520f6405385750a5614a427b858b0be207b40bd842b085e10b43698627098a1e9442e86d682f70f6401481ed09321af40bd86c106860694354417b83da00a40d2829b0ffa190c0dc80fd087905e626b84cd02b71b4c0a3c49b0dad03ee1a1820c814f0bc417a83b680cb07ac2f4401b80360b5c33d401b8dba006c19140638376155201dc21f0edd006e01d82b10df206ac00d806305621be425584c50dfa114c40d84a506c1018e0ad803b05621be421786dd0dfe0a7c2fc829b0dba018c374815b007622bc42a859907921ea4409406382b6051c03286170076006c194849507b213cc35886af0416162c2ca852b0a5217e403180cd01d6038c2cc88a30cca029c40c848504361552053c0650c2e006c07a80fd0c9601f434a835e80c712540a3815b0652019430b83d909e61ac410585930a8e0a4c357817901f609ec1548063014d03ee0ad803b05621be421783b0814f019430b80fd0c9603ec07a815b065212541ec84f30d620a4c357803b05621be4217814700361b142e682ff014e1114239817b08f1029e24a820b0b1614ac0798293076e0ccc241820d014e0c0c27882bf0abe131413f417b85621be401d81ab05ee11ac1fa825103b905e624a814702b60ca4032861707b213cc358820b0b26151c2c5852b01e613a414986af00760ac437c842f10320ef424184450762083413d836505520bfc23c81ab035a0bdc33d83f50986093417e817a82b7019430b81470dea056c06c81790b2a006c29488a30cca129c1e441d98eee0a8c34c4179891a1ac4032861707aa051c0bc8499060e192c0dbc0750b4505e635880650c2e0f540a3820b09320c1c37480850bf1056e36e83c9094612941408324828f01940f6861681cb00f4433406580360d7c2fc80e50cde019209ac76b020a1eb43af406580ca07ac33d40e580ca07943254065803606dc00d83c906f6199401d82d70cf6068c1d986f500ca033406f80e50b3200a445185210b1a17e40fa815503b2056c24c81350d5e215414d8178826b19bc0d183fd08321bdc3c3811280cb0f2401d8065084610d420d4065828e04d41d986f507e60e4c24682d70cf600ec0d183c9110e17e40fa866f0a7600f43258227026203d40be873902c614c403285510a1a11e20a3c13507fa0f2416b867b0076068c17d85f90e8a017422b84a308f2051c1718314828f0f2416b867b05f604d41f983fd05360dec01d81a302c6148c2fc81f50e8a04c402e8039028e15fc2cc8855069d04d61e482d70cf60dec01d81a30f0e11d423e844f026a0bec02e87450bf10ece1e482d70cf600ec0d180e7085e0fe41d9818108ea0b74227841b894a196209ac06500d6058c2918134879313ec37e437b85ae19ec01d821f03461f5c2fc437989c213a40df81cd03f603d409e818882f7199432587df02f506160c2811286230ff444a42d789ae006a144c3f70ec908e619b84c30536114a0ecc3cd07a20f841ee86b10df2010c0d881390efa041c17d874500b905e600d84d30df20fcc1bc41558a7a099405d82fa80df05e4088403b80360d7c2fc806f0c96006c317821902aa08e40ec808106f6185c0f680d509a61be401d86b10d5e0a641f487070dea10742b2403b803601f4040837b0c2e134c37c845301aa07b411c82190d6a166401d86f50c7e10742b3856506a2184438a403b80fa006c04084d30df2114c35a859900760fc416b8289021e017418882ba86f7006c11c81b705d307cc319871900860a620ecc5f900de076432542398036021426986f905d2135c229867b048a1d741bd41558bf201bc3258155010a076600d84d703b219ea0aac01b0956109414e815500de192c2fc801b0c5e08640f8824509a61be411c866f0c2e03541ec84a70cca06ec2aa8715079214d437a83f70eca20bc3c580ec8793006c209841d034a1bd20aac5f900de192c0aa82e9803612ac0f8842482ab)) (q (ReplayFast.packedGroup 6 0xd1e33b81ab02aa088c37284bf04d6135405f431387fa0d4a14ac21f0fd20994060823c84bf0bc411c82d081db02fc2d540c789aa19543db81e9018e0e24076870504be1aec14d820b0de6172c2d1425f83d2097c1c980fd0372036410d81c50a3e13a42c0832b03a1097e14f81e9068e15642a181b901b2086c14a81c50d3e1a62076c4d50c06031c26b8685017e134c38780ed05a60fdc17a801b06961e5c17682bf053a143c37340ed89aa180c32a81e9018e135c26986bb0536082c37386f301da0c8c0a4c2cd066d03b634280bf00360afc17a824d05de213c38782ed083e104423c40c78f6e19540f484d30e1e1354301811507061aec41584d706861a1437986e7017e052412f832304fe22bc1f582ef059a213c1d988030e161cfc06380ec84bf0fac17a8385071d052635d83430de61b9c05f83e90caa07a4382825f02920bd400d8351049a0bbc15f884f05da086c22684790626108c31b4149817e1c1432a827f08d20b8c2388149076a0bfa0a4c35105de0b344278339066e01d404183bf00ba06e406c821b038a0c4c28f863709d205242e1822703110ed6166832284bf1c1435d83430de602fc37383e903d212ac08a83b505ea0bfc13f82f3057e213c176844d0e1611d407a8413084606e412f85b90c6e200429284f50e6204641538852876b02fc1a8824d05de213c226870b076a0b8c166833901060174176818308ea09a42118201062618da1dac01b08f60afc17643838caa07a4269870f09aa180c25582d307e2135c34280bf05ea006c1a8834b0f2e06ac31b83830e0a0f8c12f831287070b4c17a83f107061b9a18cc0c101720c621d9c7fb0d110e461778712871f0934177884e871b0874189438b898a1b9a1c4c3d9076a12621c2c44d0dc10e0e126877b05de107c427436f849a0bbc2c341c9899a19da0afc1c906dd00ae015815e867f00ac19f4273805609ca1bec02b0a9900be015802e84df00ac13743738056210a11ac02b046908ae015822a86e300ac2a442c380560b0a1b0c02b09e10d5601584fe80a300ac028434f805613b20e4c1c9093e12742e0837d06aa127424f837107060454111834f0e5e122c259820106e203340e484a103da0dcc290858d09920e140f686ad0dc620ac2fa834506c10e1e13f82f4870b1cbc26481c905061b8a1b9c37303890e0e0e4861307060e141be83f903621f241d5438583921b8c264872e8707072424f849d0b810d561aa84cb0e5d0e061f2860c86fb072424f849d086e17021bdc48b03d21cd41bbc1e90d950dc60e4849f093a0dc42e0437583ca191a1b9c1bb0cc10dc621b83b106de072439785f506e2132c05f437185ca0b7426582f480f3007c050807886df0dbc0e4867686df133439742d18b0a0034007800705a10db626486e286c309fc18a435f899614621aec7f30aa90d3e00786448393127424f853e827f04fc4324179890a07241dd402b80561af20adc0b900b9051e16a80c1003501b636c82fc80670b4c159402b828e1b4c26a806d02b61b3c01986a905a600ac0a386d302f21b5c15e85dd05da135c33942a3817e024a0eec34b063d01b601581470da60a8c1ad834f07e20b4c17e801b05de07743cb844d00da130c26286d686b709fc12682fc86b30fb43bd4355847212d21a9c2d308f90d3e01986a886670aa440f433185fa0bd405680c106330174176845508f50c5605f82f4862703542b341ad892a06b2156c02105590b2616486c2826b07d409a413f83e204fa106c4950419082e24a820a861f0f4c39e425187fa09420a0c1f5028106be05d81ae842307c4405402583de00920f0c21103c10c3602a87ae86130e0418a430787020c62182c38106f9006e1c7801a86070e3400d42ff8716006a17ec38900350bd61c8801a817b02f400d40c18182006a05bc0b7003502e605c801a85e70db400d42f186aa006a177c353003502fe05f801a85c70c4c00d42d7870e006a16ac30f00350b4e186801a859f0e1400d42cd8706006a15fc37500350af61bb801a85630dc400d42af86de006a154c373003509fe184801a849b0d6400d423986ba006a10ac3050035051e35e814702d50776007800d000e15020a3c4cb028d05ee0d8826882d712741ab403382b605ac00d80330c1e0a7c01586cf07e605e436b817b0532173a0bdc59d0be105e60b5801b03ba1af20b5c4cb02f100ce17882ef07d217c40b58239055e0aa401686bd005207b424c858b01e609ec34582bd0b7e0bcc178824d003605ec1698331066a1b4c2438075042a03640678032842b155410a87510ce5093612681798dae13540bc424d84fe0b4c265801a847317c41a2834300361af40bdc1dd0dae1b041b9817b0d9e129425184cf0a06209a0bdc4dd09a619cc36980bf056105ae01481ed0be20a7c2a2854709d2164c41583450686006c36086bd02d6190c12686d706e60ce403a85c3044e08e40bd86ce849b006c0eec57104fd05ae042833906e61b5c2668673017e0b52053c50b0d3e065a015c68b057a16fc17882ef0052029c1c9839902d600ac00d81dd0d520f5c1a284990b26151c01982a883bb1af4015801b014e0e4c36481dd09b61b3a0eec1a508561354369402b814e0e4c364824d014e00ac36b816b09060bcc014829b0d5206b441c86c0835b03ec3f1820a82f7134c0bcc49b0da5) (ReplayFast.packedGroup 6 0x4b619184c506be18d2095c3d110c21d8a092c845085212d2090c3650359047e24883d90e92040e24883d90e8d02a6054805c82030bb423c40e585a60bf2055c0850ffa0a6c19c87b30f4602ac0c180b3052d0386070815b04d50386060826a81bf0894132403787fa00da06ec1a70621023e1cd8763080209ec1c44067817a209201bc04302a9002600481f308fd002600c86790426037c00c867903e60384375806704f6023c08180dd0496198c072839307a2002436880cd0b59002607086eb01ca07cc00c867901be023c081824b0cc6002431680370ddd0396047810301be07cc2b680190cf20ba43f5408f80ce037c00c867903e6023c0ab80dd0f1e1b443f5408f8212023c03380e504ee0a1c36d40e581be07cc376803d10fd019e03380e50dde0fcc1fe808e81cb00642c7403783d606ec1e7400981be07cc0ab80dd0dda15b401b80090b05019e072808f01be1bb401e81f302121eec033809881cb037c376804303e60394084807105750396021829d056d038607081370db5038614c87b9011f037c00c808f0cf1037e00c8679099a1bca047c29b011e137c19940dd807a1bb2047c4d709361bc2045c8190ed20e6406e4039803219c401c80190ce212dc26b87c30d7100e626686ba804b00e444c401983e6006404780250256022c07240c386fe0d2c051c3a1012f0b8c17a40198032112c0f98097010216cc02e813903a614ea00cc4b1004a07cc051821107fa0a7400c887f01860ad406f814107420c1c3d582c681bf12c4108829d056a02fc16a83a10965030e0f9887f07fa00943c780c308c209143d540c383e604d200cc29d0032030c37184db017e2072061c611026a050415a82df060d028e0f980a30cde1b9c26581348147047c092825b025a028c3378572814712c414d87fd07f60f3401280c301be03841ff845f0cde177c35286370e0a04fc1008101014619b2080c025024207cc45340a389620e4c1a18293091a00940668255038e04540dd80a30ac61d8c3c2827d082e025c1be807503b5028e0dd8393052613842958769076e05d408085110a7215dc1b5814303f62274051823687f719bc379412d899604b218dc0bf08360d4c1d0412d817e009409681f3083620941d0425b804a03a430d41db8636152a09ac0bf0131047e0128125026a155c074811e826b0094070811e824b01f404b411f804a04840f98157023e155c3d581410741047e012812103e612c41ff813f03aa0e8412d8034812f07cc3af8096811f00940f9811f007a0e840ed402583e604d41fd808f004a04d40f9803d024a219a1fdc025020a12fa012c135004a07cc1fd85b304b2220225fc08103a614ec02e4135833a04d2259c1f304d621cc2d944b1896200f424944b183e6124c05d809888d71324411871088c3136c265870e87f707cc098813501c902de05e80b700b904de021887507f60a7409b4451899a1f0c3fa443d85aa017221bc0d507d21552219c2d305e910961698472820f06840fa83f3020e04ca0cec19d0ed51086066868c830b1dcc0c2441b817e09aa20cc1ef0212229a203c0290fa50ab60ba82ac861b0ff416982ba81571f94042830d01550246058809087eb135c1f6c7c30e21031606281718f861b92062c6e7018a129c33040c589a61b8c3738209037612ac1ea80d9071607b42aa86770a6a107431581ab09aa03140608170826f1b3403e813687a709fc2e043c981b61a321c7c3d704160a4c33a438b899a1b9c26b849b0dc90e2616982b4870b0eac16e847285e30bc411c85c086c702e415f801a86c30b4c15481470afe056c00d430f83d203f418742e585ca0d8a0b3c2a9066d05960b3816485ef0bdc23c42f38172030402e41b781b6098a0aac2d30571027e0f480fd07b2045424686ad0536027c36f840302aa06dc415858b0b2a163429585170ea6065c22282f308ea062c0d5811701ae18aa179c41308661a6c31541b78d5a0d142fa80bf06c20afc17982ed036e0bd423e82390da906de13f82e3036d0d8605f833d00360bfc041827f05c60bc417681b780ba1704228842108e9055604f86df05361ab4372838b09aa0aa40db833c813f027c2c5851f0d5a07a41ec879f0bea02fc0aa862b06c21b9c262838382be1b921b0c2a906a6031204fc4e903d203f424687d30d5a14ac27481e901fa0f64246845f0b8a004c052809f0c5603540aa85250a4213d42c681170eee12640b68191054a0d841dd83bd0afa0e5c25d836a82ab03540dc889e813f07a41ec83830dce126c3728255094e198426a80c5013e05521c1c1e90d9619842508347898a1b920e7c0550611031606282fb039e017415e88b304fe12942e040c5839e017415e80c50035073e0d584570afe0abc0e7847904fe128c2e041cf886a108c2e040c5835602e402e84570afe0abc16b880908f210d42e0409f841e135c33b81ab0956124406081710932165404f8529018905c6171801b05ea0aa415786db06c60d0c02485f50ba61ab2062c05f0b8a1a3c11583470406184a04fc58d0b36162c27084e902a6083c0df84910b8a073c0e681fd03f6028409e8171018a0e0c02f80510a360514203809e870703d40d582fb068e184c07e84530986062415e805c868f07d42fa41558bea19dc0d580bf04d60d1c33b81ab02aa096c17d82230dca13541a9c2e30035)))) (q (q (q (ReplayFast.packedGroup 6 0x46e3e18682814f02fc3e1871105520bfc00d84a505be128c3bf405b814e13243e180a702361bc40a3812d01fa0f640f4849100b6144c0e98372828f047c04380a709ba046c34180bf09921c4437883d903d2124422f829d01fa054c0b6817102aa051c1344155817e05540cc843904ba0af4261841108b50556136826703520bea0a3c5db0d721c4417d824700560b540a3803f02aa1c0c15782b5050a0b920b8c12d02360f6411185db0d7200ac09ec70311561b9208dc4d3014f05c4255829d010e047c0f481c702361724377813d025a06cc28f858b09ae13140638679017e06ac40686bf0b7a029c06686eb085e1b6c1d883ad06660b8c23482fb067d06ce0b8829d0236172434980fd03d21244274852b02060e640dc81b2831b0b4c1fb847c827b06e407e83d903d2124410c851501aa009c3a1818d031e064428f852509d214ac27a840700260ef408c84c5014a08d411582a50541046e0dc80fd07b207a4248811b025a086415c80268237047c043811b05e212440f483d901fa05b40dc81c7065a16ec01586b3085e135c33880bf03560cbc28f858b098a031c406865b11460824066837b002614b429b81fb027a0a341d8816305160ccc171804a86f706ac08f8087017e0f642dd802b0d6610bc11383b1075a0ccc234833f876a130a199c01b05ea20241a58628865f047c043849103d20f6407e816d09ae19c405f82f10b7600ac359842f0d0e054c08a84e903a6101c009837300ea0294113833f09ce087c146865b0456017c45b432d810e0b4c287832f09d214ac0098197044e135c043811f0cfa1d3c196821f0e0a0ddc333432f810e047c0e385630b16135c26280c7065a029c256869c865b0b4c33e82d103560bbc12688090af1046e178849103d20f6407e816d065a1714015811b03a6144a196c2f106e6015c1c9811a85e31b8c0f483d9092203f40b685d700561c0445586b685731d0c28f81d389d214ac203832f07790656213843b0021046e36f849103d20f6407e816d010e1ab416983f7057200b408c811b01aa062c1994171853a021c07e83d903d212440b885db0de21c340b686b905a600ac381850f0dc900ae0cb80d90aea13dc28b802a82e305c437781b9094219a40ca87c282e303f40f484910f8613340b881d302520bc4250866285e30f640b684a10cb5074e07e83d903d212442988551032e074c0b681dd82be1aca0e9c15f0dd505c6043811f02e219e416885190db505c604382d303720a7407e83d903d212440b881d30a62164420384990656122433b83930b61074e2a8815f032e19f20cac3d903d212440e98377045e14bc41d85a5065a12f20b8c087023e0b4428c849d05e105b6149885f0415021e043834109aa132c0b687c30de105b60ee84cb09b6021c26a834501fa0f640f48491032a15d41de829102e2057c35c816d0e1a06943fc8604832b06e427b81d100ea0e0c0af86b90e1a0a1419c81950349077626584d503ba01d41c285310aa2065c1bd438581fa07a420341dd8996021c26a834501fa0f642488859077a15d427b851703ba0dee3e1870283bb0f640f48491038e06e43de81c381b200aa0b6c6b90e261b92043c4df099607742c584e903d20f6429583b901fa0dcc0e1811702da124433f80870a0e029400f85950a521e9411a41c381aa021e04381dd0b1614ac27481e907b20ee407e8507014a007c1b984db01fa0f640f4849103860cfe08b867f02da0142043c37b03ba162c29581030732121407e81e907b213a4283801f09221c8c2c985470b2a14a40798743038a04b406684e50a1201ec265833f09aa136c0918385010e0e2624d870c810f021c35c81a50dc9021e26880870ce10e16388868509a21c3a1bdc1dd0b1614ac0cb837b06fb1354381437b893607742c5852b032e132c38241dd87b207a42488498832b0774302405180a206521b9c3d903d212443b34361849a1dfa072c6790d0219c415484a301ca0a261ad816785de161208fc19d023e17ec0b380a6823f067430084d30bfe0d840ce81670c0206e41ec81e90922131426b86030bd20a2428f858b100212642fa812d023e10bc0d285d88513067430084d70bd21314301836102ce06e407e83d903d2045424881c709d214ac0e883bd00ea0a441b9835d019a17d4144833b114217ba1b9c11f065e17da1b0c19d0fd9059e10d8600823f0d8414d816680af07a408f401d89f200741aa805707bd06761af849b03390c6616983f106310d7e1af85190be90d7e19185f4869f0fac216838486170c2c096430185260c02199c47d062b10bc0964307891a1c5a15bc2d3056d0ba62628702843f06ac10f826885a30b4c18a4165863211f418182b105d9038e071812c80e706a4039826102c90b1e050837281cf003c003800d04f101c624b885a80d7039c096405588f60b84184807100aa01ac089c77302250ade05b801a852f06fc11781fa850f110c096427d835604b2139c21f0259096e150834e8497088c09642378032180a108c21f044619aa0edc49d093e0b443e141d387b20dea0d6c7dd0a1201ea04ac093115a02520cec4cb0c05056e06d83a482af067440b412d825a18aa0aac2f305fe0bd415e843c826f117c31183fd08e904b6191812d0c6e04dc12682ef094615720a1c48304e504de09b84d50c6904de096849b0c6d) (ReplayFast.packedGroup 6 0x2aa087c45508e9002e0058455021e053c0c44195893e06520ebc6db03930f84416413985a611ea01bc3f305a600dc021847b078204e2054c1d503ae043c054406d84fe01b41c34195893602440ca81db04be0c8c0e441db8596076a0cac49d032908860f68436836f02fc40341a583620c4a0cac19504720e1c05f835e832b0d5c2e0418d87a21234431409580fa02520c1c2ed0835031e1778560818700a40f6884c815f0e4c1e340ab8586146a048c60307da024431080ab03ca06e40e386a50bbe031c10d858b0b2a13a429585290a16032c0e28705019a208c26983f509aa0c54342827d031a1aec112824081231f043888823032a024405f80c281230654057804307fa0b4c00d82f506961e5c048819e820f0f841e440af818602ac0f281f5036209ac11381070e0a0fe40d281f50f821c4410d80ab03ca06e40e381c5019a04cc0498141030602bc11e8252820f07d40d8826b044e1aec3e08711043602ac0f281b9038e00a435285df044206dc0e2803b019a034c336809300ea02bc27785c304a614b427481070a6e162c1c9820b03fa141404e831c8443089c0fa80ab03ca069628f84e90b8601d4049419589aa0fb20bec17d0329030e1fa8684813302dc04c8093007a215a055c0ab0c4219541fa82370d0902ae32a83f50d0a088405581a50e22208c30181f1017e024c04280c2844302ac1fa84d50d0a1c440d2c2230c0502ae1fa86850c06097438780ab0dce04fc0f8816b02ee1d5406140ab84ba1c3c0f6860307ea1a1409f81f1042e035426a8711034a088433681bb0aaa0d041a286f30d7602ac3d8425d8f86117c235401d89ca00720d2c3e307d21c1435d842b034a1b9a12dc86f01b2224a120c3150e1108d613f81dc8467058418941bd819e06f42aa4215842a0bd2118c36305d9089624684e700ae03f40098577028e0ea42048818844707c412582870ed609040cc82648047008c34c85d0839f073c23b421f84fe204200ac1b107f207bc00a80e0808f000c02340c3817e21f4176841b01860c6a015c3d5005508461ed87368227044c09c4209800a18720fcc3f90ff506560258162825b06540964153843e04b2039c07302590096012812c81bf054c06f40dd81ba04b20eec2f70259074e14a812c83a30b1409641c3906e04b20c0c181025907063df812c8367054c3b6406980d204b20d6c761025906ae39f812c835310e409640f182a603c20cdc19b025906660cc812c809f054c027415d82ba04b20acc1590259069e213812c8347054c2204197834604b20b1c16302590126024812c832710ec096414f82a6053a0bbc153044905d6211812c82e310d409640eb81d604b20b0c1a70259047e0d4812c800b058438685ff08a21a0408f800482c3131438784a7000904d626a870c800b001426a838908c100160ab86e30bfe02fc0fa813502d60a8c0a08005044a068c13582fb1051055e228868082ab006c17f82df062d02d60fa8059016a1c8208fc15710d1040e0ba81770e7103960dc80290b1613a43ce85950a2e070a064c4d509961f0c329403b807604b2053c63b0012182204fc27104ea0eea043c35f0c01016e0c981910af5015e043805b01fa0f640f4849100ae027c26684d707ea0aa40b8851d0381015e0dc80fd07b207a424881c70726065c06c80570aea15bc27b85170ea61ef40648763054e00aa04fc0a7010e016c04f867d02be1a0c26286850cee0aa4194833701ca0a7c14d409f8372047c043805b065203f41ec81e9092202fc0d5815503a214b4298852f0a4214dc2a885a50e460ef40118291035a08bc3d284bd025a0d9419e80830872027c134820103fa080c04e809b06d1027e02d811f09220f6407e81ab02aa07442988551077a0a4429785a5020606b411784bd06ca0cf4041852d0a4207a43d281f900460e5c1cc87230a6e06e40e3825302d205fc04f820103f6080c27e409f8356055426280a7013e1c040af870c813f06ac0aa81d10a5a14840f481ad0f4a04b402d811f010e12441ec80fd0a6215441de82910a5e169411784bd06ca0cf40418439017e006c17f84e90b1613d426282d3013e077435c409f89220f640f4849900b6021c07e82a5013e046417780cd0ec205820d6c49107b203f40e885310aa20ef4148852d0a42131408f8087017e029c02d81ad0366006c19e82e30106017417681d304d208ec218866a83a7080410880cb025906ce04380a7098a06b424883d901fa07442988551077a008c29785a5023e02fc02d8365057e12f41768227046208cc0d9826883a3131408f8087017e029c0dc805b01fa07a424881c70f7a07443d0837700ea02941138231035a06cc13482ed03420afc15b829b067906ce02d832901fa0f640f484910402084409680d50196009c28f85250a5613d41de811702320184152825a835b1c3425086688357021c0dc805b01fa07a424882a90356074403a833883570aa41ec81718a6215441de816d85220cda0aac11f010e02fc05381b900b603f40f48491038e1c14387816d00360b4c14d833d00ea0744274858b02a905b6053870f00b6021c0e382bf05da05b4274858b018e0fb20b6c6a50bbe047c04380bf0372016c19480fd03d212440e387a1044e09a410081470a4216340aac0c702be1c420a3c1b90359029e26e84d30992016c043811f014e)) (q (ReplayFast.packedGroup 6 0x187c04981e900ea1d64296852101da1c0c1f5816385360cda076c1950a16187a033c18305da02fc0ca804f003611f423c8239088a061c02e825303a6019c07480b107d61c0a044c0bf0f11011e05f82ed04d6065402580470486194a025c04f003611e41a582c30551011e0e380bf05c6012c04980470111012e176804f017e09ac171805d030e11d41e6819502fe09fc35c86f1068609b410083f90ef203b4025842102c503b638186b90686080408340b1832a187c0f6814b017e0e6c02781490162100c076813f03e2073c18d40ed8736100c0ca86b90c3e013c32980e9061e1114378847308ea0b343c882ec816305240a58195009e0a7c16980b106c603b417685a101d1052e0ca86008163065435c86e5049a0bbc3bf82d30292013c30080bf0036085c08082c30162052c0f882a28297187c32980e909761e0a080c2b1057a04020a4c1950dca065412682ef0efe0a940ca824d05de1dfc226804f099a1a0c13b8195009e0934177877f089a066c35c83e1099a1a0c24580d7042e1804123859509320d0c37881670a3e149427484f50292052c118847882971c2c05f844d032a11c416682e3067216ac03a80830ca61d6402e866b0476052c0c44149809e03d408b818b08ea11e41df8148848f0654226819b042e14a428b8247031611e4171825e84ef187c1f9874c84bf032c32981f10742106a123c0d7032a0f8c08b80f50c021d6c0b38298835f1334341404f832a013c05982eb0665059e285825b0eaa194a059c4c5000d01360268608809f001c26282ef04bd00fe0bb804f047a0b8c0d74007800e0bbc145815d000e0d2c169800d003500ce26b8608801f089433e4007881e001a006c2f3048e059a003c1950566057405982eb08260d442bc8007001e003401983cd08de0ff42b0833f0b12003c006800704ee039c0ca877f05a602fc15a803f01b20dcc41f87ee867f0bac3bf84d70b0900ce007800d000e09dc07380328567057416982eb083e0fdc27180e7001e003413b82b285f3039c167415d869a057417582f9079a1c7c18ec2af05190be617c831d0d590cf615382a50ab50c760ca82f90dca0c741a185f50db60a2c05f823900361194171837301210c760598029093216342cd841306a20c72199c40f0efd0be617780b305d6104c1a882f902ea06b42bc80e7000e003c006855b059e160c1f0848f068612642c6859b063b086c25742f9832a0bac20781a2859f08e419b4167859e0cf4179415d883e0bac003800f001a09dc19285c08277176424c40e98c3e015c32940b386661194233840d08c60be418e81df05d606544078167036e106c05981af007a057409d81a301d2013a059c187017e119402e80b300350b160c382c5022600f41b9433385f20ccc19f837486d306dc0ca823f06e605dc171815d035d0cce17c880f066611bc23682f9063a077c0ca835f06d2106a1b9c249048e01721b4c0bf03be006c03380b300ba091c262832886670c740ba81df032a0da40d881b70666106a1b4c2f906bf07ac3ed435787fa0b4c3a5433f83ca0dba194c1e50ca5059e19481eb02cd0cce23d82e3047a05da17cc2f906660192084c3f3021204ca199c31d03be06c4199824504d60384167833d85720242199c2f9032a0cbe262860085f30be418e8019032a07ac3418099098a093a196c2a7054a15e2194c1eb0ced0be60ef831d00ce0be218ec2eb03da184c177840f0ac1090e05f82450742090c171801b069616ac161431b90fa060a15dc2d307e20aea146c2a7054a039c1e141a18bc60a342f3410f8342043a18bc681032a1a0a077c2af01dd0bde11c833883370fc4212404d85160bdc18e831b062e1a0c026867d028a088c036c585098a0a92026c0d907c60c6c18b86830d0207b42628147055e0a9c152825b0b0a149413f824d0e6211e4036804d083a066a18ec40f05ee0c742c285c705150c7618b8683098a0a9a18dc7e7062f1a0417dc88503290bde14584db02d60bc6269868285cb03643c0885285bf147c12d42d5833e1f32165c17503b90b2622282af07260a52056c2d308660ff417e80ad04ea067c3ea828084a712dc12942c5896e1172161c4b706fd02462618090857b0af404842bf88b20242124c2490121091e1238090849f093c048423f847e0242122c24501210ae622b80908563113c04842af88a60242154c4c101210a9e2528090854b128c0484147894e0242072c1e3028d02560f180e48007000c04a40158032005202dc16f00b50a8624a8814852b12541c74229837e08a2108c495042102660f98098837b07b40de4179890205e207dc48f01f5029e0f580a6851b07b43d2418182c20602096c31502590236002808c85170e2c33b428784f60c3434040a783da0794053417380121ee41948298828f00a429484f7028d00060b98000850b093439d4275855e0242138c2cb0591008600f8021080e16ba114c2290399097e0ca86e484bb0e4414282d307ee143c3c682c901cd096601481bb0e4d08e61548090836f06c40db4237868a0882112c22509be065426e8700844b135c38141db8996076a111c2ef0645073e1d0825905c611f2094c1e30a1617b409441658756115422682f30c520bbc0b282e300ba0ac417f406f80de073c08841db832a0ba20a7c1950d7105161268794815707ec0fe8145013a) (ReplayFast.packedGroup 6 0x2661528560811b09341c34065817e09240328372805b02040e387f30012003c269808d005a06a413e80b9057a02b2016c00f001202041f184d3038e1fcc10d850b0a42163429284f50a3e14ac27481b901b2124412a8099017e0bcc0fb85ff02d2074c053886f027600b407e83188133134c0e387f3011a09a413983e30922095406c81b904b621bc28f852509d214ac27a87a7013209dc053802d01ea03f41188299079500b60e380210e72045c08c822d0059026604c80ad81220bfc222824d05de015c15f8010813309a41008805047209d441e83430d6e0a940088281049a0c9a046c227047e0dcc02f821b0372096c437851f04b213a427081fd0e720b1c2e140818c260024007808d09a6023c040827d0dc5023e05f85f48103134c0e387f3092209a413980810dc60314290827703b6163404886ad0472075a046c00904920dcc0d480c109a617d4371806585c6019411c804a81070b8c18582cb056a09d439d40818d56142a031c0bf03e20914030c26700a3051c0bb4037827a06a4019c081111d00b60308050801300b40198009032a1374002400980661f2c1458033005a003c0f58029010600dc26e800509ae194c00480b7028e21bc42385210b1a07240464037806600b40418213051600a40f5800f022a0264350865303e600241a584dd000a058401b80b70d720a6411a83e1015e1264031858b019a034c295810910320ab414a40838066079c0e3828b005a003c04184dd03c206e4002851f09d214ac26b808f014e1bc41a180b7011b023435c40a789220bdc396823a810700cc016800f013213740028037014e0b3c041829b055d029e35c83e10bb61a8426e80050372084c0f38491038e1bc414c834309321a342c580d309d21384277857d028e19ac0c5822901ea03bc1c980ff052a04740fd409989ae00ca047c6530366137408383c9000a1ae41e880ac811b0b4c0534065817a0d4a01bc16105a6068c18940338bd200b404c828b005a00cc0078065011a18ec0b5868309a605343408233033e00da046c065005a003c04783dd07a20234056c2d3055e029e11982d4811f003c0ef802d0066019431d81b910821494398804302361074269828702b5019631d8033001e19c41f08065068621b2032c00f0c7600b4019867905ee01d403281b91082147c274852b0b86089c11d80050f860bc2019c11b0bd200b404781df00660d7a047c28b005a134c340808f015a19c2047c00f0b6a134c340802d0c46023c145829f014e19e414c81390c7602660f980338066026209cc029068612642c6859b0ea6086c0dc868d01a604e420a839d0286141209cc2c9020a0c8413d839f07260fcc1e1410586a212ba053c239054a0a24191408f879a0f441f082af027219c2019c105014d00b601686090066187c0ca84dd041100ce019802d844a00b4047411d88160daa047c4d7010d00b600783e3044a07ac0d6828b09ba055c0ca821301b20524329834b0de202dc0a3806304b621bc0c78525037613d43988555023a045c1a1802d01ea1ae4169819b0f6a0a7404740b7832a0ac415c82c9016e1ae40e7843280c7051c11a806310dd052600780d907c607ac13b850b0d1a149427a8235031e1e6c0a48322846b065404186f106861ae4169823304bd06b626b822481070a9411c82a7067206b417c80830469097e0ee81a3800e06b413a82fc83370abc1f882bb0e16066c17381a2844b0894007425385620af416682ca8467016415b4225809a0a2c0f68225072603641f1832104f60e8c2b58529028e096a112c67705de09341528584801f0c6c00741db87e2097a0c1c779051e0c82007c00f03b60ba2080c24503de1ffc179400f844a19f40078183036204020c1c1db04a61c0a080c67d001e17ec0fa874f04d602ce0a08372815b08cc02180b3015a0c32007c1db0e06003c080824509a61c0417585fb03e204fc0c1817701021dc2175c1db0e06134c380800f0202091413e85fb048f07c420d4101801e18640ed87030c9a1b7c12384d30e0209dc16982eb020217ea118c2d307e2066c059833082030b4c0ed82d100360bbc118824d020215e2175c1db0e0609f423c80b302ea05c417582fc848f193430c81db0e061b7c0dc821b0d6617ec19684d304421c041a18246865b193430c81db0e06003c12a874f09a61c0413b827d069a0e1c196434d90360cb215bc2bd056d0d2e04282f6867f06c4199c3f304d90c6e0ed837c85d709d42bc41db8f86076c264870083b7076c3e142e185da1892025c04b05e90b0e1548302856b0c0c0598478856709a416b847884ef111402b82ae848f1bac11c824684db0abc12fc2e10639094e2698700849f0304425424786b60cb2053c24f03a901960538064803702fc00d423b84720b3c0488291088a0c1c1574231809e10fa0e7c2ef06c1062e3e8866a830f07c424980bb023e04f20bfc493017607c443c813c82cf06d4135416389b61c32054c1f104fa132c122826b017602a209ec24504d503b61f286b907ba04f205ac1bb037219ac20c865281270064300404780ce024c0234067817e07d40d8826b009e069403388bd008d019e05a8019017e07d40d8826b009e069403382cd05c601740c3847502c60fca049c2ed009e060c044806705c601740c38475032a08f43358373059a02fc13682010ca6))) (q (q (ReplayFast.packedGroup 6 0x24005805d0f86003c00386010086187c0cb801d0666058a00ec61f0c0207d406980cd0032194c0dc80290d42176c1e8804909b61ae4104879f0b1613a429584e50a12007407a808b00f500760fa801d032e04c401e837304d61dac15c818902b211e418482dd10360c82024c0dd02c5010e3e18009001e002c003861f0032194c0fa819704aa00ec33582071126149429087310b1a136c104804907a21e143cf84130d72010c128813707fa061202ec6e5000e0bec26d86e280a3081c0a3886e80830abc13e81da8017003c005800701b61f0c10b804107c607b426a84db0e1a0abc0a3886f037608dc2aa86b906820fc438e86f080831f0c0058009000e003c02884d500821802028c21701b6136c10484d50093187c02480b507c20d142aa4049855e187c35c81b103b501060bf832880730a9c3d983048017002c00387c30fd9008e038858a803b008c132810b04cd002e00e8009000e003c3e184db0016035c24681ed09aa1ae41a280c30256162c2ca852b0a2e076432980390e19002e00584d50c3d002e00c83d100160d14436888280171ae40a6800a804709241708372803b001c26d80070012007401187c3026a00e6028813e80570ae40194023853e001c10b80c9001e142c015851f0a56008a00ec009003a082401c800f0c0e05343e1861e807304fc0a387c302ed00ce0f882450ed6059c019805c8057036c0dc850b03c600ac3c1851f0a4a14d427484f5082e0e143cd80a500b500760038115003a136c104401d801e002402181f500320e4c0d883fd04a20c4408980f5019a0ae423a841307a212343c285630a560eec14880430d4e03c2005c0390c8100263e1800909be001a004c7e7000f1f0c0048007003a01040058601017e0182005c041003a00240058007032e09ac05f860080830024005800706e600b60a08086803b001c004800b03ea1802003c00b0012001c0f78101027a06c4040400780ee002c00484d3000a06c40a3800701c2106c13580590572024416b80df036211e4048827505960072003c00f0012002c2698005067e01dc0ef81f5000e010417982b9005a024411c808e8083051c0bb817a800f00240fa81b1000e0bcc13082b901220acc13a8175003b05c439d4007801206c4007814710de083c0ef833f091a007402f84990b1614ac0038239012211140b68306800f00240d881df03ea0104048804906260b4c00383028083002419f848d001e06c400e81df0932162c0fa886f06ca010415c802d0a5603cc2fb85e50bde0de4149876903960cd2020c2bd0012003c020805c8093003c2fb82c90bdd01061718275057a0cfc14e81df03620bd4020804f04a6077423e812f00e6012432f82c90ab5017e0fa833f00be013c0d280b985360b3c2ec408f8bb2107406d818c80ef01dc004837301820d4c040800a80ef00241b9800b047e01dc127817700160aa413a8009010209242d9837305c611e418582cb06d21cea040c4d3000901de004800b001e095c0fa824505520dcc06085e509a6001419f814d010100b615c8356803b0f341e8826c801b0b8c13a82a906160b2c2c3400b80120074006800b010e018c329400b801a0074004800f005a17942f184d30bfe091406b83e3083a208410c87ef0aca0d4402f80b905e60bb415c81470122179c1528239037614d4005405f85ea0bfc16982390bb100b6006801d001200b40318606805b0024006801d001e134c10e80d707c602fc20e81ed00c61fbc2b2835105fe08e4328864905a20d0c320400d803a002402f800d010e00b4329405f8c0e178c016c24503e202fc01b400d803a002401685e5048a208426985ff00be02e4179808f001a0ae404882a7054a0b5c18f873b05ce077202fc00f0012091426985ff00520f8c0a9825b0a42163402f809105fe0ac42fa82a70509017e11c827502760b4c2fa82f5011a094c39d402d8012003c01684d3017e0f8c06c821b00be01dc04882ff014207c409e82a5023e066413e845b0925028632882b106dd01de05f82bd047209d40d4826904d609cc0f886390ca20d74324808d0686161c32082530865017e32386e304fa091a016c24509a602bc328401d803a00b40438009017e003c30f83e3054a017c03b886c80bf1b94016c01d0012003c01685e30922071c3f9814d01b61d5c26985210412163415780af04620244306823903921852016c00f003a00241f1802d00be134c2ff827701220af411c82ed029a21b40ed85d880bf003c02f81e9043a0f8c20e81b9071a0b941a887c480bf002405f80a1001d00b600e800f092207a41f18227001208fc1b9805f005902be12482ed00c902861f181e9071a134c152835105fe0bd4371827507a500b606b841d038e06e43ab838d0432147c292865705ca13a427087310e4e07f416d80210f4e170c41980a106920dc200ec009001e00b430f8087017e007437280af04d206a415e82ff049a0bbc05bc2a50efd02be100880501070a9403bc077039e0bfa03bc23904ea1bc41a186b90efe093410a401d810e03641f181e90d42176c113823f04920dcc335825b0352017c103851f0a4a201427484f50e72170c03280f700ea1c3417b86f1068601dc00e408184fa09a4124808306e500b60048081005a178c26980bf041209f403280a7811a029c04882ff0562031a053c08d04ea) (ReplayFast.packedGroup 6 0x132404b82090056000c13e8039006601cc00c81f500d6009405e82e302fa04ca017c01b00890076264801c801708240ca802b032a00cc005402b898a187a00ec01b098a052c104401b89b6025c26587ed003604d412281f10039006e09a800309961fb4003801b0bc21fcc26a85db0d421ae4329861f068a1e7c0dc80fd028e162c2ca85930cd613a42948547040e1e8410180e5060208aa014c00309ce015c2bb810306d5006e001800703ea00cc0d8801b00aa0ae43b5401b8006001c0fa8033036209ac02a82b10589004600180f30a5608342418210801317bc003c0970012001a007c0bf03e20914031803680130044262808f001e117c004400f800600a414e86e3001e0b44169804f0fee21ac00d4029801e08e415382a5066e039c02f86e2802317d400780c70079003e26a8007811e1b92001c0970006001c372800300f60022005c1f5036202f40db841b012600fa004c4d30dc5001e1a38003812e000c0058041000e002400840038016001c04081f1048a000c05f826b00c602040f8802e8007001c00580090102000c020800f028e1354386861f01da19ac37881ed01aa06ec10285fc801f002c00381870101002e00380090016003c008c04d0fe2013426c8156801f002c0038009000a012400380768017001c0158035001e002c04080bf00120044329870d0c3e03b433580d5040a020c34640118fe6020405f80090c72086402384d30ca200a410486b70022088428f834309d21bbc17b823900ea222c05640478136021420980cd0b7a1c942cf81050139002e04080bf03ea05dc127800a806b001c0a3402b800e13540048162802f00a40f2884904c5004632880cb0411003e0038081002200ac004870d09ba1a0c05f804b006a005c00780470649012626e8682806b012402c877e80570044003802b02c50046003801109aa01c4030402b80d201f401540118102002401a84d5017e051c02584d301520042025c27505de0bfa008c669011e1adc04080d30fe600a402585210b1a12641a1883d05ee032403f8223002202c400b404b8446224c0668016806b022c03582a700a1001e00380350082133402640418102023c06240358102001c00181f1098a124c02980bb0996010401a8597021a0754264870d05c606d40254081833a020430084d30bfe01ee157807b01560a32040c19d065d00ce019800480ef0024040406189ae013201ec4d30bfd003e05a80a300d6193c13c8077007a0a940374007800e13140d74007865e1314265800f012a033432981b9065200a410b81c50a3e13a4264870d00f6088c05f8653000e01843bf810f0e16049c0884095812a035a06cc2170195025603d82230129003e265800f01af1324386407180d601c2069c3e701a60822038c08b04460146028807100dd034e1f38380800f09c400340c9828a001a063c25d000d03160b98006818716a400340c183f2001a05ec21f000d005600a8006816b03ac003406b80d6001a058c1ab000d02ae1a78006815304b400340a381c6001a04ec713000d01a6034800681370d64003409782be001a04ac3b3000d024e44b8006811f22ac003408b87de001a042c5b7000d01f60e8800680f70fac00340778386001a039c181000d01c60e0800680df18a400340678246001a030c605000d017e141800680bb0ec40034059834e001a028c3af000d013e1fb80068093064c0034047874e001a01ec3ab000d00ee1d6800680730c54003403387f2001a017c87d035100ae00383eb062a0abc120827100de0f1200bc00707620a94314400f800e0fac18a827d02ca11d2004c00707d609c418e40078012001a001c01903e21ec404280030f26005a003c007001e1314372819506d9003e019800f000e13340158316805b07c401d4023847a054a007c007098a00ac02480bf005a04540118051032a09f4046800f05a20b4c177804f0efe11e41b3844501d207c401e400f804600ac028827d009202fc00781f110fa091c02380a2801f00ac021802300a2065435085db005a07b400780d907c6001c245865303720164437825b040e08bc28f85270a4a1a3409484e909c2151c398834301ee03e42e181fd0de200e403a809d01360e5419d826f005e02ac148885305b20aaa02cc02300a2012405f808d032a054c11e82e305ea0bbc25440518e1a092c28c81248093001c022c4c5010d010e0a786b6808301f4151402d805600b201ec243083500ee20d83a10486025a01cc1bf09d213842c085c303fa027404d85010d4500ce2628006805b001c2628209032a001c26683170c3e052c05f81f500ce02341688182805713240034023800e132400384c5004600240434023800e13140048007099a0c5c011802b0e1a00240b586e28057003c058819506461b92011c005036e06c40fa819502ee106c016823c8013132c003c00909aa001a00ec0330056016401c809080170dcc133400980160024003800f0f86007430080d903da0f8c011865303e200ec335825b0376081c26d85250aaa1c343988341068a09f4054869d0de21ae40158413008a1ff2011c0d907c604540e381b9004600f41a2805106b900f635c804102c5008e0dc81ed07c60e4c07e803d061e1e7c01186f0807b03f41c981b903da0f8c04a80c306821bc40a3807105bd00763e180090c3e00740498328803b)) (q (ReplayFast.packedGroup 5 0xa6c02180050fe600340088653032a1942008c00301fa015c2228015059e1bc40ca86ee801b08240ca861e8003006c004800b09a6000c05f8007000a17843f98001001a190430388890026004432440138006001c14d82ce8023000c328863d0b5e086410583430b2a191c11085290a2e023402584850406161c14a8577080a20c2006c003000a1fcc00080070bc2003410480af0006001c2f0800d017e029c309400d800606e410c848d02a2145407e805701aa009c28f816f0322005c274801f0026029402d8355058220d41958500800302fc008824906e606a40008651001a0b8c01182b48003000c0088249035208fc31c82270436001c00285e10956123400c80fd00ae004c438852d0a62148429b85510b7a07ec04f80cf000202bc2eb401980ca0822008c003000e02fc00c801d0c82194413e8021088a008c1b282390c92082c1a180110b15008e32380a105fd008601c809108f209d413f82a50b0d007600180fd00ae1114048827504720af4054801d0d6e0054377401d83ba09fc19e8015054a197a00cc005017e0824309804b011a0262002c0bf006607d4002801d0e35005600183d7091a082c14983430b160a84274852b02f2073440c82270906048404840098036021c26980070036002c00481151042005401080190bfd00860018023091a0f6424c85950a5204540a381a08033000c1ec80070046086c0de848d09320a9c0e385950a52162c07984e10bd60a6c05481470bde169c2fa85e7059e06ec44985f7019a0a4c00c836500220cd4000807903fd00661228091056201bc02e40158006001c00d800b00461234004811510420f6424c85950a5207dc00a81510bc900560018007004612341ec84990b1613a401085950a5214ac2f5829b043617fc13e81d30b7a17bc2f28029059e03f41cb88190bed00262f182090016006c00a880f0011005600382450029002600182090362006c0058033017a00640038023053600241678003091a0f5c24c858b09d200842f28003091a0f5c24c85930a8e086434680cd01a217ac2fa85f70526139406084f90e7600c417787c4804702e4001401d8362001c1b982e3018611ec0ae82c2803308242f18039006601ac01d400b8036002c01784c50992001c0218019003a025c386401d800607b40ca801d03e2022409f86f10402082c1a1858b044203cc2958485090e084425c80fa803b000c08a80e90ca612ec009852d0a42036200cc0bf012e019c386827d005a000c13e80970d42176c0f6811501d2194c2228449088e12ec23c801305c614b401185210a6e19ac4498207019e080c27e82968017006c00e84c90016) (q (ReplayFast.packedGroup 2 0x1a0c1118323049a01b2001c4df0002135404b86828003006c00580090002025c00740018006006c00580070536000400287f300220b3c00640118002025c329400d800e025c00186b901d2187c378844501fa0052002c01b0016002400080b303ea001422f80bf000e14ec13585b3057a0552002c003000e) (ReplayFast.packedGroup 1 0xc000828a8007025c0018223000a0c8c1268007099a02da003c4d7000b000c0b580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h60 h64 h108 h123 h125
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z1500,(R Z2695 u124 124),(R Z3958 u12 12)⟩,⟨Z525,Z1749,(R u57 Z2922 57),Z4075⟩,⟨Z938,Z2029,Z3385,Z4154⟩,⟨(R u71 Z1171 71),Z2435,Z3833,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1530,Z2781,Z3998⟩,⟨(R u7 Z716 7),Z1820,(R u125 (R u121 Z3138 121) 125),Z4099⟩,⟨Z1000,(R (R (R Z2165 u74 74) u105 105) u108 108),Z3564,Z1000⟩,⟨Z1217,(R Z2563 u58 58),Z3877,Z1217⟩⟩,⟨⟨Z186,Z1584,Z2804,Z4038⟩,⟨Z804,(R u37 Z1885 37),Z3257,Z4116⟩,⟨Z1028,(R u60 Z2229 60),Z3645,Z1028⟩,⟨(R u57 Z1253 57),Z2639,Z3919,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z340 7),Z1644,(R u64 Z2867 64),(R Z4056 u42 42)⟩,⟨Z894,(R u101 Z1934 101),Z3317,(R Z4135 u42 42)⟩,⟨Z1124,(R Z2379 u78 78),Z3763,Z1124⟩,⟨(R u26 Z1395 26),(R u60 Z2661 60),Z3938,(R u26 Z1395 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u26 Z1507 26),(R u37 Z2712 37),Z3984⟩,⟨Z545,Z1754,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4080⟩,⟨Z952,Z2051,Z3424,Z4160⟩,⟨Z1177,(R (R Z2482 u108 108) u128 128),Z3854,Z1177⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1554,Z2788,Z4007⟩,⟨(R u71 Z736 71),Z1839,(R u125 (R u121 Z3149 121) 125),Z4103⟩,⟨Z1005,Z2170,Z3570,Z1005⟩,⟨Z1222,Z2586,(R Z3896 u12 12),Z1222⟩⟩,⟨⟨Z289,Z1589,Z2824,Z4042⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R u64 (R u60 Z3269 60) 64),Z4120⟩,⟨Z1053,(R u37 Z2285 37),Z3663,Z1053⟩,⟨Z1355,(R Z2645 u123 123),Z3923,Z1355⟩⟩,⟨⟨(R u71 Z366 71),(R Z1656 u128 128),Z2891,Z4061⟩,⟨Z906,(R u101 Z1938 101),Z3322,Z4140⟩,⟨Z1129,Z2404,Z3782,Z1129⟩,⟨(R u60 Z1403 60),(R u60 Z2667 60),(R Z3945 u12 12),(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u26 Z1511 26),(R u125 (R u101 Z2740 101) 125),Z3989⟩,⟨(R (R Z594 u74 74) u108 108),Z1765,(R u60 (R u57 Z3003 57) 60),(R Z4086 u42 42)⟩,⟨Z964,Z2056,Z3501,Z4167⟩,⟨Z1194,(R (R Z2487 u108 108) u128 128),Z3862,Z1194⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1571,Z2793,Z4011⟩,⟨(R u71 Z749 71),Z1850,(R u125 Z3193 125),Z4107⟩,⟨Z1017,Z2191,Z3577,Z1017⟩,⟨Z1226,(R (R Z2592 u113 113) u122 122),Z3906,Z1226⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1598,Z2836,Z4046⟩,⟨(R u26 Z869 26),(R u101 Z1898 101),(R u64 Z3273 64),Z4125⟩,⟨(R Z1075 u69 69),Z2329,Z3699,(R Z1075 u69 69)⟩,⟨Z1365,(R u60 Z2649 60),Z3927,Z1365⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1672 1) 37),Z2904,Z4067⟩,⟨(R Z915 u90 90),(R u37 (R u7 Z1971 7) 37),Z3328,Z4145⟩,⟨(R u7 Z1141 7),Z2412,Z3787,(R u7 Z1141 7)⟩,⟨Z1426,Z2679,(R Z3949 u12 12),Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u26 Z1518 26),Z2766,Z3993⟩,⟨(R (R Z598 u74 74) u108 108),Z1813,(R u60 (R Z3076 u58 58) 60),Z4090⟩,⟨Z994,Z2061,Z3521,Z994⟩,⟨Z1210,(R u57 Z2503 57),Z3868,Z1210⟩⟩,⟨⟨Z181,Z1580,Z2797,Z4034⟩,⟨Z794,(R Z1869 u108 108),(R u64 Z3219 64),Z4112⟩,⟨Z1021,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3609,Z1021⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2616,Z3914,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1634,Z2843,Z4052⟩,⟨(R u26 Z879 26),(R u37 Z1908 37),(R u64 Z3279 64),Z4131⟩,⟨Z1111,Z2366,Z3729,Z1111⟩,⟨(R (R Z1391 u89 89) u123 123),(R u60 Z2656 60),Z3932,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R u101 (R u65 Z1698 65) 101),(R Z2909 u128 128),Z4071⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),Z3352,Z4149⟩,⟨(R u71 Z1161 71),Z2420,Z3823,(R u71 Z1161 71)⟩,⟨Z1447,Z2686,(R Z3953 u12 12),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u26 Z1501 26),(R Z2697 u124 124),(R Z3959 u12 12)⟩,⟨Z526,Z1750,(R u57 Z2926 57),Z4077⟩,⟨Z945,Z2035,Z3386,Z4156⟩,⟨(R u71 Z1172 71),Z2463,Z3835,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1541,Z2783,Z4002⟩,⟨(R u7 Z719 7),Z1822,(R u125 (R u121 Z3142 121) 125),Z4100⟩,⟨Z1001,(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),Z3566,Z1001⟩,⟨Z1219,(R Z2565 u58 58),Z3881,Z1219⟩⟩,⟨⟨Z187,Z1585,Z2805,Z4039⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),(R (R Z3262 u123 123) u128 128),Z4117⟩,⟨Z1032,(R u60 Z2231 60),Z3647,Z1032⟩,⟨(R u26 (R u10 Z1305 10) 26),(R (R Z2641 u113 113) u123 123),Z3920,(R u26 (R u10 Z1305 10) 26)⟩⟩,⟨⟨(R u7 Z341 7),Z1646,Z2886,Z4057⟩,⟨Z897,(R u101 Z1935 101),Z3319,(R Z4136 u42 42)⟩,⟨Z1125,(R Z2380 u78 78),Z3775,Z1125⟩,⟨(R u26 Z1396 26),(R u60 Z2662 60),(R Z3940 u12 12),(R u26 Z1396 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u14 Z1508 14),(R u37 Z2716 37),Z3986⟩,⟨Z577,Z1755,(R u60 (R u57 Z3000 57) 60),Z4081⟩,⟨Z954,Z2053,Z3427,Z4161⟩,⟨Z1182,(R (R Z2484 u108 108) u128 128),Z3858,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1564,Z2790,(R Z4008 u42 42)⟩,⟨(R u71 Z739 71),Z1841,Z3158,Z4104⟩,⟨Z1008,Z2174,Z3572,Z1008⟩,⟨Z1223,(R (R Z2588 u113 113) u122 122),Z3900,Z1223⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1592,Z2830,Z4043⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u64 (R u60 Z3270 60) 64),Z4121⟩,⟨Z1064,(R u101 Z2304 101),Z3668,Z1064⟩,⟨Z1358,(R (R Z2646 u113 113) u123 123),Z3924,Z1358⟩⟩,⟨⟨(R u71 Z367 71),(R Z1657 u128 128),Z2892,Z4063⟩,⟨Z909,(R u101 Z1939 101),Z3323,Z4141⟩,⟨(R u7 Z1135 7),Z2406,Z3783,(R u7 Z1135 7)⟩,⟨(R u60 (R u26 Z1407 26) 60),Z2674,(R Z3946 u12 12),(R u60 (R u26 Z1407 26) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u26 (R u14 Z1512 14) 26),Z2753,(R Z3990 u42 42)⟩,⟨(R (R Z595 u74 74) u108 108),Z1773,(R u57 Z3012 57),Z4087⟩,⟨Z969,Z2057,Z3508,Z969⟩,⟨Z1195,(R u57 Z2490 57),Z3863,Z1195⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1572,Z2794,Z4013⟩,⟨(R u71 Z751 71),(R Z1865 u108 108),(R u125 Z3194 125),Z4108⟩,⟨Z1018,Z2194,Z3579,Z1018⟩,⟨Z1227,(R Z2593 u122 122),Z3908,Z1227⟩⟩,⟨⟨(R u71 Z320 71),Z1605,Z2837,Z4048⟩,⟨(R u26 Z873 26),(R u101 Z1899 101),(R u64 (R u60 Z3275 60) 64),Z4128⟩,⟨Z1076,Z2356,Z3706,Z1076⟩,⟨Z1384,Z2650,Z3928,Z1384⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1677 1) 37),(R Z2906 u128 128),Z4068⟩,⟨(R Z916 u90 90),(R u37 (R u7 Z1973 7) 37),Z3333,Z4146⟩,⟨(R u7 Z1145 7),Z2414,Z3789,(R u7 Z1145 7)⟩,⟨Z1428,Z2680,(R Z3950 u12 12),Z1428⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u26 (R u14 Z1519 14) 26),Z2770,Z3994⟩,⟨(R u14 Z602 14),Z1814,(R u125 (R u121 Z3132 121) 125),Z4092⟩,⟨Z995,(R u57 Z2076 57),Z3524,Z995⟩,⟨Z1212,Z2541,Z3874,Z1212⟩⟩,⟨⟨Z182,Z1581,Z2798,Z4035⟩,⟨Z801,(R Z1870 u108 108),(R u64 Z3220 64),Z4113⟩,⟨Z1022,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3610,Z1022⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2618,Z3915,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z332 71),Z1635,Z2855,Z4053⟩,⟨(R u26 Z882 26),(R u37 Z1910 37),(R u64 (R u60 Z3281 60) 64),(R Z4132 u42 42)⟩,⟨Z1120,Z2367,Z3753,Z1120⟩,⟨(R Z1392 u123 123),Z2657,Z3935,(R Z1392 u123 123)⟩⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z1712,(R Z2910 u128 128),Z4072⟩,⟨Z924,(R u101 (R u71 Z1999 71) 101),Z3353,Z4151⟩,⟨(R u71 Z1163 71),Z2427,Z3824,(R u71 Z1163 71)⟩,⟨(R Z1469 u61 61),Z2689,(R Z3954 u12 12),(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u26 Z1505 26),Z2700,Z3980⟩,⟨Z529,Z1752,(R u57 Z2927 57),Z4078⟩,⟨Z948,Z2048,Z3388,Z4157⟩,⟨(R u71 Z1174 71),Z2465,Z3839,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1551 u78 78) u90 90),Z2784,Z4004⟩,⟨(R u7 Z722 7),Z1827,(R u125 (R u121 Z3143 121) 125),Z4101⟩,⟨Z1002,(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),Z3568,Z1002⟩,⟨Z1220,(R Z2567 u58 58),Z3883,Z1220⟩⟩,⟨⟨Z189,Z1586,Z2806,Z4040⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),(R u64 (R u60 Z3265 60) 64),Z4118⟩,⟨(R Z1046 u5 5),(R u60 Z2240 60),Z3652,(R Z1046 u5 5)⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z2642 u113 113) u123 123),(R Z3921 u42 42),(R (R u26 Z1310 26) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1654 u128 128),Z2888,Z4058⟩,⟨Z902,(R u101 Z1936 101),Z3320,(R Z4138 u42 42)⟩,⟨Z1126,Z2382,Z3776,Z1126⟩,⟨(R u60 (R u26 Z1398 26) 60),(R u60 Z2664 60),(R Z3943 u12 12),(R u60 (R u26 Z1398 26) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1509,(R u101 Z2729 101),Z3987⟩,⟨Z578,Z1758,(R u60 (R u57 Z3001 57) 60),Z4083⟩,⟨Z958,Z2054,Z3488,Z4163⟩,⟨Z1183,(R Z2485 u128 128),Z3859,Z1183⟩⟩,⟨⟨Z141,Z1565,Z2791,Z4009⟩,⟨(R u71 Z740 71),Z1842,(R u64 Z3173 64),(R Z4105 u42 42)⟩,⟨Z1009,Z2175,Z3574,Z1009⟩,⟨Z1224,(R (R Z2589 u113 113) u122 122),Z3902,Z1224⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1595,Z2833,Z4044⟩,⟨Z864,(R u101 Z1895 101),(R u64 (R u60 Z3271 60) 64),Z4123⟩,⟨(R Z1073 u69 69),(R u125 (R u101 Z2310 101) 125),Z3670,(R Z1073 u69 69)⟩,⟨Z1363,Z2647,Z3925,Z1363⟩⟩,⟨⟨(R u71 Z368 71),(R Z1658 u128 128),Z2897,Z4064⟩,⟨(R Z911 u90 90),(R u101 Z1941 101),Z3325,Z4142⟩,⟨(R u7 Z1137 7),Z2409,Z3784,(R u7 Z1137 7)⟩,⟨(R u60 (R u26 Z1409 26) 60),Z2676,(R Z3947 u12 12),(R u60 (R u26 Z1409 26) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u26 Z1513 26),Z2758,Z3991⟩,⟨(R (R Z596 u74 74) u108 108),Z1787,(R u57 Z3013 57),Z4088⟩,⟨Z970,Z2059,Z3512,Z970⟩,⟨Z1206,(R u57 Z2493 57),Z3864,Z1206⟩⟩,⟨⟨Z178,Z1577,Z2795,Z4015⟩,⟨Z790,(R Z1866 u108 108),(R (R Z3210 u122 122) u128 128),Z4109⟩,⟨Z1019,Z2195,Z3589,Z1019⟩,⟨Z1228,Z2594,Z3909,Z1228⟩⟩,⟨⟨(R u71 Z321 71),Z1606,Z2839,Z4049⟩,⟨(R u26 Z875 26),(R u101 (R Z1904 u69 69) 101),(R u64 (R u60 Z3276 60) 64),Z4129⟩,⟨Z1083,Z2358,Z3716,Z1083⟩,⟨(R (R Z1389 u89 89) u123 123),Z2651,Z3930,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z493,(R u37 (R u1 Z1678 1) 37),(R Z2907 u128 128),Z4069⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),Z3335,Z4147⟩,⟨(R u7 Z1148 7),Z2415,Z3792,(R u7 Z1148 7)⟩,⟨Z1437,Z2683,(R (R Z3951 u12 12) u42 42),Z1437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u14 Z1520 14),Z2771,Z3995⟩,⟨(R u14 Z609 14),Z1817,(R u125 (R u121 Z3136 121) 125),Z4094⟩,⟨Z996,(R (R Z2086 u9 9) u42 42),Z3550,Z996⟩,⟨Z1213,Z2548,Z3875,Z1213⟩⟩,⟨⟨Z184,Z1582,Z2799,Z4036⟩,⟨Z802,(R u37 Z1873 37),(R Z3237 u61 61),(R Z4114 u42 42)⟩,⟨Z1023,(R (R Z2221 u108 108) u123 123),Z3620,Z1023⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2619,Z3916,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1637,Z2858,Z4054⟩,⟨(R Z887 u2 2),(R u101 Z1932 101),(R u64 (R u60 Z3282 60) 64),(R Z4133 u42 42)⟩,⟨Z1122,Z2369,Z3756,Z1122⟩,⟨(R (R Z1393 u89 89) u123 123),(R u60 Z2658 60),Z3936,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z522,Z1724,(R Z2911 u128 128),Z4073⟩,⟨Z926,(R u101 (R u71 Z2000 71) 101),Z3382,Z4152⟩,⟨(R u71 Z1167 71),Z2430,Z3825,(R u71 Z1167 71)⟩,⟨(R Z1470 u61 61),Z2692,(R Z3955 u12 12),(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u26 (R u14 Z1506 14) 26),(R u37 Z2710 37),Z3982⟩,⟨Z541,Z1753,(R u57 Z2928 57),Z4079⟩,⟨Z950,Z2049,Z3390,Z4158⟩,⟨(R u71 Z1175 71),Z2470,Z3840,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,Z2786,Z4006⟩,⟨(R u7 Z723 7),Z1833,(R u125 (R u121 Z3144 121) 125),Z4102⟩,⟨Z1004,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3569,Z1004⟩,⟨Z1221,Z2583,(R Z3895 u12 12),Z1221⟩⟩,⟨⟨Z190,Z1588,Z2817,(R Z4041 u42 42)⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),(R u64 Z3268 64),Z4119⟩,⟨Z1050,(R (R Z2245 u12 12) u42 42),Z3658,Z1050⟩,⟨Z1341,(R (R Z2644 u113 113) u123 123),(R Z3922 u42 42),Z1341⟩⟩,⟨⟨(R u71 Z365 71),(R Z1655 u128 128),Z2889,Z4059⟩,⟨Z903,(R u101 Z1937 101),Z3321,(R Z4139 u42 42)⟩,⟨Z1128,Z2389,Z3780,Z1128⟩,⟨(R u60 Z1401 60),(R u60 Z2665 60),(R Z3944 u12 12),(R u60 Z1401 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u14 Z1510 14),(R u125 (R u101 Z2734 101) 125),Z3988⟩,⟨(R Z593 u74 74),Z1761,(R u60 (R u57 Z3002 57) 60),(R Z4085 u42 42)⟩,⟨Z961,Z2055,Z3500,Z4164⟩,⟨Z1193,(R (R Z2486 u108 108) u128 128),Z3861,Z1193⟩⟩,⟨⟨Z160,Z1566,Z2792,Z4010⟩,⟨(R u71 Z748 71),Z1843,(R (R Z3183 u58 58) u61 61),Z4106⟩,⟨Z1016,Z2179,Z3575,Z1016⟩,⟨Z1225,(R (R Z2591 u113 113) u122 122),Z3905,Z1225⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1597,Z2834,Z4045⟩,⟨(R u26 Z866 26),(R u101 Z1896 101),(R u64 Z3272 64),Z4124⟩,⟨(R Z1074 u69 69),(R u125 (R u101 Z2316 101) 125),Z3689,(R Z1074 u69 69)⟩,⟨Z1364,Z2648,Z3926,Z1364⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u1 Z1666 1) 37),Z2898,Z4066⟩,⟨(R Z912 u90 90),(R u37 (R u7 Z1962 7) 37),Z3327,Z4143⟩,⟨(R u7 Z1139 7),Z2411,Z3786,(R u7 Z1139 7)⟩,⟨Z1425,Z2677,(R Z3948 u12 12),Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u26 (R u14 Z1517 14) 26),Z2760,Z3992⟩,⟨(R Z597 u108 108),Z1799,(R u57 Z3014 57),Z4089⟩,⟨Z992,Z2060,Z3515,Z992⟩,⟨Z1209,(R u57 Z2499 57),Z3866,Z1209⟩⟩,⟨⟨Z179,Z1578,Z2796,Z4016⟩,⟨Z791,(R Z1868 u108 108),Z3211,Z4110⟩,⟨Z1020,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3591,Z1020⟩,⟨Z1229,Z2615,Z3910,Z1229⟩⟩,⟨⟨(R u71 Z322 71),Z1633,Z2841,Z4050⟩,⟨Z877,Z1905,(R u64 (R u60 Z3277 60) 64),Z4130⟩,⟨Z1106,Z2361,Z3722,Z1106⟩,⟨(R (R Z1390 u89 89) u123 123),(R u60 Z2655 60),Z3931,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z512,(R u101 (R u65 Z1692 65) 101),Z2908,(R Z4070 u42 42)⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),Z3339,Z4148⟩,⟨(R u7 Z1149 7),Z2418,Z3821,(R u7 Z1149 7)⟩,⟨(R (R Z1444 u90 90) u124 124),Z2685,(R Z3952 u12 12),(R (R Z1444 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1528,Z2780,Z3997⟩,⟨(R u14 (R u10 Z659 10) 14),Z1818,(R u125 (R u121 Z3137 121) 125),Z4096⟩,⟨Z999,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3563,Z999⟩,⟨Z1215,(R Z2562 u58 58),Z3876,Z1215⟩⟩,⟨⟨Z185,Z1583,Z2801,Z4037⟩,⟨Z803,(R u37 Z1875 37),(R u125 Z3253 125),(R Z4115 u42 42)⟩,⟨Z1025,Z2228,Z3632,Z1025⟩,⟨(R u57 Z1248 57),Z2630,Z3917,(R u57 Z1248 57)⟩⟩,⟨⟨Z334,Z1640,Z2859,Z4055⟩,⟨Z891,(R u101 Z1933 101),(R u64 (R u60 Z3283 60) 64),(R Z4134 u42 42)⟩,⟨Z1123,Z2372,Z3757,Z1123⟩,⟨Z1394,Z2660,Z3937,Z1394⟩⟩,⟨⟨Z523,(R (R Z1737 u2 2) u42 42),(R u57 Z2920 57),Z4074⟩,⟨Z935,Z2011,Z3384,Z4153⟩,⟨(R u71 Z1169 71),Z2434,Z3830,(R u71 Z1169 71)⟩,⟨(R Z1472 u61 61),(R Z2694 u124 124),(R Z3956 u12 12),(R Z1472 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
