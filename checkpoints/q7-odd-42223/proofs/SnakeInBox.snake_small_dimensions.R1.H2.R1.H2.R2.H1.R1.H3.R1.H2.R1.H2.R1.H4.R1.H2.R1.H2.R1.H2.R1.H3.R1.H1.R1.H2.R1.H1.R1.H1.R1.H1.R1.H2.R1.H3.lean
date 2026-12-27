import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2295837 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 4228341803) (lf 66528037642341) (lf 14362001415)) (node (lf 10671562903) (lf 1613893) (lf 9445818464106941382832) (lf 116559775957036)) (node (lf 106113677910169) (lf 132505178546321) (lf 141303956250817) (lf 131954818023496)) (node (lf 35737416572945) (lf 139103322218709) (lf 3244363) (lf 35737416572945))) (node (node (lf 92369178460297) (lf 4362510381) (lf 1941613) (lf 123155503644696)) (node (lf 828750302635278472) (lf 110514274869385) (lf 17181909224) (lf 117659824472116)) (node (lf 24741763391493) (lf 14295793812) (lf 3547567) (lf 16644694136)) (node (lf 132503030833297) (lf 69825498701915) (lf 3457381) (lf 132503030833297))) (node (node (lf 1187857) (lf 69823216705567) (lf 139104127393965) (lf 116558702215196)) (node (lf 121506572230805) (lf 1679437) (lf 17181941980) (lf 12483067962)) (node (lf 127555698294953) (lf 5839069209) (lf 3227943) (lf 131955757547606)) (node (lf 12349513876) (lf 6510338141) (lf 3457393) (lf 12349513876))) (node (node (lf 1220629) (lf 17114325151) (lf 62129856946225) (lf 116559507521576)) (node (lf 10671579287) (lf 647239) (lf 141304359002353) (lf 136352327729216)) (node (lf 3288719399) (lf 14967070875) (lf 3350935) (lf 16643981414)) (node (lf 16711688377) (lf 1603338648727093284) (lf 3441021) (lf 16711688377)))) (node (node (node (lf 319495) (lf 1532058) (lf 66527500738601) (lf 85772107743256)) (node (lf 117658348617879) (lf 97926090784102505085681668) (lf 1007699) (lf 11543560236)) (node (lf 106113677893785) (lf 6107603027) (lf 9482770506747171700928) (lf 14227767375)) (node (lf 91880723694654925561987088) (lf 139103322218653) (lf 3211601) (lf 91880723694654925561987088))) (node (node (lf 112160656195725) (lf 8389140525) (lf 59930565189677) (lf 136349643374616)) (node (lf 10404369013426501156891) (lf 936859236700815496) (lf 140754200363192) (lf 131953475846196)) (node (lf 55528088969221) (lf 14899929286) (lf 3244303) (lf 17047347326)) (node (lf 132504104607889) (lf 69825364451415) (lf 3424615) (lf 132504104607889))) (node (node (lf 5436088337) (lf 106115691405471) (lf 1957999) (lf 10469818396)) (node (lf 720662262378037388) (lf 5436448781) (lf 14093884496544902529118) (lf 138550948364346)) (node (lf 1044936280432255112) (lf 6510256153) (lf 3408169) (lf 15033204832)) (node (lf 12752191638) (lf 6510223393) (lf 3252619) (lf 12752191638))) (node (node (lf 29138736029701) (lf 141300197744817) (lf 13577312605488510992432) (lf 11275124776)) (node (lf 14966579351) (lf 1695943) (lf 141304358969569) (lf 14227767363)) (node (lf 7449600047) (lf 68725718605909) (lf 3522881) (lf 138554572243056)) (node (lf 106115288703145) (lf 13208400242012188368934) (lf 3408255) (lf 106115288703145)))) (node (node (node (lf 22541666164741) (lf 4362559517) (lf 66527500509225) (lf 102264782405656)) (node (lf 10330320810210796666888) (lf 1630279) (lf 8523817079) (lf 139649520484396)) (node (lf 123708011454621) (lf 46734814781461) (lf 3162371) (lf 15033172047)) (node (lf 106114751783081) (lf 139103053652125) (lf 3473755) (lf 106114751783081))) (node (node (lf 647199) (lf 8389042205) (lf 68727060930637) (lf 94568469331996)) (node (lf 119857371906203) (lf 745549) (lf 8523833451) (lf 105565599039546)) (node (lf 1324083581899038726) (lf 6510272597) (lf 3473689) (lf 14227914836)) (node (lf 3557187603) (lf 123710025195679) (lf 3391851) (lf 3557187603))) (node (node (lf 10805715081) (lf 17114341567) (lf 69826572574767) (lf 139648446742556)) (node (lf 990879889489035404) (lf 14832738501) (lf 14093884494345342271550) (lf 12885549120)) (node (lf 7315267629) (lf 8120967241) (lf 3195179) (lf 138553498501216)) (node (lf 12752191638) (lf 1013431976714698912) (lf 3449251) (lf 12752191638))) (node (node (lf 99516339658901) (lf 869299194036617376) (lf 141303419363565) (lf 139649252048936)) (node (lf 53328528777241) (lf 62128917192781) (lf 141304358772929) (lf 16643981379)) (node (lf 1450033) (lf 68725718556701) (lf 3293509) (lf 139654889193596)) (node (lf 136901614280873) (lf 62129454243941) (lf 10200743943) (lf 136901614280873)))) (node (node (node (lf 92919001391241) (lf 8389091381) (lf 136904835670185) (lf 10201194520)) (node (lf 88520954929289) (lf 14362984647) (lf 8523800663) (lf 109963242962996)) (node (lf 123708011454609) (lf 121510330671253) (lf 3252619) (lf 1695846)) (node (lf 97318390276241) (lf 9298167940976811278492) (lf 3440993) (lf 97318390276241))) (node (node (lf 1433759) (lf 69823350956091) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 88521223397525) (lf 1695949) (lf 1711436586065690716) (lf 13893058618)) (node (lf 10920940892388331929636) (lf 6510272585) (lf 3178785) (lf 139652204838996)) (node (lf 3557072917) (lf 140202699612375) (lf 3342703) (lf 3557072917))) (node (node (lf 14027071633) (lf 12819325087) (lf 140203907735727) (lf 105564391079976)) (node (lf 6375858207) (lf 14832738445) (lf 140754602934462) (lf 123158187999296)) (node (lf 129754184654988) (lf 1794139) (lf 3522869) (lf 16643981412)) (node (lf 12416622745) (lf 1153045214430625952) (lf 3219847) (lf 12416622745))) (node (node (lf 98966516727957) (lf 9445602264933327044768) (lf 141303419314353) (lf 11543273516)) (node (lf 87046200935750735069642768) (lf 123709085556937) (lf 141304224686305) (lf 116561655005256)) (node (lf 62126769446959) (lf 139103053766869) (lf 3293511) (lf 62126769446959)) (node (lf 136902151184537) (lf 66528037642343) (lf 12482723847) (lf 136902151184537))))) (node (node (node (node (lf 4630585349) (lf 1556667) (lf 62129454227529) (lf 819207)) (node (lf 118208171548823) (lf 55531042054213) (lf 9445818463007429755056) (lf 117659287601196)) (node (lf 123705863954585) (lf 132506252353681) (lf 141303956119745) (lf 136352864600136)) (node (lf 62126769446953) (lf 123709890928797) (lf 3293515) (lf 62126769446953))) (node (node (lf 109961364504713) (lf 4362510365) (lf 62129722712165) (lf 10201366552)) (node (lf 828750302635262088) (lf 128106595147913) (lf 140754200363192) (lf 123157382692916)) (node (lf 55528357437477) (lf 120960574849172) (lf 3211529) (lf 16912449615)) (node (lf 106114751733905) (lf 53332690034719) (lf 3539301) (lf 106114751733905))) (node (node (lf 2214731785) (lf 11732417495893935505438) (lf 138554573168844) (lf 117658213859356)) (node (lf 121506572230797) (lf 5436448837) (lf 140754468831452) (lf 12483084346)) (node (lf 127555161366664) (lf 8120885273) (lf 3309863) (lf 136353804124246)) (node (lf 12349513876) (lf 6510338129) (lf 3482023) (lf 12349513876))) (node (node (lf 29138736029715) (lf 1581121) (lf 62129856716849) (lf 117659019165736)) (node (lf 12819095707) (lf 778319) (lf 141304359002337) (lf 138551351017536)) (node (lf 7449485359) (lf 122060556427418) (lf 3375425) (lf 16912449638)) (node (lf 12416524441) (lf 1603340847750348836) (lf 3473789) (lf 12416524441)))) (node (node (node (lf 581639) (lf 12752216218) (lf 57731139051561) (lf 92369177608216)) (node (lf 1253401) (lf 117111747322053) (lf 1007667) (lf 131952938975276)) (node (lf 123705863938201) (lf 5704933395) (lf 9482770506747171569856) (lf 14228774996)) (node (lf 97318524526761) (lf 139103053717709) (lf 3244369) (lf 97318524526761))) (node (node (lf 112161730035853) (lf 8389140509) (lf 68727060930661) (lf 138548666662936)) (node (lf 102815008792731) (lf 1044949476249747592) (lf 140754200363192) (lf 136351522422836)) (node (lf 55528894341157) (lf 122060220711062) (lf 3260687) (lf 117661971955796)) (node (lf 7084346957107568115856) (lf 69825364418591) (lf 3457383) (lf 7084346957107568115856))) (node (node (lf 5436219409) (lf 140200686117051) (lf 62129856929895) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 14093884496544902529086) (lf 139650460008506)) (node (lf 1342104577880981547) (lf 8120868937) (lf 3424553) (lf 15033221216)) (node (lf 1556664) (lf 12986944728738600452128) (lf 3375481) (lf 1556664))) (node (node (lf 46732801155093) (lf 141300197744801) (lf 13577312605488242360368) (lf 131952670539816)) (node (lf 1318945) (lf 1827023) (lf 141304358969537) (lf 14362001475)) (node (lf 12819243183) (lf 68725987057749) (lf 3547567) (lf 139654083887216)) (node (lf 106115288703129) (lf 13208400238713586106406) (lf 3441023) (lf 106115288703129)))) (node (node (node (lf 22541666230281) (lf 8389140539) (lf 136905372803273) (lf 105563317338136)) (node (lf 88520954929301) (lf 56630687899719) (lf 8121147495) (lf 102266661453876)) (node (lf 106113677861009) (lf 6241820741) (lf 3187075) (lf 15034081376)) (node (lf 132503030849705) (lf 9298167940976811344076) (lf 3318163) (lf 132503030849705))) (node (node (lf 647215) (lf 8388976669) (lf 68726792429645) (lf 98966515908636)) (node (lf 119859250970779) (lf 745551) (lf 8523833435) (lf 12482797626)) (node (lf 1324114368627269638) (lf 5839167561) (lf 3522841) (lf 131955623329876)) (node (lf 3959840787) (lf 140202833862871) (lf 3178861) (lf 3959840787))) (node (node (lf 11879456905) (lf 140200686117039) (lf 69826438324327) (lf 94569274638376)) (node (lf 1302559) (lf 15906480325) (lf 141304358756543) (lf 13893107776)) (node (lf 7315234853) (lf 6510157849) (lf 3178801) (lf 139653010145376)) (node (lf 1556630) (lf 1153045214564941984) (lf 3473785) (lf 1556630))) (node (node (lf 117108525703317) (lf 1153027620231119024) (lf 132507192107217) (lf 98967589650476)) (node (lf 53330676293661) (lf 62128917192777) (lf 141304224751857) (lf 16912449603)) (node (lf 26941189365801) (lf 123709890978005) (lf 3162439) (lf 26941189365801)) (node (lf 136901614280857) (lf 66527500755045) (lf 10469212167) (lf 136901614280857)))) (node (node (node (lf 110511187435657) (lf 3959791645) (lf 136355549880520) (lf 13892780056)) (node (lf 720660063086346376) (lf 1646665) (lf 7986798679) (lf 12080242740)) (node (lf 7084274890716363292816) (lf 14765695172) (lf 3326211) (lf 16107044943)) (node (lf 132503030833321) (lf 9298154428528259072156) (lf 3375461) (lf 132503030833321))) (node (node (lf 1695903) (lf 69823350956079) (lf 139104396091597) (lf 109961632350236)) (node (lf 88521223397517) (lf 1794253) (lf 141304224653533) (lf 116560715481146)) (node (lf 10920940892388331929608) (lf 8120967255) (lf 3244321) (lf 123159664394326)) (node (lf 1387137825643986964) (lf 9371954918371161129118) (lf 3375473) (lf 1387137825643986964))) (node (node (lf 14027202705) (lf 17114325179) (lf 131957436039342) (lf 109962437656616)) (node (lf 10805829783) (lf 15906480269) (lf 1153061708313116862) (lf 12885721152)) (node (lf 129754184654988) (lf 104576584825608357357961242) (lf 3326269) (lf 16912449636)) (node (lf 16711622837) (lf 1603340847951945796) (lf 3375485) (lf 16711622837))) (node (node (lf 116558702772373) (lf 1153027619828400288) (lf 9445818464107210014928) (lf 109962706092076)) (node (lf 88521357631641) (lf 132506252353741) (lf 141304224686273) (lf 117661166649416)) (node (lf 35737416605737) (lf 121510733455517) (lf 3342663) (lf 35737416605737)) (node (lf 136901614182553) (lf 62129454243913) (lf 12885426183) (lf 136901614182553))))) (node (node (node (node (lf 4630814725) (lf 12752216218) (lf 62129454227497) (lf 16643981319)) (node (lf 14429659287) (lf 55531042086981) (lf 1007735) (lf 123156845821996)) (node (lf 123708011454623) (lf 8855446076609906966728) (lf 141303419248833) (lf 138551887888456)) (node (lf 62125695639569) (lf 139103322218701) (lf 3342667) (lf 62125695639569))) (node (node (lf 95118293082253) (lf 8389140533) (lf 68727060930667) (lf 10201382936)) (node (lf 1269787) (lf 114912455598217) (lf 17181909176) (lf 12080414772)) (node (lf 29139809902597) (lf 1761367) (lf 3162383) (lf 16913129596)) (node (lf 132504104607913) (lf 69825498701911) (lf 3359079) (lf 132504104607913))) (node (node (lf 3288473609) (lf 12953575611) (lf 131957301805228) (lf 123155772080156)) (node (lf 88521223348365) (lf 6241787981) (lf 16980476124) (lf 131953878499386)) (node (lf 127555698237576) (lf 6510256201) (lf 3326247) (lf 138552827412566)) (node (lf 1482900) (lf 53332689952801) (lf 3359091) (lf 1482900))) (node (node (lf 46732801122323) (lf 4362592289) (lf 62129722499121) (lf 123156577386536)) (node (lf 14966579355) (lf 909391) (lf 141304359002305) (lf 139650862661696)) (node (lf 4228243495) (lf 1810525) (lf 3440961) (lf 17046683750)) (node (lf 16711622825) (lf 13134568226422339960868) (lf 3359103) (lf 16711622825)))) (node (node (node (lf 1122313) (lf 4362559541) (lf 66528037642281) (lf 94568200896536)) (node (lf 2214797335) (lf 13691846853) (lf 679987) (lf 136350985551916)) (node (lf 106113677893777) (lf 1744981) (lf 9482770506746634698944) (lf 14362001487)) (node (lf 106114751783085) (lf 121510330736797) (lf 3342673) (lf 106114751783085))) (node (node (lf 385041) (lf 3557138461) (lf 62129722662989) (lf 139648178307096)) (node (lf 120409073885339) (lf 1044949476249731208) (lf 8523849851) (lf 138550545711156)) (node (lf 55528894275589) (lf 14899929238) (lf 3326223) (lf 123159530176596)) (node (lf 8855301943827497320592) (lf 105784551419033653416149022) (lf 3539303) (lf 8855301943827497320592))) (node (node (lf 10805715085) (lf 12953575599) (lf 69826572574827) (lf 136349911810076)) (node (lf 990879889489084564) (lf 7315628109) (lf 14093884496544902398014) (lf 12885450816)) (node (lf 1417261) (lf 5704851481) (lf 3457321) (lf 131956428636256)) (node (lf 12752191638) (lf 141302345490593) (lf 3408249) (lf 12752191638))) (node (node (lf 46732801187861) (lf 141300197695665) (lf 13577312604388730732592) (lf 136350717116456)) (node (lf 35736342749209) (lf 1958095) (lf 141304358904033) (lf 819267)) (node (lf 16040468655) (lf 68725987057693) (lf 3178821) (lf 138555109113976)) (node (lf 136902151184565) (lf 108203214782563847118569510) (lf 3473791) (lf 136902151184565)))) (node (node (node (lf 40134926082057) (lf 3959857197) (lf 136905372803241) (lf 10201096216)) (node (lf 84122774184073) (lf 98530627489893313900199942) (lf 8121147479) (lf 105565196386356)) (node (lf 123705863905425) (lf 5704818709) (lf 3195139) (lf 819279)) (node (lf 132504104607919) (lf 8265136760400524181660) (lf 3342687) (lf 132504104607919))) (node (node (lf 9961593105864873607174) (lf 11658900732827557789724) (lf 68726792429613) (lf 102265050841116)) (node (lf 1286173) (lf 876623) (lf 8523833403) (lf 109963645616186)) (node (lf 1384489) (lf 8120885333) (lf 3195163) (lf 136353669906516)) (node (lf 1482805) (lf 123710025162911) (lf 3195245) (lf 1482805))) (node (node (lf 14026940553) (lf 140200686117023) (lf 69826438291503) (lf 98967321215016)) (node (lf 4228128799) (lf 13758931085) (lf 140754603065566) (lf 116561118134336)) (node (lf 11812577420) (lf 8120967193) (lf 3375413) (lf 835684)) (node (lf 12953526453) (lf 9445746397716005126304) (lf 3539321) (lf 12953526453))) (node (node (lf 117110136316053) (lf 1153027620231119008) (lf 132507192107185) (lf 102266124582956)) (node (lf 35736342700049) (lf 62128917192721) (lf 141304224751841) (lf 13422420040)) (node (lf 62125695688749) (lf 139103322218715) (lf 3211591) (lf 62125695688749)) (node (lf 106115288604825) (lf 57731273498697) (lf 11274616839) (lf 106115288604825)))) (node (node (node (lf 110512261177481) (lf 8389091373) (lf 131957033337000) (lf 116558433779736)) (node (lf 828750302635278484) (lf 44535120437257) (lf 2039929) (lf 13893009460)) (node (lf 8265006124671624741008) (lf 120960574849172) (lf 3350935) (lf 16107823216)) (node (lf 106114751766673) (lf 9298167940976408625308) (lf 3391845) (lf 106114751766673))) (node (node (lf 1695919) (lf 69823350956063) (lf 139104396091565) (lf 10469629980)) (node (lf 121506840682651) (lf 1794255) (lf 140754468831452) (lf 117660227125306)) (node (lf 10920940892388331913224) (lf 6510272537) (lf 3326241) (lf 14362116182)) (node (lf 12349513876) (lf 9371950412022486253726) (lf 3408241) (lf 12349513876))) (node (node (lf 7674638256168252833928) (lf 140200551866543) (lf 139654017433774) (lf 11274936360)) (node (lf 12819112095) (lf 1695823) (lf 140203706269886) (lf 12885737536)) (node (lf 15839109260) (lf 14967087323) (lf 3277119) (lf 17046683748)) (node (lf 12953526441) (lf 1603340847951945764) (lf 3391869) (lf 12953526441))) (node (node (lf 116560313385109) (lf 565315) (lf 8892402629997261095088) (lf 11543371820)) (node (lf 106113677910173) (lf 132506252353737) (lf 141304224555201) (lf 123158724870216)) (node (lf 62125695672361) (lf 139103053766813) (lf 3162443) (lf 62125695672361)) (node (lf 9150449853405299277976) (lf 62129454243881) (lf 1695751) (lf 9150449853405299277976))))) (node (node (node (node (lf 73735) (lf 12752216218) (lf 66527500738633) (lf 16912449543)) (node (lf 14429708439) (lf 55531042021381) (lf 974899) (lf 11543543852)) (node (lf 88521223381137) (lf 5839167571) (lf 9482770506747171700960) (lf 139651399532616)) (node (lf 62126769446929) (lf 123709890863261) (lf 3178833) (lf 62126769446929))) (node (node (lf 112711552966797) (lf 4362444829) (lf 68726792478821) (lf 131951596797976)) (node (lf 50029859676187) (lf 1044949476249747652) (lf 16712007864) (lf 12080431156)) (node (lf 55528894308389) (lf 6376054855) (lf 3211535) (lf 17046683727)) (node (lf 132503030800529) (lf 69825498701855) (lf 3408231) (lf 132503030800529))) (node (node (lf 5435957257) (lf 106115691405487) (lf 138554371571884) (lf 10469802012)) (node (lf 121506572181645) (lf 7315529805) (lf 2089087) (lf 136351925076026)) (node (lf 1044936280432255112) (lf 8120967253) (lf 3375401) (lf 139652339056726)) (node (lf 12819308695) (lf 6510321745) (lf 3391859) (lf 12819308695))) (node (node (lf 29139004497941) (lf 1441187619047604256) (lf 13577312605488510992464) (lf 11275108392)) (node (lf 12819095703) (lf 1712335) (lf 141304358969585) (lf 1695811)) (node (lf 7449468967) (lf 53332555816989) (lf 3473729) (lf 136355548954736)) (node (lf 16711622809) (lf 13208400242012188368966) (lf 3383707) (lf 16711622809)))) (node (node (node (lf 22541129293829) (lf 4362559533) (lf 62129453998121) (lf 98966247473176)) (node (lf 2214797321) (lf 14228750533) (lf 1666398940255895602) (lf 138550008840236)) (node (lf 123705863938193) (lf 5704933445) (lf 9482770504547611443392) (lf 14362992726)) (node (lf 132503030849709) (lf 139103053717661) (lf 3391829) (lf 132503030849709))) (node (node (lf 647185) (lf 8389042221) (lf 62129722662957) (lf 92369446043676)) (node (lf 120409073901723) (lf 647245) (lf 8389615675) (lf 139650057355316)) (node (lf 56628003282983) (lf 14430027926) (lf 3522835) (lf 14227898452)) (node (lf 3959857203) (lf 123710025195735) (lf 3359083) (lf 3959857203))) (node (node (lf 11879456909) (lf 12953575583) (lf 69826572574823) (lf 138548935098396)) (node (lf 990879889489084556) (lf 15906513101) (lf 14093884496544365527102) (lf 109964048269376)) (node (lf 3288703013) (lf 8120868889) (lf 3522857) (lf 136354475212896)) (node (lf 1507478) (lf 1153045214564942032) (lf 3424633) (lf 1507478))) (node (node (lf 46732801122309) (lf 141300197695649) (lf 132507192107241) (lf 138549740404776)) (node (lf 35736342732825) (lf 1712209) (lf 141304358904001) (lf 16107044931)) (node (lf 16040583343) (lf 68725718556749) (lf 3227973) (lf 139654620758136)) (node (lf 101716973658265) (lf 1908841) (lf 3539327) (lf 101716973658265)))) (node (node (node (lf 79791760533807327459983364) (lf 3959857181) (lf 132506789159081) (lf 109961363914776)) (node (lf 101715094462613) (lf 13826064583) (lf 8523800679) (lf 12080144436)) (node (lf 123708011454617) (lf 12544200348022960848916) (lf 3227907) (lf 1695844)) (node (lf 106114751766697) (lf 9298167940976811344028) (lf 3408225) (lf 106114751766697))) (node (node (lf 1695889) (lf 1564735) (lf 59930162339885) (lf 105563585773596)) (node (lf 85837127537679366701088780) (lf 12175328519692063703106) (lf 2072701) (lf 12482895930)) (node (lf 26940786663461) (lf 5839167513) (lf 3522845) (lf 138552693194836)) (node (lf 3557187621) (lf 140202833862815) (lf 3285391) (lf 3557187621))) (node (node (lf 11879587985) (lf 12819325103) (lf 110621361574202983892762670) (lf 102265856147496)) (node (lf 6375612447) (lf 15906611405) (lf 140754603065534) (lf 117660629778496)) (node (lf 15839133869) (lf 8120770585) (lf 3473717) (lf 16107044964)) (node (lf 12416622761) (lf 1153045214564843680) (lf 3187075) (lf 12416622761))) (node (node (lf 117110136348821) (lf 1153027620231053472) (lf 141303419347177) (lf 105564659515436)) (node (lf 53330676293657) (lf 101553310987325458780586000) (lf 141304224751809) (lf 13893173320)) (node (lf 62125695688745) (lf 123709890977949) (lf 3227975) (lf 62125695688745)) (node (lf 136902151184553) (lf 57731273498665) (lf 12080021511) (lf 136902151184553)))) (node (node (node (lf 110512261243017) (lf 8389091357) (lf 13355992209000642732074) (lf 117657945423896)) (node (lf 828746454143238280) (lf 114912455614661) (lf 206716307161192) (lf 116560312827956)) (node (lf 29140078370853) (lf 14765695124) (lf 3482023) (lf 16643981391)) (node (lf 132504104607917) (lf 1826911) (lf 3424613) (lf 132504104607917))) (node (node (lf 113261375897744) (lf 69823216705583) (lf 132507057627309) (lf 13892812828)) (node (lf 86322065875085) (lf 14631420108) (lf 17181941996) (lf 123157785346106)) (node (lf 101166882300040) (lf 8120885321) (lf 3211559) (lf 14362132566)) (node (lf 1507509) (lf 1843297) (lf 3441009) (lf 1507509))) (node (node (lf 82814444134824463330082835) (lf 17114325167) (lf 1974385) (lf 13892911144)) (node (lf 14966595743) (lf 663631) (lf 141304359002361) (lf 131954281152576)) (node (lf 129754184654988) (lf 14832853147) (lf 3309887) (lf 16107044966)) (node (lf 12953526425) (lf 13134568226422339960868) (lf 3416479) (lf 12953526425))) (node (node (lf 1237015) (lf 581699) (lf 9445818464107209818288) (lf 13892943916)) (node (lf 123705863954589) (lf 123709085524113) (lf 141303956250849) (lf 13422608456)) (node (lf 62126769446957) (lf 123709890928845) (lf 3195211) (lf 62126769446957)) (node (lf 1531963) (lf 66527500754985) (lf 14227767303) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dce20083f30ebd 0x1dcc3aa83f90ead 0x1cac19d872c8ee7 0x1cec19f86fc8eeb) (w 0xcec1a886fa8eef 0xe4415f47778eee 0x116426b477986fa 0x14942eb85528ef7)) (q (w 0x1df62ef85cc8aa7 0xe0425e477f8bba 0x145c2e485808f03 0xafa3c1c001056e) (w 0x163a3c2c375070a 0xe2c15f458f8bbe 0x14842b4478786f2 0x1e262e185a08ad3))) (q (q (w 0x1e361ee878b8aae 0x145e00085190a2d 0x173c28cc5d10ac9 0x1e4620a84a28f1f) (w 0x16923c9c1d90385 0x1e5e2cd87958bce 0x4fa3ccc1db0945 0x1d40e1479b8032)) (q (w 0x12923cfc1d90f3b 0x177c2ee47a183ce 0x1e8e03881c28bbb 0x14b23d2c02500b9) (w 0x15ec296c0350a3a 0x1ea603b81c48f4f 0x123a3d5c0ab0409 0x45401f45c58b8a)))) (q (q (q (w 0x156629085588f5b 0x1ebe1c38377057d 0x12fa3d8c5e70ac5 0xe3c26247b38842) (w 0x1ede22784688f6b 0x72a3dcc5d10b9d 0x179c2f247bb846e 0x16a23dfc59b0f7b)) (q (w 0x1ec42f245a98ba2 0x1ec63de85ba8bcb 0x16f23e0c4690992 0xe3c26047c38bba) (w 0x1f1e1c1831e8f8b 0x2223e4c2810641 0x1f2e0e581cf01ce 0xadc29385d90afd))) (q (q (w 0x179c2dd47cd806a 0x1f4607280b08f9f 0x12023e9c1db0949 0x13dc35547d5834a) (w 0x19623ebc6950d5a 0x2823ecc1eb03de 0x138c36c47db822e 0x167e2e8859e8fbb)) (q (w 0x12aa3efc3f9093d 0x13d425547e189ee 0x7ec0f786aa8fc7 0x1f9e1f9849e8fcb) (w 0x4fa3f4c4f30955 0x17642a847eb832e 0x19dc0d2868a8aa3 0x65c0cd86de8fdb))))) (q (q (q (q (w 0x176429a47ed8fda 0x127c3c782668a6b 0x10f425f478f8802 0x1fc620c84a68fdf) (w 0x16723f9c1ef037d 0x1fde2de87f58bbe 0x16723fcc191007d 0x148429b459d8efa)) (q (w 0xb9c17482aa8a6f 0x1fee12681c88efb 0x1ff60b580dd007d 0xa23ffc249007d) (w 0x20060aa815705b6 0x1e2e0dd878b07c1 0x135a401c6b9007d 0x13dc252480584a2))) (q (q (w 0x20261f983e0900f 0x178a405c1e3039d 0x7a40df480d8b86 0x37606e81c8901f) (w 0x174a408c1ef0f39 0x168424f851f8a3e 0x205621e84bc9027 0x129a40bc1e5094d)) (q (w 0x124c312481983e2 0xb4c16884bc9037 0x207e13081cc903b 0x120a0a4c19b0291) (w 0x19a2410c19b087a 0x13ec3f748238926 0x209e110868c904b 0x20a611082250d1d)))) (q (q (q (w 0x1282415c2250c55 0x9140e4482d89be 0x1f3e3e785a4905f 0x20c61298255007d) (w 0x20ce110820d0ce9 0xf6241ac8131011 0xe24085883785fa 0x20ee1c7831e9073)) (q (w 0x206241ec2f907b1 0x7bc3d148198832 0x21060b5813e907f 0x7c4421c0770385) (w 0x211e0f881be908b 0x1282424c3890981 0x1064255484b8826 0x213e12e8202909b))) (q (q (w 0x1332428c18b007d 0x91c3ff4853874a 0x147628e85848fff 0x136242ac0731075) (w 0x216627188578766 0x1b2242dc4170289 0x137c260485d841e 0x2186056820890bf)) (q (w 0x108425e4863857e 0x219e12b820290cb 0x21a610480ab007e 0xada435c1d7037d) (w 0x1fdc236457f8afe 0x21be03d81c490db 0x183a438c86b0c1d 0x113c2334873908e)))))) (q (q (q (q (q (w 0x2ac12c820490eb 0x21e603881c490ef 0x21ee084810b0db1 0x21f639984f90e59) (w 0x21fe35581270eb1 0x2206243848b0999 0x133e2688485099d 0x134607283610775)) (q (w 0x220e022804304cd 0x2216102836109b9 0x221e22783a5099d 0x144e289857d056d) (w 0x5b602b816d007d 0xafa2bec491093d 0x65401f48898876 0x124c32441958352))) (q (q (w 0xfcc323488b893e 0xfa445c88b0c92 0xebc19441938326 0x37c02b803e911b) (w 0x14ac2db855c911f 0x15761af80b08a57 0xc8a2dbc2450409 0x2140e7489186f2)) (q (w 0x1eb608187ac9127 0x4f244ac0e10165 0x124c3b241218242 0x26604c813e912f) (w 0x73244cc2db01a1 0x129244dc08503c6 0x2140e6489d83f2 0xa0c20183e4913f)))) (q (q (q (w 0x228e042832e9143 0x152a2c0c581056d 0x146609e82670a32 0x152a452c4f50ea5) (w 0x16741ee454b8ba2 0x161c2eb8524914f 0x147c2a648a9806a 0x1536013815c8a3f)) (q (w 0x1292455c0e50165 0xa4c1f348ad83f6 0x149e2938034915f 0x1682290c5210a65) (w 0xd2299c4b9101a 0xfa0c4c1890aa6 0x12922a9c19d031a 0xa0c1ed45a18a06))) (q (q (w 0x22c620984a8901b 0x74a225c44b0f05 0x36c06e48b3846e 0x22d606d81c881bb) (w 0x4f245bc4210989 0xada45cc127080a 0x89437245858b0a 0x22f60f481bc9177)) (q (w 0x151a3f4c4150fd1 0x7743fd45478f2a 0x22fe21d84bc8ff7 0xab620c801f0559) (w 0x173e2e785d10b7d 0x22b7c5c90add 0x342288c5d70a22 0x13322e8c025020e))))) (q (q (q (q (w 0x740a348c1895a 0x23161cf832c9187 0x72a463c4930e95 0xaec1cb48c984a2) (w 0x103424f4397873a 0x232e179846c873b 0x12020e8c08103a1 0x172466c2ed05ce)) (q (w 0x20c426c48cf8032 0x234e04280a091a3 0xfa46ac0850659 0x1fe246bc25f04c2) (w 0x47c33348d98346 0xbfc46848db8256 0x234627883b307ae 0xfa46ec2450cad))) (q (q (w 0x225a46fc24f049a 0xfe431248978922 0x42408b839691c3 0x120c16b82be91c7) (w 0xc4618883e08907 0x9da472c7af0c69 0xc043d248e78496 0xae415e83928f4b)) (q (w 0x23a61af82048727 0x1cea475c2d902b5 0x1a1a476c347066a 0xd3c31048ef824e) (w 0x14ac01a48f1868e 0xae415e839a8a57 0x86411888e491e7 0x234646886bc91cb)))) (q (q (q (w 0x23d617582e707ad 0x1eaa47bc44f0d85 0x6740c6803f0ffe 0x14942eb853891f3) (w 0xd2c1a386fc8a4b 0x149629280348a73 0x147615b851d0a79 0x14f612587ab0329)) (q (w 0x1eae1d583a90f99 0x23ee11882190c69 0x80a29ec53d11cd 0x86435848e784b6) (w 0x23fe1a386d891fb 0x1d5a480c02502a9 0x8643624903824e 0x241e09386c0920b))) (q (q (w 0x242647181df04e1 0x9c4050801b11bd 0x14e4042887b03be 0xe4c1a388ed11e2) (w 0x242e47f84b7061a 0x188a486c2190c21 0x742487c60b024e 0x237c478891183be)) (q (w 0x12dc1868393007e 0x23fc485819d031a 0x15f43bf84b88727 0x7c051477f895a) (w 0x242e1a7861a91ff 0x200a489c40d0af9 0x2456122824f0432 0x1c3c48bc0850655))))))) (q (q (q (q (q (q (w 0x246617482eb066a 0xe4e1c987af1216 0x16962f385a507cd 0x18da3d7c1e30395) (w 0x24761c9891b8462 0x189248fc3f90cd1 0x9144724921889e 0x12dc18688f3072e)) (q (w 0xe6c16b88ea872f 0xe5c25b830d11d2 0xd7426c439791f6 0x23960ef81cc8737) (w 0x23cc0ef81d1007d 0xe5c0c6819d122a 0x18221cbc30d096e 0xe5c475c231069e))) (q (q (w 0x23ce04381cc872f 0xe4e1c983971239 0xe5e12282190ce9 0x238c48ac1df04e9) (w 0x238e1cb830d096e 0x238c48ec34f0c19 0x248e07e803e91c7 0x24960d1819104ea)) (q (w 0xe5c18684b71211 0x249e1cf83289213 0x72a484c9091239 0xe5c48488e304da) (w 0x233c16c802a84db 0x238e1188630872f 0x8bc1c9826d0ced 0xe4e3de85ca84db)))) (q (q (q (w 0x81a3d2c01b0f49 0xbfc3674909815a 0xfa48ec34b07b2 0x17120c7c1a1031e) (w 0x240401f45c58bce 0x1b4c101825704b2 0x142448e803e9253 0x127412d825704b2)) (q (w 0x24761a386d90da6 0x72a494c9291235 0x24a447e492b84ae 0x9640c7891c9253) (w 0x24a4369826d096e 0x23f647e820311fa 0x1b4c10c88690d61 0x23f649488fd00ae))) (q (q (w 0x246a02bc0570ff9 0xd2c35a47fd91fa 0x11340c287cc91fb 0x1d5a48dc46708da) (w 0x23f248ec409081a 0x12dc28387a50432 0x914128827b093a 0x1ff40ef827111be)) (q (w 0x1e9428284428f4b 0x33c05982bb02be 0x91412788df004a 0x12dc0ef827b04e2) (w 0x1c4a3d2c7fd04da 0x86435c48fd87a2 0x1e940ef8271048a 0x91413847a58ffa))))) (q (q (q (q (w 0x145628a80009253 0x1ff4496c2450405 0x14ae2958242925f 0x132423480d9030a) (w 0x24c6265846902ee 0x2432499c1250a2d 0x1e963d2892f069e 0x1ff63fe81df1251)) (q (w 0x23aa494c1270c8d 0xfa23fec7a50ffa 0x1ff447d48eb889e 0xb9c47e47a58f4a) (w 0xbac26847fd85d6 0x23f6060855c89a3 0xef222ec2ed08b9 0xbac1dd43bd85d6))) (q (q (w 0x1dd647687748777 0xc1222dc2ed08b5 0xbac447430585ce 0x5b6176816c911f) (w 0x1372458c4ff1161 0xb7c17b48ed84b6 0xa56005829485ef 0xa2200bc007002d)) (q (w 0xb8c1d6428984fa 0x115e1728456875b 0x4ca098c0090261 0xfcc1ee41338012) (w 0x1f860fc87e0925f 0x1f7a3f3c4930fcd 0x233424149358926 0x628d80008907)))) (q (q (q (w 0x17a01ac5290069 0x160c15b405f8a5e 0xd6e2c8835a856f 0x107a28dc5b1083d) (w 0x171c247441f8b5e 0x107e2f3841e891f 0x1702294c5c30b55 0x177c28d452f8b86)) (q (w 0x123e2ef848e8a37 0x17a2a7c56b0a9d 0x175c2b9405f8ad6 0x15ce2ec85b48ad7) (w 0x15fa28ac5d90a29 0x17242bb457f8bb2 0x15062e485408aef 0x15c22bcc5930af1))) (q (q (w 0x164c15b45718b26 0x15162b08544856f 0x22adc5610ab5 0x9fc14a40018ac2) (w 0xba414b429585c2 0xa661748298852f 0x234229ec4ef0a79 0xe9446045618d72)) (q (w 0x160e11b824b0e52 0x8222c8c9290c5d 0x2bc2db459386be 0x16ae0d88516815f) (w 0x1722d7c0ad0b6d 0x1c1a180c01b0602 0x1c3a2d8c62d06ae 0x186a2dac7130676)))))) (q (q (q (q (q (w 0xcb22e0c71306aa 0x396058808701ca 0x170e0cb81f504e1 0x77c13881d10aa5) (w 0x66409f45c7848a 0x20412b803f0032 0x21422e4c1cf0396 0x48c09e45d78332)) (q (w 0x84411386748bb3 0x18c410786348bbf 0x10841ee45df8bbe 0x214609183dc8bcf) (w 0x234627b84f50db1 0x1f32494c18304cd 0x6fc351493785e2 0x13dc26f86e49273))) (q (q (w 0x19fc444868a9277 0x54207813c927b 0xe841d387cc881f 0x250614183e0927f) (w 0x113c26549438816 0x12644294945892e 0x1ef44a2862490a7 0x2526226857e928f)) (q (w 0xf524a5c1db037d 0x252c307494d85de 0x13dc1068612929f 0x21941ee49518982) (w 0x18444a8894e92a7 0x255614083e092a3 0x3dc35181db1271 0x179449cc4f504ce)))) (q (q (q (w 0x113c25a82390996 0x137c35786a7092e 0x12d44a245e58306 0x25661a4874a92af) (w 0x25644ab83490ea5 0x13d449c85630f7a 0x76c3dd818309be 0xca22f2c9510bca)) (q (w 0x11a249cc0870776 0x252c3eb49598fee 0x252c34945e58bca 0x1aa22f2c5e512b7) (w 0x179627985e51296 0x257607b80ef0c89 0x214a4afc69d057d 0x13024b0c4b50472))) (q (q (w 0x1fd41f045e58bca 0x25961fb83dc92c7 0x259e11d823d0069 0x6ec1f385290aad) (w 0x16ae2bb85ab052a 0x25a62b187bd099d 0x13d410683490d7d 0x25b61a488d092d7)) (q (w 0x25b249cc939065d 0x23ba4b5c4c112d6 0x83436248ef823e 0x25be36982be92db) (w 0x74a4b8c1e10945 0x93c2a9497380fe 0x25de13d827512eb 0x7840e7497983c2))))) (q (q (q (q (w 0x25444b585e492f7 0x25464ab87308bcb 0x60c13385630f7a 0x1ce439980f70472) (w 0x137c27986d50e5a 0x187426084f709ea 0x83c340496b8d76 0x1aec106869e92fb)) (q (w 0x155c3c4895292ff 0x260e10a86809303 0x11a22f2c5e512d5 0x113c4ab896b8f62) (w 0xd243a749858472 0x10844c2876f09c6 0x1cd40c18629098a 0x1b1c3ac8761080a))) (q (q (w 0x261e107868c930b 0x261c4c4c43d0989 0x261636389850ece 0x1f061fe844f0f81) (w 0x1b844c3c1d5037d 0x10144284985930a 0x26164c284c09317 0x13324c6c1670265)) (q (w 0x1e340dd498f8482 0x1d6443f84050f1b 0x6bc03584c50842 0x264639a86290d56) (w 0x264e226842308d1 0x265623583c5099d 0x1b824cbc42307b9 0x26443b384fb041a)))) (q (q (q (w 0x125c26449918d56 0x26442604999889e 0x17962f286c7130a 0x1cdc28183490ea1) (w 0x83437149858c56 0x1ab436489851323 0x8544bb868e930b 0x26144c881e10e4a)) (q (w 0x26164a586c90d5a 0x6524a1c1271285 0x252c356499b849e 0x17944c2876c933b) (w 0x9ec4ba86528bcb 0x78432f821504ea 0x8e44ab497589ee 0x25d41068658930b))) (q (q (w 0xa0c43283da92eb 0x25d44a5865490cb 0x197c15f49758cae 0x19bc4ba866c933f) (w 0xa142bf45e58bca 0x132a4bac99707c2 0x268625a823f08a2 0x11b423482f11291)) (q (w 0x12d41d3898e9293 0xb9417184c8931f 0x35406b84cc9347 0x60407a826681ab) (w 0x1c4427c871a8303 0x26961a785e48e23 0x269e27e84fb0e99 0x26a600880050279)))))))) (q (q (q (q (q (q (q (w 0x11aa4d5c8b708d9 0x1b924d6c2df05ca 0x13f43a947dd8fba 0x7540e049af89ca) (w 0x26ce106860e9363 0x26d631684e311e1 0x172c3de89850c49 0x26d4248840d093e)) (q (w 0x6cc185848e936b 0x83c4c4860c8367 0x149a4c4c9b50c4e 0x2526236894905ea) (w 0x262430984fd11e1 0x4ea4c4c5e5134a 0x49c1ee49a58266 0x26de1a78610936b))) (q (q (w 0x19da4c4c5e51312 0x257a4dcc17d0306 0x1d524ddc6730882 0x22224dec3ff0812) (w 0xafa4dfc7570e2e 0x10f422089c18e3a 0x132c0b381389387 0x5ce25a823f02e6)) (q (w 0x27164b7843b0dbd 0x1cb24c4c9890981 0x272627189c786aa 0x11b41cf82ef07a1) (w 0x8e40c1850f099a 0x14bc25a849d04c6 0x127c2e587bd0ba6 0x1c2c15f49cb8922)))) (q (q (q (w 0x272c4c386d4939b 0x1ce4210843d0e66 0x15bc01a49cb9392 0x26a417882f50512) (w 0x263c0be846d081e 0x13f427d872d0e66 0x48c36a817307ca 0x14bc4e58681041e)) (q (w 0x174c3de854f0fea 0x127c2e585d50b9a 0x1ce424887090bfe 0x131439784211392) (w 0x26d439741738d76 0x127c2e687f50842 0x1a7c26287390922 0x1cba0b9c9c902e6))) (q (q (w 0x187426081730812 0xafa0b9c5e51312 0x22a417b49898e4a 0x26a60ea88c89153) (w 0x5cc315834f0e6d 0x4a409e41738bca 0x4409049c98022 0x9ec4cd82748243)) (q (w 0xd3c305499b83aa 0x94442b49cb8cc2 0x17940b989ca90af 0x1bb430187cc8bcb) (w 0x10ac39746038e2a 0xb7c17284668ddb 0xdbc21884b89397 0x146c10084ca86df))))) (q (q (q (q (w 0x23cc2a9451b889a 0x1c2c11b81d504e2 0x1ef41a1872b12a2 0x13c439c857d0b96) (w 0x1a0436a83550e5a 0xd5c37c4951843a 0x84c1a78950939f 0x84c36a49518bca)) (q (w 0x274e46f827093a3 0x1ccc4e88505138d 0x25462f28951069e 0x271e10982190d29) (w 0xd3c4eac2190d3d 0x25462f2895113af 0x184a4ecc42b0c45 0x206c24f49db8426))) (q (q (w 0x18b4248851a9037 0x12e41b5862109e2 0x172c3de84af084a 0x11a228dc5cd0bba) (w 0x149c02589219242 0x18642f886151236 0x274a48dc5d30a5e 0x185c1e881d505fe)) (q (w 0x154c266834b073e 0x186c48d80d30482 0x15fc1b586210c1a 0x172c3de84911342) (w 0x17741b784b906d2 0x186430a84af0b9a 0xdac31084f10c5a 0x12bc2e685dd0972)))) (q (q (q (w 0x146e4ec851b043a 0x146c313850511e1 0xa1c09483e08a37 0x276c28d881a9237) (w 0x206e10c860e8a37 0x17944a8861d0a36 0x1f341d582948a37 0x1e921d5c5810aee)) (q (w 0x26dc35d4951833e 0x1f3228dc51b136f 0x4e24e9c5f30c72 0x17924ecc16702c6) (w 0x25da4eec34f13a2 0x87434089df83aa 0x17941a789dd0e16 0x277c30649dd8a36))) (q (q (w 0x27744ed861b043a 0x179228dc5e50a36 0x146c40d851b13ae 0xd3c35d451b8bca) (w 0x26f428d89b69037 0x78446f82748a37 0x11a409b83e8936f 0x128a4ebc44f092e)) (q (w 0x7842d049db89d6 0x20de27f88368b43 0x9ea4eec43510a1 0xe9426449df833e) (w 0x67c13b49e18932 0x8940df869293c7 0x14bc4eb83dc93cb 0x17842f187950b3e)))))) (q (q (q (q (q (w 0x1b0c21584b90bb6 0x275e25683ef0d82 0x279e26487b108cd 0x45c00d88df04f1) (w 0x10a442849e983be 0x2144f487da8853 0xa3418d49e983be 0x1e9e3d3829493d7)) (q (w 0xf9a4f6c1e10949 0x14542ba444b8896 0x1e0a225c44b052a 0x1e9a4f7c42d0846) (w 0x1e9e1f483e7025e 0x16024f8c34d0e09 0x1ab22bbc2950aee 0x88c37145818fa6))) (q (q (w 0x99c294856693e7 0x27de0f284a493eb 0x13fc2508413052d 0x64e0d3819293f3) (w 0x271a096c12d0375 0x1ab24fdc6b11296 0x159a4fec94b041a 0x84c4f249ff8a5e)) (q (w 0x894109869293cb 0x280e40e828c9403 0x281618f82d10519 0x1302503c4df0949) (w 0x282e1c08a0989ea 0x1f2a3c3c6b90f0d 0x13d42504a0d83ae 0x1e1e3c384c0941f)))) (q (q (q (w 0x195a508c9ff08d1 0x76c3494a1383ca 0x285e1c084c0942b 0x282650486b90f09) (w 0x1e1635c87850981 0x1a4a50cc37d057d 0x13dc4f64a1b930e 0x4340d1827a943b)) (q (w 0x3f43fc8272943f 0x7dc50f89b711be 0x26de0fb84a48ff3 0x99a510c7cf07cd) (w 0x10143604a2381ee 0x13042208a18944b 0xde42604a278d72 0x28ae21784689453))) (q (q (w 0x12fa516ca2108d5 0x88c4198635144e 0x256e4ad8a1d0d62 0x166a4b2c12712c9) (w 0xf242354a278b4a 0x15a42978a2f84ce 0x113c44385ef0bda 0x24de17a89369463)) (q (w 0x195c0c187bb1461 0xce435a84190d86 0xfbc36586bf0d7a 0xfbc14883e69467) (w 0x228c3084a358d86 0x12cc2644a3786a6 0x99c1e48a2c9473 0x16b432b85690306))))) (q (q (q (q (w 0xa4414b8a350832 0x28ba1e4c6c307de 0x195c2b4852f0306 0x133c20c85ef0bda) (w 0xca451b839f0d6a 0x1b0c22784970792 0xde418f43c987de 0x1b2c1e486be945f)) (q (w 0x1b142538a330f76 0x1ac44ad84df09e6 0x1e9a1e4ca09143a 0x60c17a83c513ea) (w 0x27d625987cc878b 0x251426784b1127d 0x21435e4a33889e 0x23de47b846a946b))) (q (q (w 0x28de11d817904cd 0xfb24fac4b113e9 0x22e436042938526 0x1afc19e861087db) (w 0x1af450483c903ce 0x28f61c788b69477 0xf1251fca130791 0x125c267846b074e)) (q (w 0x1ef429786c3089e 0x184451185630ace 0x1afc2fc86b703ce 0xf2426f86cb1412) (w 0x28ec51f8183064a 0x1ac44ad84f30d8a 0x24fc26443c5943a 0x113c17a87a69483)))) (q (q (q (w 0x4c1f64a43892e 0xc942fc86b70f4e 0x79c308823d0306 0x1b1422785a90792) (w 0x152c361849709e6 0x28fc50e86b1078a 0x256c26f86cb1476 0x145c03185aa87db)) (q (w 0x153c483813d0022 0xbd452180350b5a 0x1adc227849708d6 0x8f419285f90d66) (w 0x18441f685bf0476 0x137c36583c503ce 0x60c1e48a090d7e 0x13cc3628a3b147e))) (q (q (w 0x1b0c50e86b112b6 0x1b12008c3c9142a 0x444ad84f3144a 0x1842008c3c91426) (w 0x4435f81e706a6 0xc6a008ca090792 0xf261c083c59406 0x18d21f6c55304e5)) (q (w 0x195c08489d706da 0xa5c15184190142 0x13ac35f832f0d96 0x4436489ed0b42) (w 0x49c50d436d83c2 0x12b4498454b87ba 0x13ac25245ab889e 0x16fc2d586cb120f))))))) (q (q (q (q (q (q (w 0x152c2cd859f0f7a 0xfbc2fc86b70d62 0x1b0421584190cae 0x79c00886c90936) (w 0x28040ed89e48b57 0x279614083da92b7 0x152e2a587bf0991 0x1b240f0895b0d61)) (q (w 0x134c0e547bf8022 0x282620984a69407 0x13fc35f83530d6a 0x113c1e0854a9427) (w 0x195c36189d7092e 0x1b041f784190856 0x12b41a986b5094e 0x13ac28186cb0d7e))) (q (q (w 0x284c362895b0d62 0x152e3df80110d92 0x1b0c4bd85ab1469 0x18443df84a70d62) (w 0x1ac428086c50a96 0x2141b684a68b57 0x1efc35a83390d7a 0x1404362854b0c22)) (q (w 0x1ac42d585030d7e 0x4600886c912b6 0xdb624c844f115d 0x23aa2a5c297065d) (w 0x113c1f345ab87e2 0x21d2457c3f1092e 0x1f321fdc2f307f6 0xc8a475c451089a)))) (q (q (q (w 0x8f43e6497b8502 0x49c09c49d78476 0x442524a13880a 0x237c1f640118f7e) (w 0x26d21f6c10d01fa 0x7943c847bf8856 0x285627384a2936b 0x11a250dc0730639)) (q (w 0x113c4b54a258a5e 0x1dc3e3496b928a 0x28d63fa83da8f8f 0xd742414a3b8bd2) (w 0x144029883707ae 0x13fc17e82ab0042 0x28fe0f68906906f 0x290e0fb85030951))) (q (q (w 0x1362522c3f112d5 0x13ac4188275111e 0x223e0d1819103ee 0x2772523c419052d) (w 0x20440f4a498fea 0x124c1ff849e903f 0x4436386c31497 0x9cc45a816c949b)) (q (w 0x11b245ac25104ea 0x1b02022c045008e 0x443638a4f8802 0x15ae2b5858694a3) (w 0x248a529c6b90ef1 0x49c1f24923821a 0x208627c882087cb 0x5860b1816107d1))))) (q (q (q (q (w 0x27a0b1c43d0f01 0x28204fc0a301b6 0x9da3c0c1e30102 0xec42a98803049a) (w 0x1ae41168675057e 0x200e2df846c8763 0x1ac408b83b107a5 0xf6441e82ff0446)) (q (w 0xec611186b1022e 0x3424f851f0279 0x77c0b887db0922 0x15844f480850d96) (w 0xe0435d83350d7a 0x1ae41d882310d92 0x49c00886c70812 0xec611186b1022e))) (q (q (w 0x13f428fc2310d91 0xec611186b10762 0x1446288856d0511 0x1843fa87c907c1) (w 0x118452045618b9a 0xc09e818502ee 0x122c0d883e10a22 0x1adc35d85610376)) (q (w 0x153c2ac85cb0f7a 0x139436584910baa 0xa6c2e687f5132e 0x1b1421686b30bf2) (w 0x1b2411186b109f6 0x49c1d886bf0462 0xf7400886c70812 0x1afc1a385cd0fea)))) (q (q (q (w 0x1b1c20481270762 0xd1c35d87870022 0xec435f82310d92 0xec652680110d8e) (w 0x1e1c27e83510d7d 0xd2c35d82230d62 0x4436383b10d6a 0x206a1d8c6570a3e)) (q (w 0x13f400886c70f0e 0x88c35882310d92 0x1afa2b0c3b10c22 0x1b1c2b0856d86aa) (w 0xec61d886110022 0x88c35884fd0f09 0x44c46f451f8a3e 0x7c042889b0142))) (q (q (w 0xd4419d86b50d7a 0x158600886c70d72 0x1ace217812b07b9 0x147c35f81f50ac1) (w 0xec611186b10762 0xec4308851f0ad9 0x6ea1d8c0110d8e 0x18e09381b100c6)) (q (w 0x27aa28fc7211111 0x18fc15f45618702 0x1e1611889f28adb 0x14e0a080530289) (w 0x25123c3c59f07b9 0xf0c26447db8f76 0x1ef41f8844f10ea 0xf0e2f1852f0bb6)))))) (q (q (q (q (q (w 0xf061e083c713cd 0x107a070c0e10111 0xa9a1e3c93708c6 0xae417382e9051e) (w 0xa9e1f883e8851f 0x118e17682eb09a9 0x206e27585010ed5 0xf722d5c4970b55)) (q (w 0x2226215883d87e2 0x128a3bdc2530ef5 0x91413944a389be 0x1b5427b87369137) (w 0x1d7c28086dc926f 0x1b9427386de932f 0x13cc371481b9036 0x13dc3b449e98dbe))) (q (q (w 0x1a224f4c9e90a02 0x1a024f9c6dd02fe 0x1a42520c6d502fe 0x1a0a526c68f09be) (w 0x72a52ac6d702fe 0x10645214a5784b6 0x12b42158a449487 0x8ec22a84ca948b)) (q (w 0x17a44f04455892e 0x1f0c25c4a59891e 0x296e3dd8a448f87 0x19ca52ec2450395) (w 0x1a3a52fc219043a 0x298652f86ad042a 0x11a252cc44f14b1 0x14c0d647cf8f9e)))) (q (q (q (w 0x87c31b41ad8282 0x2816502832094c7 0x248a510ca2108cd 0x299613d827304a6) (w 0x1202533c25b09ad 0x12b4264445d88ba 0x73c07381ca94d3 0x29ae24b862481cf)) (q (w 0x24941394a6d8c5a 0xaec1ae89ea924b 0x29be14b83291272 0x20f23fcc4f70ff1) (w 0x21d2538c12b085e 0x1fde2178a710fee 0x29ce2d485eb12ad 0x29d64928a1f11bd))) (q (q (w 0x29de14888af0d4d 0x1a821e3c465078d 0xafa53cc6990672 0x13fc2544a7b8e52) (w 0x24ec2604a7d882a 0x2a061ae83bc94ff 0x4e2541c4f30fdd 0x112a542c3fd0306)) (q (w 0x56a225c3090616 0x4436340c38186 0x2a1e39082be8d8f 0xafa544c6b9057d) (w 0x26bc3ee4a8b8cfe 0x241e0fc89068fbb 0x27f249ec9c31279 0x256c4fd49af8426))))) (q (q (q (q (w 0x1dee277877a92b7 0x1302406c3f51019 0x104c41b49fb89f6 0xdb61f8836c906f) (w 0x5ca2e4c1e30b91 0x18f44e94173826a 0x144613e851093a7 0x29d23dfc3fd0f7d)) (q (w 0x77452e49fd83ba 0x24fe171893e94eb 0x1f023d5c2e30f55 0xb9447547c1892e) (w 0xeae17183aa91d7 0x24c21e3c2df078d 0x125c1e149319346 0xeae13f83aa8787))) (q (q (w 0x12f2546c1dd1191 0x2b41b14a8f86f2 0x29f60fd8a7c9523 0x152a549c43f1311) (w 0x1440a1454b9096 0xecc44087708287 0x2440dd875104ca 0x14c41cf801506a6)) (q (w 0x2622132c5ed0aae 0xc8418f82d106ba 0x1e2168c32900c2 0xc6c1ae8989071a) (w 0x1e241f082810642 0x49c0da82d104ca 0x18ac1a687370652 0xfbc2a5807f0eb6)))) (q (q (q (w 0x19bc20982970e0a 0x79c37184a1082a 0x1fe2c084a513da 0x3e2132c40b0bb1) (w 0x2b406742d18a4a 0x14c62df84688a4b 0x81a2a5c44f12b1 0x10343c34247848e)) (q (w 0x6140bb893e8b03 0x1d3c27687668bb3 0x13a436c47878ede 0xb5c26048818dca) (w 0x2a5e26f8a95897e 0x2a66145838d0635 0x153614682d30a99 0x153418d838d057d))) (q (q (w 0x304190454d90c2 0xfc433440c18636 0x1d7a54dc6670cd6 0x1d5a54ec3f7080a) (w 0x2a6c54e875507fa 0x1aa44a286a69537 0x153454c82be953f 0xce4331454d90c2)) (q (w 0xafa331c6650cb6 0xce43674aa18882 0x9c15f4aa38db2 0xd4c3164aa590c2) (w 0x19940c1874c954f 0x1aa40c186549553 0x19c452286689557 0xf42556c6670cd6))))))))) (q (q (q (q (q (q (q (q (w 0x89432c4aaf8706 0x1b6a558c6550cde 0x17a40c187f51112 0x2ace256894512d6) (w 0x2acc37282250d5d 0x2ad611286dc9567 0x167624f859d125d 0x1d643b3842b0ed9)) (q (w 0x19ac48186a8956f 0x2ae62eb81549207 0x1aa255dc42b0efd 0x23e40aa4abd844a) (w 0x113c3b14abf954a 0x127c2e9852f08d2 0x2ae2560c4910802 0x1dc2561c66f10ee))) (q (q (w 0x1084550875b1582 0x5c44308aa502ba 0x2b064738aa502aa 0x1da2562caa502b9) (w 0x2b045628aa11526 0x2a845494ac190c2 0x26541334ac782ba 0x224a4cac5650b7e)) (q (w 0xa444934ac983ce 0x1e543de88af1332 0x2b2e11b8202924f 0x1d8c47387b70ee1) (w 0x49c1ee859f0b7e 0x1d6c3b4899d080a 0x1db42108ac302e2 0x2a945628ac11542)))) (q (q (q (w 0x152c4b247b790c2 0x78452e4ac1880a 0x2a943db81549587 0x1ede5528861158e) (w 0x1a82299c3650a65 0x17a42654ac58932 0x2b3613686d4958f 0x98c55982250d4d)) (q (w 0x1d5409386a6959f 0x1a9452286ae95a3 0x1a52569cad1044a 0x55447c86db024e) (w 0x2b5e215875495ab 0x2ab60b8818f1559 0x2ace36e8ab30dbd 0x2ac45598acf1579))) (q (q (w 0x2b52558ca9b096e 0x5540b88aad15a6 0x89435249039206 0x2ace55e842b155b) (w 0x1b743728a450dbd 0x5c45598a458db6 0x240c558842102b6 0x3ac1ec874a9207)) (q (w 0x1d8444b878f068e 0x12b44b587550e62 0xf6403888f09563 0x225c3c780eb01a2) (w 0x2ac43ae87390ede 0x2ace07582669563 0x17543a6856907b2 0x1d9c24b849f068e))))) (q (q (q (q (w 0x2ac4399875f0ed6 0xb5c1678509148a 0x5744a581710842 0x2a6c55f890302aa) (w 0x218c3db84b70a9a 0x2a9443b8ab911ce 0x63c21f815a9207 0x29145658902948b)) (q (w 0x240e552886310ee 0x1dba2a5c54b1079 0x1d82522ca4b089e 0x11a452287650afa) (w 0x173e2e78468948b 0x2a96073892b007d 0x2492519c2f11465 0x2562492ca1f0ffe))) (q (q (w 0x113c4acca7107e2 0x10bc0bf825b0ee2 0x287c12286e2943f 0x1a3c3b1875b0406) (w 0x211c35687251206 0x25662178958943f 0x1d4a558c1e50395 0x1c1c27a846d05e6)) (q (w 0x6b453d8419152a 0x16fc10480ad08be 0x5fc538842f0b3e 0x72c12d86af0d22) (w 0x98c42381e51256 0x12fa55cca1f07e2 0x1d9426f8a97088a 0x2ae650f845f1572)))) (q (q (q (w 0xbac39484df09a9 0x28642604abf85da 0x286655f84df152e 0x2afc4818ab90eba) (w 0xce433d4ab9943e 0x98c0bf8a55159f 0x2b3e567868294ab 0x113c53c8a5512b2)) (q (w 0x2b4e0bf895894ab 0x113c52a86a30d0a 0x100c179886c94ab 0x1d2c37f812b1142) (w 0x1a2435389f30e62 0x1a7c40686988807 0x1a04406867a90db 0x16f43fa886d12b2))) (q (q (w 0x21d2436c3f108d2 0x167c2df868505e6 0x5fc520867b101a 0x100c1f8844f10da) (w 0x15c0a1440384c6 0xab403e80d1023a 0x884352411d8832 0x98c08e84030d0e)) (q (w 0x80c10480ab0636 0x108416d82d3059e 0x2a541c884f5098a 0x4764318903108e) (w 0x1bda0a1c4f51091 0x1c3c156c3390fe2 0xba417581e50652 0x2ae408e81430e26)))))) (q (q (q (q (q (w 0x13dc492411d943e 0x1ef451942db83ee 0x25643fb859b02ea 0x8dc36d83f114e2) (w 0x79455281cb0082 0x1b740a186d9089e 0x1b442fd89030cee 0x211c16d86950d9a)) (q (w 0x100c50c86e48807 0x2f413d42db85b6 0x130422281970412 0x1b4c0fb84f7097e) (w 0x287c08e82db0572 0xe241ea411d88be 0x119a16dc4fd0222 0x15b21e3c469078e))) (q (q (w 0x894115869d0f52 0x1c2c201c2bd0572 0xa3c37b480d868e 0x12e2147c70b0696) (w 0x1c2c189c3db0626 0x173420187f50bba 0xfbc38b8721093e 0x6fa201c497095a)) (q (w 0x204c1ee41ed83da 0x1672431c12b1027 0x1c8424b859d87e6 0xbb447689b50e52) (w 0x218a436c12b05d6 0x1ca4390849707e6 0x218e43684e109e6 0x1084431886b0d39)))) (q (q (q (w 0x21b6407869c90c7 0x118a450c6b9042a 0x83c36949f389c2 0x26fc43186b91142) (w 0x111c38e8719057a 0x1df2431c67f0572 0x218c32f48a1803e 0x26fe194870e90c7)) (q (w 0x226a50cc4630e51 0x89454486d303ba 0x287e15e82b90432 0x4fc01180711001) (w 0x287c34e81d7037a 0xbb42408417006e 0x1ca2011c19b05ce 0x12b4544880191da))) (q (q (w 0xbac15c82ed095e 0x89434e4a33857a 0x7740eb86d3154b 0x66c01184770282) (w 0xaf44e18a930cbe 0x118a011c71d10c6 0xf5a23bc72909ce 0x218e17382eb0222)) (q (w 0x1c3c2c181e104e5 0x15b443187130652 0x140410c82310d8e 0x1ef411286d3033e) (w 0xbac15c89650b36 0x125c24e82e9057a 0x252c34e447788ee 0x1df223bc4770b07))))) (q (q (q (q (w 0x108423b40218042 0xaf44e18a930e32 0x1b4a23bc0230e3a 0x1b1c10182450442) (w 0x252c24e869d042a 0x11de38b84770cfe 0x16d23bec11711e9 0x1df430d45b5922e)) (q (w 0x218e2ce87188efb 0x233427087290922 0x19fc22381ab0246 0x108401e80370572) (w 0xa3a01ec717026a 0x8ac34e856d0f52 0x2a4c36982b9044a 0x11dc390803d1386))) (q (q (w 0xf638e82bd0046 0x203438984ed08c5 0xe041e741ab8da6 0x118e249859c851f) (w 0x261c34e459d8e2e 0x16762ce8127101b 0x108401e87190e2e 0xf623b87210046)) (q (w 0x8c210859d0e31 0x167638b84770e42 0x233624889f30e51 0x111c466842110c5) (w 0x1c8438b82b9029a 0x218e2498718888f 0x1c640d584030e51 0x108415e89c31526)))) (q (q (q (w 0x1674369871d007a 0x111a01ec4770e42 0x1c5c01e867f0246 0x8e23b80230e3a) (w 0x42401ec24504e9 0x8cc10e856d1512 0x12fa0d5c2bd0572 0x100e011871d09f6)) (q (w 0x16d2223c0711361 0x1c9223bc2e905d6 0x67c33f84030356 0x77c23b850508fe) (w 0x8c38e82e705da 0xbac1a189be8357 0x1dc4d8440385d2 0x16d6201861a8b3b))) (q (q (w 0x1df20d5c6d30356 0x6ac390477d869e 0x11de23b85c08357 0x23d61df88cd8e42) (w 0x11e406380c507a9 0x15b40e2815702ba 0xae4114822b0cfe 0x8c15e82e705d6)) (q (w 0x1c7447a87130356 0xba41758328818b 0x6ac0628aa4818f 0x6ae1c484c2818b) (w 0x8c38e84f9097d 0x3143928479919a 0x23d60ec81be818b 0x19fa4dfc2290cfd))))))) (q (q (q (q (q (q (w 0x89411786d3033e 0x23d434e49f38e4a 0x1c74062847d13e6 0x11e417682e70046) (w 0xba4175891693e7 0xd5c01086f69527 0x11f439080370336 0x1c7417382ed018a)) (q (w 0x26fc4f9861b0046 0x31423d85050da6 0xbb417380230e3a 0x1c842e084790e4a) (w 0x13cc25f402193e6 0xde01080230e3a 0x316552894b0041 0xde06280370e49))) (q (q (w 0xdc36985010949 0x1c3a01bc0210e3a 0x78401040c58682 0x31c062419b806e) (w 0xbb423d84130dee 0x84011871d05ce 0x13cc11287248047 0x1b4c010871d0046)) (q (w 0x76c34e40238336 0x8e01b80210046 0xdc01181e70c35 0x27fc23540218042) (w 0x10844b287168047 0x80c3634037897e 0x66e11b8239018b 0x1ef44ca4479893a)))) (q (q (q (w 0xdc389859b0b3e 0x1c94111856d0286 0xff42278479044a 0x60c15e82b90e32) (w 0x1b1a01bca190042 0x27b436944799586 0x1a7201bc583006e 0xaf42b6894b0446)) (q (w 0xdc27b86d30572 0x11ec118872488f7 0x1a7415c82bd0ada 0x11e4369447b9296) (w 0x1a7424e82250432 0x28f4385447d9296 0x1a7438c83311582 0x1b4c0c1847b1296))) (q (q (w 0x1c4c38b802109ee 0x11f4392803709ea 0x23b44ad872488f7 0x11ec39484df09d6) (w 0x11ee01b82eb05da 0x1c942c1c2250da5 0x1c4c27a85030b83 0x11ee23d870e8e3b)) (q (w 0x170626f84eb0b81 0x1a742e082bd1271 0xba41df80371296 0x86423c447b88f6) (w 0x11ec38e45c1893a 0xde4a5869d006e 0x1ca411c82031511 0xbac17684dc88f7))))) (q (q (q (q (w 0x11ee11b847b0e3b 0x1c5a49cc0371199 0xe041e880eb0f1e 0x1c3c24a83350e16) (w 0xbac201861b1526 0x1c84010818305ce 0x100e3928939006e 0x100a49cc36d0e31)) (q (w 0x100e15e82b908f6 0x11ee0ef810904e1 0x2656201892d0da5 0x265435c82171019) (w 0x11da4cac4030da6 0xae44ca856d05b6 0x1c8415e82e705d6 0x100c3698725006e))) (q (q (w 0x100e0f5879c85b7 0x16d601b85b50e41 0xaf401d81ff0165 0x26fe43c85b4932b) (w 0xbac17684911001 0x59414982f69003 0x157c2c38243005a 0x10c421282b70a26)) (q (w 0x24c423580d90752 0x1c6422789451332 0xefc0e480850e1e 0x9d4138850702e2) (w 0xb74131810903be 0x103422f86e70bfa 0x1ef43ca85b5096e 0xe742e9852f0b96)))) (q (q (q (w 0xdc39088010042 0x23b439482db1466 0x265454482ed05d6 0xb6a016c2bd0572) (w 0x91401640378b06 0xae44ca8a89006e 0xb64df869d057a 0xbac176824b09b9)) (q (w 0xde15e82b91512 0xaf401d802d0161 0x1ae410c880c805b 0xee01682db0b6e) (w 0x1b4c10982091511 0xb6c15e82b90076 0x251438c402d805a 0x90e016865e8077))) (q (q (w 0x71410480bf02b9 0x1ae434e867f0c7e 0x84c11282290456 0x117c15c84b70886) (w 0x1ef43ed42938042 0x287c0cb867e856f 0xa4c3698243045e 0xa4c369824310da)) (q (w 0xaf620087168573 0xa4c369880f0485 0x10960cb87a485b7 0xd9431f811107a1) (w 0xb6c34e877f0462 0xbac38b842b0802 0x1c8414986d305ce 0x131c25b82b90a0e)))))) (q (q (q (q (q (w 0xae6010845f08fa 0x1b4c23b84f10ef9 0x1ca423e87210526 0x87c01b42db8572) (w 0x1ca414986d30c7e 0x1dc45e44318572 0x1b4c12182190d3a 0xb6e16d870b0526)) (q (w 0x1ca414980370da5 0xde21882db0572 0x90c149c1dd0395 0x1ae44ab87188573) (w 0x8dc2e587bd048a 0x1ca216dc0210572 0xae615c82db04a2 0xb6e15c820d0da5))) (q (q (w 0xa0c37b801f0551 0x110e21083da8863 0x173223bc3350e15 0x11f6010840112c6) (w 0x186c23e82810861 0xba4173806b0372 0xec39442e98486 0xbb40dd848b11da)) (q (w 0x15642e587bd05d6 0x1c6201dc0210baa 0x1b9c2fe82dd0896 0x22ba218c7950042) (w 0x1ca425884b30aee 0x10c42e2871911da 0xa14143803b036e 0xb7417582ed0506)))) (q (q (q (w 0x1ae42e587950dce 0xba4010840105b6 0x1c4a01dc70b08ee 0xd943fe861b0216) (w 0xa1618b834f068e 0xc2c09689ef07b5 0xec142848d0612 0x17f416e840105d2)) (q (w 0x17542ac80210dce 0x1c2c2e687f50b1e 0xae436982230c7e 0xb6c35c8acb0e2e) (w 0x8449c86f68077 0x1ca438b85cb0f2a 0x1c3c17682eb11da 0xb0c1d54285818e))) (q (q (w 0x12cc267846707b6 0x251422788af0962 0x1e3c51b81870e32 0xa1414d8aaf01d6) (w 0xbb447687290a1e 0x117c2fe82e705d6 0x1fd42e587bd0f2a 0x12742e9852f0b9a)) (q (w 0x100426284210f8a 0xe3c10686b90e2e 0x1b4c01d82230c7e 0x1c942ea85690572) (w 0xc7a142c021006e 0x1c74287428780e6 0x61c2a0896685b7 0x113c15384690262))))) (q (q (q (q (w 0x1004394823b0e32 0xbac1e7871709c6 0xb42fe82dd05ce 0x172c3ca80370e4a) (w 0x1b4c01085d30a5e 0x1302016c2850572 0xdc392845f05b6 0xae411b8021093a)) (q (w 0xb6210802d050a 0x1312010c2bd0041 0xb601b8725005a 0xb41c782230c7d) (w 0x1b4c01b87250076 0x21ac121402d8572 0x1c92016c02d0d3a 0x1c8201dc037157e))) (q (q (w 0x1bda0c3c02d094a 0x129c121841906a6 0x186c0c384f50e26 0xb439080370e4a) (w 0x90c1568712830f 0xab627a84a4850b 0x61c549870f050a 0xdc392802d0e42)) (q (w 0xa1627b84be830f 0x1c8412181e5030d 0x794121402d805a 0x8e0118266830f) (w 0x2282063c0c70e1d 0x205a15cc2430832 0xce437b82bd8832 0x1c2a16dc0c70486)))) (q (q (q (w 0xf3c37b83810666 0x13d417382eb0572 0x1bda15cc0370e4a 0x186c1218419069a) (w 0x1f8c39242438572 0xb6c3898243006e 0x1c2a063c187018e 0x1c4c27a80c7051e)) (q (w 0x1c9417382eb05b6 0xbac14740c7806e 0x61e01b872505ce 0xc7a121c0c71199) (w 0x842be428f80ea 0x90c0c384e30e52 0x1c8401680370e4a 0x24643854021818e))) (q (q (w 0x242c06387210042 0x31c39080210e16 0x1c62016c8630043 0xb4390803b092e) (w 0x1f1432640218042 0xb611282230eda 0xe3c1bc838b0ad9 0xe341bd8988806f)) (q (w 0x1db201dc7370c9e 0x31e39a864d071e 0x19220c3c31f0e61 0x1d82121c731071e) (w 0x12f215cc4970922 0xf842108a9d09e6 0x6ec2ab878907c6 0x121c56887630eaa)))))))) (q (q (q (q (q (q (q (w 0xc7c1408061036a 0x8943b084970636 0x1d8a16dc491092e 0xb6c1118649071e) (w 0xd243988225092e 0x125c3a542db892e 0x88c32442dd85b6 0xba61a6873285cf)) (q (w 0xbae1c4849705cd 0x1d8a03fc4ff00fd 0xb7624b82dd05d6 0xbae030806b030d) (w 0x121c09389810375 0x1d2c27a84a107de 0x1d5424b82eb05b6 0xb6e16e84970572))) (q (q (w 0x1d8a16ec4491421 0xb6e112849705b6 0x13041c28375150d 0xc26217898a85db) (w 0x1c0218bc40507b9 0x125c36e42e985d2 0x1014215878c8757 0x1d8a1f1c487024e)) (q (w 0x9ac0e64431943a 0x10c436e41cd84de 0xc7a135c2db092e 0x1841ee826f8a66) (w 0x49c20283e30856 0xf72218c4850db6 0xf8c21582eb0a66 0x117c56887551536)))) (q (q (q (w 0x4d424b81b5090a 0xa043c5426b84d6 0x121c18f831b00c2 0xeac4cb89ec85d7) (w 0x1d8416d849704d6 0x1d82135c491092e 0xaf437f42db892e 0xa6c53743ab8cd2)) (q (w 0x9ac24c873f0756 0x1d8a1d5c4c7092e 0x129427a844b844a 0x168433486dd03ca) (w 0xeae24b826b0756 0x11de02a805b028d 0x1d2c1d583490e61 0x125c55a447d892e))) (q (q (w 0x290c1a686fe890f 0x11f41568763090e 0x125c334873103ca 0x1b1a135c3ab04d6) (w 0xe2c54343ab94ea 0x2974363447d86f2 0x121e11282190dc2 0x124424b826b0ec1)) (q (w 0x127410680c484d7 0x844818650818b 0x14ce1be8a7a89bb 0x88c062825b09b9) (w 0x9ac24e820d0d8e 0x157e4738690818b 0x88410686c7018a 0x1b1a062c49d04d6))))) (q (q (q (q (w 0x96c31b8577842e 0x13044b7839b06fa 0x1274372893b152e 0x163e1ba856c8b07) (w 0x50e2608a950286 0x9ac0f080c50b05 0x160e45d8770818b 0x1e1432782250c6d)) (q (w 0x8944f887368b43 0x9ac47385828b6b 0x26422fec0c503c2 0x186e24e86c712b6) (w 0x20a4371822f0ced 0x7842fe861a8c7f 0x10ac1ee40c5818a 0x3441af80b28bfb))) (q (q (w 0x8bc3b8465f8192 0x2ad43b1467f8d22 0x1ae61ba8a7a8d3b 0x8448146d3870a) (w 0xfe010803e8dcf 0x21a237bc0210ffd 0x843d6470b8042 0x65601081948e1f)) (q (w 0x14f20c7c021031d 0x84418453d8042 0x1c5e01088d68e27 0x237a02bc02100ad) (w 0x842e347198042 0xafe01082be8b8f 0x172238ec02111f1 0x842eb45c98042)))) (q (q (q (w 0x154e01085528baf 0x266a390c02112ed 0x840c947258042 0x1ca601089788327) (w 0x223a3bec0211245 0x841f6478b8042 0x1e3601089fc87db 0x15323d6c0210ff1)) (q (w 0x843db454d8042 0x1f6e0108a648f6f 0x23623fcc0211541 0x8449247fd8042) (w 0x8601087788fff 0x1de63a3849b0ec9 0x194a400c6e70d8d 0x1d8a406c8db11de))) (q (q (w 0xe2c15f48318936 0x20c6418874490c7 0xf12434c1270e91 0x78436c486d86f2) (w 0x1b5c24d86dc911f 0x22ee1c5896e9143 0x22f639c84df0e6d 0x88c328838f05d5)) (q (w 0x1dc43ae893b024e 0xbaa466c26b0ce2 0x1d6c11181270076 0x137c27586e30cde) (w 0x22f425383ef119a 0x31425348cd84d6 0x1efc030826e91af 0x1d743b2842b07c6)))))) (q (q (q (q (q (w 0x121433887390ed6 0x10c432c426f84d6 0x13ac112881b0daa 0x233446b841304de) (w 0x186a137c0c504d6 0xd2413743e391ce 0x137c274875084df 0x10c445287708863)) (q (w 0x1d4c28185828863 0x220240dc431096e 0x10c440d84eb044a 0x1c1a137c26b04de) (w 0x9ac218826f06a6 0x22961a987049037 0x9ac218881b09be 0x1374363426f84de))) (q (q (w 0x864118867f1037 0x9bc13584b7093a 0x9bc25b83e2919b 0x1d4a137c8cd09d6) (w 0x1de21f1c50309d6 0x1fc421883bf14de 0xa5c5018328919b 0x126c3a288d78fe2)) (q (w 0x9bc46684df0ec6 0x10c2466c26b018a 0x233445e826b0692 0x236611288cd84d6) (w 0x1b9446dc2190755 0x9bc24e826b11b2 0x1b9c33b426f919a 0x8bc2d0861b11bf)))) (q (q (q (w 0x12dc13784eb11b2 0xf8c440426f919a 0x22061be899e87c7 0x1304466c37d1399) (w 0x1cb41c4864091b3 0x23be237880491db 0x2012394c3ed0e51 0x9bc2524805916a)) (q (w 0x225c3b740c5818a 0x1d82135c26b018a 0x22d63a1826f8936 0x23e624984950e7d) (w 0xbaa481c379150d 0x21fc3b083f708fa 0xbae06281b50eb2 0x242e24983550e95))) (q (q (w 0x208c336491985d6 0x246606289191047 0x1db2491c20d0cad 0x3143708925844a) (w 0x124c22549399232 0x124c36e89391232 0xd2439a444b9272 0x112c062874f1233)) (q (w 0x112c46383550897 0x88c424864c8897 0x112c13584e3018a 0x1b8449280c50dc2) (w 0x138c50b48c7818a 0x124c3b187311273 0x112c4638225069e 0x231c24986dd04d6))))) (q (q (q (q (w 0x130454a89028897 0x1b1c2a6868c918f 0x8c410c822f0c9a 0x31439a82eb0eda) (w 0x240e27284c085d7 0x3143a7834905d5 0x85c32742eb9216 0x9be062826e9217)) (q (w 0x31413788570e85 0x215c47c426f89e2 0x112c135826f09e2 0x9be062882305d6) (w 0xea175c37914f5 0xafa01dc30d006e 0x1384260444b815a 0x215e47c88b49047))) (q (q (w 0x2a1a243c1dd090d 0x201245ac37d0722 0x121c3b6880589ca 0x1edc363448783ba) (w 0x884106864d0d1a 0x258e11288f98446 0x121c3704977818a 0x9ac13780c512ee)) (q (w 0x1ac410b8636818b 0x1b5410686ba890f 0x1b54112873692ef 0x260610686c892f3) (w 0x192434487b70d85 0x8941118221041a 0x124c4c8c6dd1317 0x1aea062c0c5132b)))) (q (q (q (w 0x3124cbc7370432 0x316137826b151a 0x18d2135c8f90dc1 0x121c137c223041a) (w 0x1b84112826a890f 0x26064c086e284d7 0x26044e382250d61 0xd3c4e74981836a)) (q (w 0x11041c884c49337 0x3140f38a6c937f 0x125c24c873e939f 0x174438544998ef2) (w 0x44039873f871e 0x88410686430d06 0x1c2a3bcc6d70446 0x192400889ef820e))) (q (q (w 0x27ce36e8223041a 0x83432889ef0d95 0x27cc24b86e50446 0xa8c05080c514da) (w 0x214253832f083a 0x3142798a6d0932 0x20ac30942a3939e 0xcbc50482969057)) (q (w 0x14345368499010a 0xa8e06289cf0546 0x182430686e70c21 0x88c110820d13df) (w 0x27f60628a6c93e7 0x130454a85330ca1 0xa8c4e784a493ff 0xa8c4e782ac8547))))))) (q (q (q (q (q (q (w 0x273e373863e8547 0xa8c30d8a038b42 0x186e25b88f88547 0xa8c508c2db0edd) (w 0xcbc52388168547 0x12644fe8817810a 0x20aa151c2a31422 0x41c051482b818a)) (q (w 0x284600d803e93fb 0x1be24fec01b13f9 0x1bea50bc72b0672 0x285e50b8331068a) (w 0x286630f849b0c49 0x286450fc1e7140d 0x8944184a19818a 0x27ca418c8a11432))) (q (q (w 0x20aa450c0c5143e 0x20ae41888a11592 0x20c44158ac90c25 0x1eba151c2a3018a) (w 0xdf415f482b8e2e 0x147628e80f89063 0x286a135c2a304d5 0x220431742a3871e)) (q (w 0x2286083803e9103 0x2a1a4f9c8b50c99 0x20ba50cc68d087e 0x6c050482f810a) (w 0xa5c47281cd0e32 0x29b424c8085065e 0x9ac06284eb03c2 0xfa0e6c26b13da)))) (q (q (q (w 0x227a50fc1130202 0x125c3b7825103be 0x18a413588570ec2 0x20120e6c0c5039a) (w 0x239c361426b83be 0x26564ca81cc9467 0x1a2251ec1e31125 0x9444724a438fde)) (q (w 0x18940428897132a 0x127442b8493018a 0x2b1435740c5839a 0x1dc41d41cd818a) (w 0x248e491865490af 0x265650089810d59 0x20cc349820f0ce5 0x1954112866e94cb))) (q (q (w 0x1ab4114867294db 0x10f42874a939052 0x15345494a9d898a 0x2a7654e84c09543) (w 0x258632189610c69 0x2a96356822b0c65 0x4fa2bcc5790a85 0xec43604aaf80ae)) (q (w 0x2ae61118630956b 0x89c3194abf8442 0x1a4a55fcabf0ce6 0x1a02562c211090e) (w 0x10ec4af4ad18442 0x2b66568869e95ab 0x1a8456dc2230c85 0x2b7e111864095bb))))) (q (q (q (q (w 0x1b2a570c2230c5d 0x88c3284ae3841a 0x2b9e110868495cb 0x2bae3518ae98dce) (w 0x1afa021c04305a1 0x2bae351820d15d6 0x2bac576c2230c89 0x1b9c5714aeb8d46)) (q (w 0x1afc373868495df 0x2bb6576820d0442 0x171625a81af0b89 0x884578c6e70d1d) (w 0x2bd63738a9295e7 0x1a2257bc5a11549 0x8343634af98dce 0x130454a853295f7))) (q (q (w 0x2bf611287448a67 0x2bfe2608a951061 0x114e229848f158d 0x2586445839312c1) (w 0x1942563c79f0c81 0xb9c3534b018456 0x51e0c981469607 0x219c01f4b05882e)) (q (w 0x228607d88a0960f 0x2c2631982250c9d 0x88c585c22b0d59 0x1a82587cb09161b) (w 0x24943554afd95fa 0x192c21e8630924b 0x113c1108223098a 0x142c0164b11899e)))) (q (q (q (w 0x2b9e2e48ae6805b 0x1b62589c193027d 0x83435f4ae795ce 0x1a8c36c8ae7162b) (w 0x844106863295cf 0x1d241b6874c962f 0x175c09f436d882a 0x169622785a49633)) (q (w 0x193258dc43d02bd 0x8343554b1d8446 0x2c861a386e0963f 0x2c74591c6e7104d) (w 0x2bec0ec83470d56 0x2c840ec83470d56 0x21543738ad89643 0x2c840ec8af503b2))) (q (q (w 0x88c58d864a95b3 0x284404d8057009a 0xa4414b85a5007e 0x219c0e98259065e) (w 0xdc3204a119572 0x284419d8ada9573 0xffc52582210b96 0x284656c85a115b2)) (q (w 0x28440e3c1c70405 0x1cc3738ad09423 0xcb4268820895b3 0x96447e8b1089a3) (w 0xe941018209046e 0x2b642e587bd15ba 0x2b642d084d11496 0x2c840ec8a11012e)))))) (q (q (q (q (q (w 0x1b9c11486529423 0x2844330883b0cde 0x2b665088ae11642 0x198456c807315c1) (w 0x257a508cb211422 0xcb418f835d0716 0x2c4619d86a095b3 0x2844590869f15b2)) (q (w 0x1b9c3194ad983b2 0x8ac592ca931637 0x284456c86ad164f 0x2c4256cc1c703b2) (w 0x284456c809709a2 0x37c04d4a1183b2 0xc841ae82a10776 0xcbc14b832d063e))) (q (q (w 0x25dc42a84868543 0xa8256cca111642 0x2b644c042a1810a 0xa843504ad99422) (w 0x76456c869f0676 0x1cc1374ad99642 0x2b14319426f92ee 0x2b64137869f00e6)) (q (w 0x9be59081d91422 0x1aaa508c3f70eb1 0x9bc0ec861b8c36 0x1cd40ec86ab005a) (w 0x1aaa016cb2104de 0xcec36b426f95f6 0x1b5437082a115b3 0x1b7a150c02d1642)))) (q (q (q (w 0x23f444384c5087a 0x80c104823704b2 0x134436b822d0cee 0x168452585cb0f7a) (w 0x25c0398637090e 0x196437086d50542 0x764590802d0d2a 0x25e4498774805b)) (q (w 0xa8636382130ed9 0x25a268c6e70ca5 0xcc439a4097805a 0x224c04b8b218e86) (w 0xcc43a14097805a 0xf92594c7351126 0x1314140873d0842 0x1fd456d82a3071e))) (q (q (w 0xcec3508a4b0b9a 0x704449809707fe 0x20ec57042a3805a 0x25c0e082a30caa) (w 0xcec57e42a3805a 0x7045508af695b7 0x2bde01680970546 0xb457b81c10c35)) (q (w 0x2bf611286aa8c37 0x2bf24eec3f713b9 0x2bdc30d876d0382 0xcec56e461b805a) (w 0x1d4039802d1126 0x1aaa57bc61b012e 0x1d40398af7163a 0x265230dc0970c36))))) (q (q (q (q (w 0x186c01682a30382 0x224c56289608547 0xb4151807500e6 0x9ba151c61b012e) (w 0x84432641c38386 0xa8c36381c300e6 0x25e01680970c36 0x1b84016889315b1)) (q (w 0x1b9c35f402d812e 0x88c5748644812f 0x9be47a86a28387 0x70e01686d90386) (w 0x70c35f820d04dd 0x2be2016c02d0db2 0x70e01686a70442 0x1c2a151c69d0d4d))) (q (q (w 0x70c324461b8082 0x88c35341c3805a 0x70e3c9802d0386 0xb44b0c20d0d85) (w 0x70e01686a70386 0x70a562c0b51589 0x88434441c38f26 0x12dc01687b70d4e)) (q (w 0x1cc2574c02d1606 0x25843534af7868e 0x2c224b0c02d15d2 0x25844ca8b0d15ea) (w 0x258403a8af692c3 0xb43b081c3005a 0x22ee1bc88ba8387 0x1d2c01681c30db9)))) (q (q (q (w 0xcc4340402d805a 0x70e11086e70d06 0x258634f83310d41 0x8344b041c38386) (w 0xcc456f4ae98022 0x2ba40e1896115ba 0x129a0e1c02d1592 0x1e8427981e7083a)) (q (w 0x21dc4fe8b0692c3 0x60c51849fd80e6 0x80c324864b046e 0xfbc3bc89fd0446) (w 0x129c4b087a109e6 0x834008477983ce 0x8223bcc77912c3 0x11a421084c50aba))) (q (q (w 0x96444385ed0a5e 0x1a841f78203046e 0x129c354844f1556 0x13cc3538a7913fa) (w 0x221a2aec1e70f42 0x2c5a3ddc7bd0f76 0x12d43e084210f6a 0x1aa41d2855d0022)) (q (w 0x1de435386a11556 0x70c56487a109e6 0x27f4570455d805a 0xb40f38ac90cc6) (w 0x70c2ae86551246 0x265455085a08abb 0x18cc2a689948cc7 0x1ab411486730456)))))))))) (q (q (q (q (w 0x70e0e1855d0cc6 0x79c44983310dad 0x15360e1802d0daa 0xa5c55188a30dad) (w 0x17ac46289988abb 0x198e14888af0b52 0x10843bcc8bb0989 0x1eec2cd883d0f83)) (q (w 0x1b6c36e8659024e 0x129425b89e90d2a 0x153456486d703ce 0x256a2a6c1c3005a) (w 0x1b8c34a802d1406 0xb44a581c30a9a 0x15360f3879c8387 0x252c0e18aeb0db1))) (q (q (w 0xcec39e402d805a 0x70e0168759147a 0x1aaa443c7771639 0x215450b48c58eee) (w 0x231444382971146 0x2c82443c2971146 0xb451e88550eea 0x27f651e802c918b)) (q (w 0x73c32580811609 0x78c56e82230f76 0xb9c3f385cb003e 0x221c46289fd163a) (w 0x1aaa0e1c02d0386 0x70e4fe81c31622 0x2b4a173c8b50981 0x28f456c47bb889e)))) (q (q (w 0x70c443c6e1005a 0x70c4fe8ada8387 0x1f9e3dc87e6918b 0x221c0e188c51249) (w 0xafa0e1c02d15ce 0x12fc22084c106f2 0x2c641108ace910f 0x28f4405808103c6)) (w 0x78c0e187f1005a 0x8c5805a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(8,16711630906),(11,9740205143287027277828),(16,16980353181),(17,279807698175818435469571915808),(22,76775054551657472173531254),(26,14610172612439680614406),(27,139103053717532),(29,121510330073116),(30,1153027620029792416),(31,11678236816),(33,1947304454500553425822304320954374),(34,13577312604388730216457),(41,127555698237585),(43,12819243169),(47,130869245464505973024653331),(49,11363649242107258019859),(63,9298280541963081670780),(75,1008901434823671866),(76,6789194545579070529687),(79,828749752879448200),(87,120409476784287),(96,117111142981787),(97,8707858595077191606427),(98,974901),(99,9150580424255361155100),(106,14093884496544901898271),(110,12349350047),(112,117658147291287),(114,119861197111451),(115,1507487),(142,9187320814756944642161),(144,89464347790447414392070149),(150,11363649242107861958661),(152,161631296618535),(153,161635054764071),(161,1153060609539711004),(163,8892375579807966281864),(164,8892375579808234807432),(176,13208400238713585934383),(177,9445872508951267549357),(182,131403519107230),(185,66498742336049359281422377),(192,11806208975237504245777),(195,120956212002900),(196,1582186420220897410657437207363590),(199,132503030833310),(201,132503030800542),(202,132504104607902),(205,69827041959999),(213,1153060608667295901),(214,72544109330920246917562537),(217,15385134061505196023827),(225,628948501622795421774236344438),(227,12550873239),(230,139652339499127),(232,104465953972377),(246,16711688373),(289,1139532208605397020),(291,106115422871706),(306,89464237222574612355031048),(309,140204712665241),(310,8154023897059201384501),(311,123155570753588),(322,139104932954305),(323,120960574529689),(324,11953868503918762827780),(327,120960574726297),(329,12953567401),(330,179226167279687),(331,1638599),(332,1753287),(336,1135043458022441025),(337,138551351476326),(339,108203214796077944535818278),(342,139104932864184),(347,15237839337042702377063),(348,16644038775),(350,16711753897),(351,1786060),(360,1947304454500553425822304321011718),(365,136347965653111),(366,11843886117762129264688),(371,1153060609472045176),(372,1080980472224153625),(373,9372085521660507684990),(374,1153060609472602232),(379,12396644407632368042000),(384,72845197015620544632070284),(386,1080987069898653896),(388,1603343596529229865),(392,107598235323379625314517013),(393,940942028867070227882418413653),(395,13134590746619499847716),(429,128150638308093626264731674),(438,59488003708314058966838066847687565385),(439,14020088513050473832525),(457,3137913),(459,4482927558662444386088048768786577),(461,1153061707172241598),(462,1693419988264558633),(469,106114214461498),(470,12913153249393756520478),(472,837725059920863261),(477,1144037465621479582),(478,1144036915530088606),(480,2576168112700828914875934930903133),(481,943348697831747054072993980513),(482,1153060607593455816),(483,309076906121601301258089040357806652697007622562496518),(484,1153060607929000136),(497,1157562001888378944),(498,107598382910851808959569961),(502,9445602261634053841053),(509,111225861386506744732852297),(513,117110941851801),(519,89464679944432381115793433),(527,15237560104519016996906),(530,3914933431841384533235083862605877),(532,13134563722822712401961),(536,1157562001888608352),(545,1603411766451937348),(547,106115020071065),(549,112162736677019),(553,314473646569898379200141180978),(554,14093884496543895527471),(555,13503584176538450182190),(557,16108085422),(558,77380624486820779138613422),(561,544994935452770340),(571,1044950024864473233),(572,136902150651962),(573,869299193499590809),(574,1139547059999383672),(577,77380144830936419401334960),(579,105565599793205),(583,1878068122742308914),(588,17047404663),(593,1148557009912398008),(615,1720444884026638398),(616,842265499831468072),(622,1144017121300168732),(648,25390246441303524050518020),(649,14352044320389790793794),(650,1769950938648330244),(651,1787965337157812228),(652,257511175503540295367609548808),(653,544757697216952384430357291049),(654,144295676136037333445750228244896202031120),(655,9335169526511678734456),(656,3547417),(658,8117553783565672751244),(659,14462598659850004201478),(660,3481959),(661,193137991266184144307630505990),(662,15089787958356128956422),(663,3481969),(664,15495773989154304360496),(665,1153061159563403390),(666,3219739),(667,3547421),(668,123158725075029),(670,9408924951217490362525),(672,3252519),(674,3350823),(675,2941225),(677,314470926117855854012699901988),(678,136903493329049),(679,3547433),(680,3219755),(681,106114751766686),(684,3547445),(685,3350845),(686,1008916280579924032),(687,102815880953900),(688,1139534415078719688),(692,3547457),(693,2761031),(694,119860458913820),(695,3252549),(696,3318085),(697,3219821),(699,102262634881053),(700,2679079),(702,206716709838952),(703,14499618272979467206722),(704,127243907135471696648413220),(705,1144052856703139893),(706,15053020595190753755202),(711,9335065932722917834780),(712,756690502862282780),(713,14832853179),(718,117110941851805),(719,3449189),(720,138551351279669),(722,124826276879692069931376710),(724,3449191),(725,13208440776058035019814),(727,120409476784285),(728,1144024266716463225),(730,9298113886226141847577),(731,12953542810),(736,136902150692917),(737,7121298991500185829529),(738,15237582626913455136821),(739,869297544030847129),(740,102815948415129),(743,13909353998815282921520),(744,8117346601489669456017),(747,97318390276254),(748,21103786607843360405955800021114101766),(750,3416445),(751,102266125385793),(754,66498742336053757865033852),(755,1603411766451937316),(766,13134644792564009181220),(769,32040223973968166032490512),(781,12550643729),(799,138551351410741),(815,6862909458232288379020),(817,532374366486834592351400026213),(831,1144052855360962613),(846,138551350837301),(857,13134590744420476690477),(860,9372085523860067811454),(867,12483231802),(873,1144053408674324606),(883,12550774941),(886,954831848063475796),(891,106115691405456),(901,12550643856),(903,123706736386201),(904,1157564199972110415),(905,140200686117008),(907,17114325136),(908,12953575568),(910,869297544299389085),(912,1153027619828375712),(914,1153054008711487648),(916,9445854468161727209629),(927,76472417245868944180584596),(953,16107118697),(954,123159665344633),(955,123159665246329),(956,1139540462392574016),(957,140203907358895),(958,106114550341789),(959,4686036011203349512284),(960,761196308627398792),(961,262470492037476332790507159556),(962,138551350435869),(963,9482743415871583944800),(964,3481957),(965,1148554807130595497),(966,140750441750685),(967,299617156988159718045254025248),(968,1153058409979248809),(969,12147957908),(970,3383655),(971,2941285),(972,140754200363189),(973,828759099802067089),(974,117110337872025),(975,14295670937),(976,17181909145),(977,101167217746073),(978,435807185773673309542933856309),(979,3991994022093162792972664185696610467493052422),(980,14295670941),(981,2576128491667288936085706539925510),(982,1139547607875788957),(983,12752068761),(984,3137905),(985,17181941869),(986,139104060350621),(987,102815948316796),(988,3449209),(989,38387564200851425974460461),(990,3383679),(991,107599010140683813456879657),(992,1139527816598888512),(993,1661896990164615260),(994,140754468642973),(995,123709353795741),(996,14295400517),(997,14362804376),(998,2150158270771006118235229424582662),(999,13245271212161739063344),(1000,122610177507483),(1001,17181909173),(1002,77380144857964063808299177),(1003,9482437169997410730036),(1004,833265447134036008),(1005,9445881489759491457181),(1006,1157564200911634496),(1007,1693419988264558695),(1008,1139547610493231257),(1009,1139547610493493432),(1010,833258850064728116),(1011,231455318663269),(1012,1139547611097137321),(1013,869295894763479176),(1014,797230050293841964),(1015,140754468872365),(1016,136902688047273),(1017,12148088985),(1018,3416421),(1019,314470925970277396722475245613),(1020,139104127500461),(1021,106114617516182),(1022,106114751733918),(1023,9445602263284059545757),(1024,95118292877370),(1025,15495773988054524100656),(1026,140204712665272),(1027,139104932602040),(1028,13134626772667739963428),(1029,11342651542),(1030,94569274712101),(1031,12953493673),(1032,117110136447129),(1033,4464643549974349258788),(1034,1153060609002799277),(1035,136903627448473),(1036,136902688022697),(1037,9371725181457273405468),(1038,140754468577477),(1039,140200081875097),(1040,76473450466227645872185513),(1041,140204713058524),(1042,139104395731117),(1043,1116987273641467957),(1044,138550008356917),(1045,140199075192976),(1046,140204713124072),(1047,968380035307602073),(1048,139103053643933),(1049,102266124640309),(1050,36574359943374920862957604),(1051,75264524615074624495222936),(1052,77380587593328782958895257),(1053,139102516387988),(1054,13134590746619634556964),(1055,99517144998041),(1056,860288695642955912),(1057,117110337872029),(1058,1121513417351700637),(1059,16711590057),(1060,140754468741277),(1061,140754200436937),(1062,1153058407294894249),(1063,17114292399),(1064,13134568226422339772457),(1065,14093884496543493054526),(1066,139102516387993),(1067,139102516584605),(1068,1148557008301646014),(1069,1085478023464296584),(1070,1135009369000779821),(1071,140204713124060),(1072,14698373277),(1073,139103053758677),(1074,881490688558689442391795605577),(1075,1532079),(1076,1008859096646230053),(1077,1482921),(1078,1153060607526346952),(1079,116560380526744),(1080,92918933520408),(1081,1121489226148773912),(1082,111225861386506744800010320),(1083,12550660253),(1084,12147990681),(1085,725165861937872960),(1086,9482765981148183789652),(1087,1116991671687782437),(1088,9335047908976142647324),(1089,1441187619047350281),(1090,1148548761561579707),(1091,140754468642989),(1092,13134644792563942072356),(1093,206718655995932),(1094,123709756727494),(1095,1121519464933490752),(1096,1139531116543770772),(1097,14429913241),(1098,119859250946199),(1099,17046642807),(1100,8744747595567029526676),(1101,1153027620029792432),(1102,140754200043673),(1103,118210252177561),(1104,95668317429913),(1105,14430027929),(1106,1135017065582436377),(1107,1697916440126726180),(1108,1947311891813782304172406491709446),(1109,122610177753243),(1110,140754199847065),(1111,13208440776058035019846),(1112,1121528813467541688),(1113,1228863),(1114,1139547059998924920),(1115,16980344941),(1116,89464680070535919931039752),(1117,1139532216055365696),(1118,9482747966750614061140),(1119,1153060609002799309),(1120,14093884498194169839678),(1121,8560194574893215719569),(1122,345764107070223805084924052714845586858037),(1123,1153060609472503928),(1124,17114341560),(1125,111225344855152483302449200),(1126,9335047913376606036052),(1127,62870636635070971071570060),(1128,1157564209166024768),(1129,968375085693083784),(1130,14899929241),(1131,9482775008695316578473),(1132,9445872493006939201620),(1133,869287645204643893),(1134,869299742717722664),(1135,864793943328948268),(1136,684613671397957656),(1137,774704906203734060),(1138,106115624018070),(1139,2089147),(1140,121510733267131),(1141,2576145827663652890332513010057222),(1142,9335047913369357680668),(1143,9445881516151327760577),(1144,123155503849557),(1145,118210252177567),(1146,1482905),(1147,911180088650633921242472071216),(1148,1116960885362401333),(1149,102265051390005),(1150,121506639339669),(1151,7416419872882147139732),(1152,96768634364049),(1153,140204712886465),(1154,1080966173539827765),(1155,140204444229785),(1156,120409275457693),(1157,1134992876326314037),(1158,837753101963665432),(1159,756688303839027224),(1160,106115624067225),(1161,1693423287000768553),(1162,1153027620230922393),(1163,122060220711065),(1164,1117009263874285593),(1165,13134550210373489074181),(1166,131949516365865),(1167,756671265435885608),(1168,911169812781167199095120855064),(1169,837768498012233768),(1170,1135043457619787841),(1171,124829523547186387865100389),(1172,11806425149670294888480),(1173,12550865071),(1174,1581243),(1175,13134626775416653520932),(1176,34897455101275552323147618288940118525485949198342),(1177,119988322805682997972582406),(1178,206716307120231),(1179,9482747966750479515712),(1180,140204712927445),(1181,1157564209166270528),(1182,1139541012483276844),(1183,2576128492272046993798200480104454),(1184,13134550210373489336356),(1185,13134536690777708732457),(1186,14093884496544566927422),(1187,124827199257433100461260824),(1188,33615953909756450349072306871418365109981552033798),(1189,2039989),(1190,9445746397716004733009),(1191,136899398631448),(1192,4888538611627161948410177064009781),(1193,107603843818199394823217188),(1194,1603389776219381796),(1195,14093884491596093177915),(1196,34156213151735780800331821),(1197,136902084083837),(1198,1008892082800304153),(1199,119860459110452),(1200,136901680439349),(1201,136347495440437),(1202,13134568225872584024105),(1203,119688341966159519812812806),(1204,1445725306757038142),(1205,314473646385435442613838135344),(1206,1080966172667027509),(1207,119860459208768),(1208,140754200363201),(1209,1556503),(1210,65305546110558776927524043133746167844),(1211,954868686601748533),(1212,1135023667215499317),(1213,120960574455877),(1214,954857684640211003),(1215,954865387664212033),(1216,138551351525429),(1217,954857684640161845),(1218,14093884491596093202491),(1219,1581237),(1220,138553096503420),(1221,6845636661),(1222,161635659202599),(1223,14093884494344469569567),(1224,12885737525),(1225,111225861386506195044180016),(1226,1135012671697354817),(1227,1135023666812846133),(1228,14093884496544566927454),(1229,116561655308313),(1230,138555176222772),(1231,119860459012136),(1232,14093884494345543311407),(1233,1720444884832141391),(1234,732949363142068958869567381512),(1235,1157564205408059488),(1236,17114341557),(1237,111230510447901228514541616),(1238,1657386792259280944),(1239,138555175739451),(1240,12953493652),(1241,810731500172959768),(1242,140754200436905),(1243,140754200043689),(1244,864785694038827049),(1245,9335119974267567374380),(1246,8121032745),(1247,139101979648157),(1248,131956026736752),(1249,1139541012483776624),(1250,9335119974268373172288),(1251,105565196886075),(1252,89464348029139843910148101),(1253,1657386792527921231),(1254,119860996178004),(1255,1135012671764275253),(1256,954868682508107835),(1257,386269332112014665571836854288),(1258,954862085438341179),(1259,21103644591356310488466182758950109190),(1260,10920972448372451778596),(1261,1148554809747972280),(1262,13134644787066249257001),(1263,9445818439364708245664),(1264,14093884496544365551703),(1265,9445818439365110898848),(1266,1603389776487841893),(1267,2576168112700828914875934930878544),(1268,1157562001754292288),(1269,120960574914760),(1270,17181909185),(1271,684579032150540312),(1272,1135017065582338073),(1273,1139547059998621724),(1274,2576170576490284032236265043787782),(1275,17181909161),(1276,136905372737735),(1277,139104395952321),(1279,1153061159563149340),(1280,102266662002753),(1282,14295826580),(1283,140204713124024),(1284,136905372541112),(1285,139104932864213),(1286,117659892261016),(1287,139104932921569),(1288,1116958685332824105),(1289,89464680070535919931039782),(1290,1148554810352271544),(1291,117661972889697),(1292,9150670558376892497964),(1293,990909029164490905),(1294,16980582593),(1295,106114550341785),(1296,292188005484524000307753648198),(1297,11806353092076257017881),(1298,15680241429891399876656),(1299,13171506753864769265734),(1300,140754468692181),(1301,111225344864159682825420845),(1302,292188005484505985357944766512),(1303,139102919499924),(1305,17113595962),(1306,1878060425221546052),(1307,11806488226453558517792),(1308,14093884494345342271579),(1309,1724938037890949188),(1310,14429790361),(1311,140204444229813),(1312,7822284272946888998961),(1313,1153060609001832492),(1314,7627097211617881758842143270895657),(1315,136904835653801),(1316,15385147564608570368041),(1317,206716307038249),(1318,9482747944760381505580),(1319,837736058728554554),(1320,102262165545018),(1321,1139532214243139642),(1322,37222724812863249621064071310218141761),(1323,17114292408),(1324,2576168112700828883344689084383282),(1325,55615273738279747003916336),(1326,12953542840),(1327,98967590248507),(1328,138550546104379),(1329,864776898751234107),(1330,102266662387777),(1331,140754603065531),(1332,14093884498194169970782),(1333,83571407511576),(1334,1135006073418686504),(1335,1144037465084567752),(1336,13134590743870720876589),(1337,13245334264205453803579),(1338,12953542825),(1339,108206203470368407036928052),(1340,963880283500453940),(1341,139652608131198),(1342,1121528813467279513),(1343,1139547609687375936),(1344,1144036915731415198),(1345,139104932995245),(1346,89464680079549715785760804),(1347,136354073247864),(1348,119860459159610),(1349,119860459044908),(1350,17114341545),(1351,1153060608667246805),(1352,999920078253678749),(1353,138550546104385),(1354,17181941965),(1355,140204713124045),(1356,117111747322013),(1357,16107503721),(1358,76776124715046117282676909),(1359,115461271021070226872057908),(1362,1135006072613380148),(1363,1143997876692328521),(1364,8855446054062535483441),(1365,8855247895676850700337),(1366,98964435927105),(1367,860288695240237192),(1368,16711663785),(1369,1441240395807178800),(1370,102258474131485),(1371,1135043461646319725),(1372,1139532212229275676),(1373,38388007003780587983773788),(1374,1080962875004944449),(1375,98967590502465),(1376,314470926117851349310339678249),(1377,16711688379),(1378,864793395116646429),(1379,815237304729370652),(1380,16711868569),(1381,1531967),(1382,66800973817955370804969525),(1384,954857684640210997),(1386,9335137999113988505652),(1387,68727060930662),(1391,954848888547188789),(1393,1144016568389738549),(1394,1144000075715321909),(1398,123151745294389),(1399,9371725198500106346549),(1400,1135009920971669548),(1401,9298001272599917109301),(1403,116556353552481),(1404,102814874124332),(1405,102262634979381),(1406,1116991672023973953),(1407,17181941917),(1408,1144000075715813441),(1413,1135006066506367005),(1415,138550545973313),(1416,963869284424753204),(1417,1085468676608737416),(1418,1008908577555357749),(1420,828757450534666376),(1421,842272097975042076),(1423,1116991671687979067),(1425,9150427320009972260917),(1426,9298001285240341299228),(1427,9298001285244367937588),(1428,9150539924846278541409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295837,get4 s2295837 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295837 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285a4feca47094d 0x231400f82971146 0x2545024a03805a 0x231400f8a03039e) (w 0x51a462c02d03c6 0x29e2501c80b0102 0x70c50bc8170fe2 0x2316462802d03c6)) (q (w 0x1afa50bc1e3142d 0x16a42f589850b92 0x1bf43a6836d14aa 0x1d2c25387f1082a) (w 0x205c39d81e30e92 0xdb601681c3118a 0xdb40f187f10ab9 0x78c0df802d0386))) (q (q (w 0x1b9c365402d805a 0x88c57786508387 0x1b941b6c2210d22 0x1dbc1a387528abb) (w 0x148c00b45a9805a 0xb42ae86ae802f 0x1ce42d4894b0a47 0x1e7c291402d805a)) (q (w 0x124168402d805a 0x148e1bc886285a3 0x23322aec51f0a1d 0x99a2d4c4c1152a) (w 0x205e0c1844f12d2 0x18da058c0e30161 0x127a431c37d045a 0x84c33a48c58812)))) (q (q (q (w 0x2c410448cd8d1e 0x113c4ac40b18406 0x28c6297846a92d3 0x295617282e3099d) (w 0x1aaa037c06f0259 0x1f963f2864d0f46 0x2a8615d837913d5 0xca419780e90776)) (q (w 0x1872551c9fd0fe2 0xf7a567c35511e2 0x1832165c2cb059a 0xb456742cd8f6e) (w 0x2b6601688f095a7 0x2a72569cad30e5a 0x884326868d116a 0x1a3245acad30446))) (q (q (w 0x2b3c3b64ad3953a 0x22d401682250ea2 0x2b6e22084c4916b 0x182430687b70021) (w 0xb41118221041a 0x2b761a488b5096e 0x421cac8e90729 0x88c322820d0dce)) (q (w 0x1492570c2210d0a 0x2b745704ae786fa 0x2a541ca4add916a 0x2b7456843958982) (w 0x2b7c45a89610dce 0x16a456f496195ba 0x8344e7801095a3 0x22d64b085a1116a))))) (q (q (q (q (w 0x1b524b0c22b0c89 0xb430986d90692 0x218c4e248b5916a 0x130454184bf0cee) (w 0x11044b748638dbe 0x47608e8658938b 0x26020b2c16507d1 0x12824e7c5a1139e)) (q (w 0x23c43144add8832 0xb44a74ae1805a 0x7024a7c8b515c2 0xd2435141c183ae) (w 0x2ba64a788b515c3 0x9924a7c349129d 0x83c363426582f6 0x8d42ad858495d7))) (q (q (w 0x8d625a84b10966 0x60c2adc86b0cd9 0x1314056855c95df 0x18ba173c20505ce) (w 0x39c58944d189a2 0x253c56c874e8abb 0x18324a7cae91296 0x18441148ad98dce)) (q (w 0x18ac11582130c12 0x2bd610986c695d3 0x4f256ccad90c11 0x1b22581c0150822) (w 0x8a43374b059596 0x2c26373864c960f 0x19cc586c22b1635 0x1a1a58bc2291627)))) (q (q (q (w 0x253a58dc6470dce 0x253e2638263061a 0x19ba584cb090d19 0x84c35f4b1d83ae) (w 0x23c6478874e9643 0x152a595c3f710a1 0x502596c123085e 0x21e43214b2f8326)) (q (w 0x2cce13f83e69663 0x280a3d1c7a30c8d 0x1bea501c01f082e 0x147a48bc297122e) (w 0x13e426084bf06ea 0x28ae0bf8a2a966b 0x105c0c988c3007d 0x2cbe20b8b2e9187))) (q (q (w 0x2af40c18a5b1559 0x252c13182a31296 0x296e37385a08547 0x2cde3dd868f04c6) (w 0xa9e15385471425 0x1d6c1068b370021 0xa8c35687690ec6 0xa8e4a58a6d1296)) (q (w 0x26b22a3c3fd1659 0x22a23d8c9a30f62 0x2c32454c013002a 0x22a2586c011044a) (w 0x60c542813d025e 0x2c345494a8587fa 0x2c3615181db135e 0x2420a5c14b083d)))))) (q (q (q (q (q (w 0xcdc1d6409192e6 0x107c1d487a6883f 0x16ec3ca87bd1332 0x16542c682f708d6) (w 0x60c4a783bf0a5a 0x8f411d844f07fa 0x4413185a10c36 0xa6c3038723135e)) (q (w 0x163648489888753 0xb041d4861b13e9 0x8ec11e85b50b1a 0x442d0830d046e) (w 0x1c8c0f3862b135e 0x1ab413186070de6 0x1da4337876303b6 0x114a160cb0d0546))) (q (q (w 0x15cc28a84390616 0x4bc00a813a8617 0xc2c2c4852705ee 0x2a140938125036e) (w 0x99c23580ed01ea 0x17b42b4854f0a5e 0xefc4a2896b0bde 0x113c1fe8183129e)) (q (w 0x10e43e740f58442 0x4961fe82a707d2 0x3b4011834d05ed 0x16cc092812f0a4e) (w 0x144c2bf80410b0e 0x3d425884b30e16 0xff40c1894f077e 0x28c207ac221089e)))) (q (q (q (w 0x25144b585ed058e 0x107c2674125889e 0x17a0dbc5550f7a 0x205c26785ef011a) (w 0x1ac2278337075a 0x2a40db81bb1266 0x14b401a85350b2a 0xac4035844f0a4e)) (q (w 0xff409284890916 0x23c09d405f8306 0x16b42b4854f04ce 0xb1c512408d87d2) (w 0x3b413380230ace 0x104046812f00be 0x168416080f50e16 0x1ab431580110446))) (q (q (w 0x113c0ed81e7135e 0x1da43b1818307fa 0x19bc30386f30e46 0xefc13182a3161a) (w 0x52c2dd4023929e 0x60c4eb88eb1326 0x8f429385510472 0x9f41ed405f8476)) (q (w 0x23e373864a811b 0x8a433986e71401 0x2a6115894b0c66 0x20da076caf90c91) (w 0x79c25440f593f2 0x2a611280a8824b 0x1d120a5c1e71161 0x2a4382807f0666))))) (q (q (q (q (w 0x8c0a5894f0046 0x3d44f8407f929e 0x8c054807f0c56 0xdd44af4023929e) (w 0x3d62608a9500ff 0x50e27a82230285 0x2a540a5c375057d 0x13d43d041b78982)) (q (w 0xa9e27a80f48547 0xac61c284410985 0x6da160c58f0981 0x8e4a7802309ea) (w 0xab2185c14d0889 0x2a5422243a983b6 0x1a3a20fc4bf075b 0x211c01144398456))) (q (q (w 0x12261128b2688a7 0x1d8c3dd8a5b0d1d 0x144e13184890d5a 0x114c2898aad0eb5) (w 0x144e2298263132a 0x114c2898abd0ed1 0x8c27f89b488a7 0x183a229c453129e)) (q (w 0x253a0f8c1fb03e2 0x114c01181e5055a 0x114e0fd87e28047 0x189c11588790c95) (w 0x2cc430f45138d52 0xcd433645278d42 0x10ac2e745358306 0x18a43118551893e)))) (q (q (q (w 0x1aac2a886a48ae7 0x149c29a857311ea 0x144c1158023089e 0x60c2b945139536) (w 0x2aac2a845278c16 0x149c47a86ab0d4a 0x272293ca9b089e 0x764042810b00e2)) (q (w 0x149c35486270c96 0x8c4a7822b0a26 0x149e44987448a27 0x18ac35681d9066a) (w 0x144e01185130eda 0x16f43fa85dd0625 0x113c256818308d2 0x2c6c36043138856))) (q (q (w 0xc4c1a7866c8a6b 0x84c11585350046 0x1b12189ca9b0452 0x8ac32582130dce) (w 0xc4c29ac2290d16 0x8c1a7876c8627 0x1d82189c5130626 0x11c02f45138046)) (q (w 0x1514099813b000e 0x23423683690b0a 0x60c256842b0efe 0x60c3aa89930476) (w 0x11b41b2894c80bf 0xe7c0758ad70efe 0x253c02f84cd04ce 0x131c01182630a12))))))) (q (q (q (q (q (q (w 0x1ef40c1891d0f62 0x17542a785690b96 0x8a42e9852f0fea 0xe742e685dd06de) (w 0x17e1898513095a 0x1b0a021c0070085 0x17c334436981da 0x134432b405f8626)) (q (w 0xc4c02f875e86df 0xf6c161823480bf 0x8d2289c85108da 0x8d6289842d085e) (w 0x17e02f83130ec5 0x2bcc3274313844a 0x4bc06b82d08a27 0x113c1f484cf08d6))) (q (q (w 0x3e428b853a8aa3 0x83457986c881f3 0x17c18982230c9e 0xc4e43586aa80bf) (w 0x1ebc312453b8046 0x6fc2e486728ae7 0x161e56c858583c6 0x2654308883f0c69)) (q (w 0x8ac11482630b0e 0x18a22c3c05f0472 0x251c2e545898fca 0x8c2c484ad093e) (w 0x8c2c488e10456 0x163602f85870456 0x1ef44a287f30d4d 0x1624256849f0b96)))) (q (q (q (w 0x1e8a2cac0230456 0x165420086a503de 0x1634011822b0b12 0x2c222c3c05f0b0e) (w 0x19ca2c4c22b0452 0x25122c6c6330dce 0x14ec02f45959476 0xfa29dc587069e)) (q (w 0x89429d418b8316 0xcd43a245358a6a 0x7bc01188930eda 0x17e02f85350c56) (w 0x20a42d087b71301 0x14d4131805f0d5a 0x8c29a876d069e 0x14d61fe876080bf))) (q (q (w 0x23d429dc2230d55 0x1a343dd87588b0f 0x161e01185868b5b 0x161c32686e70b59) (w 0x1b1c47a86ab0ec2 0x161e11c80230c52 0x18420a5c3850295 0x2b2c349823911ea)) (q (w 0xb1c17b45ad8472 0x127a2d9c46908d6 0x103448f45b591c2 0x60c206813a8b9f) (w 0x4ee00380090bea 0x127a2d6c2230b59 0xb444d545f5949e 0x2b0409942d18d36))))) (q (q (q (q (w 0xe142c7461b916e 0x150430d458f8712 0x17e435b823b12ce 0x21e434981831426) (w 0x11c47b423b8472 0x60c36088b90476 0x21e43498657081a 0xe242a7852f0472)) (q (w 0x17d431a85d50ba6 0x17c4a78acb0c22 0x11e2d685870472 0x1d5211dca2b0d49) (w 0x1af22a0c3f90802 0x78c11b889f066a 0x11c56582390c22 0xebc1e840478b0e))) (q (q (w 0x11b415f858785de 0x52c26284210882 0x183407583350c3e 0x253c0c1822704ce) (w 0x174c29785d50ad2 0x16b60118629093e 0x16b4305822310e1 0x186e47a86aa8b5b)) (q (w 0x88c35bc8f50ce5 0x161c4af47a3844e 0x1314210844108da 0x161c1c2807e8b0f) (w 0x2aac38783350d42 0x14bc3d1886711ea 0x88c30d849f0ba6 0x161e02f8023129e)))) (q (q (q (w 0x161c11182270b09 0x161602f80470b5a 0x161e314840d0c15 0x14d62e785350cd9) (w 0x5342b982570359 0x19520d6c1e304c6 0x186c206857391ea 0xfe435345ad8b0e)) (q (w 0x21c430d88f50b9f 0x8c2c282230b5a 0x131421089208b0b 0x60c24f85d30a5e) (w 0x18a4304860b0712 0x209a2d6c023129e 0x193443c86ab0f6e 0x1144168461b896e))) (q (q (w 0x12dc11a8a2b01aa 0x2954352869702fe 0xe2432a817f04ce 0x5fe1df88f50c66) (w 0x1adc47a87b70c65 0x3e20bfc4b702fe 0x122c0d880d51236 0x25d41418016846b)) (q (w 0x3e406a84b307c2 0x8d40dd806f00ca 0xefc09388b91106 0x60c1338a55129e) (w 0x194c33c8687002f 0x4ec0bf82210ab2 0x1fd42e9852f0a9e 0x15a42e587bd0b9a)))))) (q (q (q (q (q (w 0x16b430d849f0baa 0x8c02f80470b0a 0x9f41f04065929e 0x191a00bc127002e) (w 0x18ba037c4b70f6e 0x19403780170f6e 0x1fd4297813b02fe 0x1ef42b485590a9e)) (q (w 0x172c2ea85cd0ba6 0x253c2d6861b093e 0x17c02384b70046 0x88416640658b0a) (w 0x182425b886b0c1e 0x5fe16a828c81f3 0x2b3a11ac2631329 0x3141ce427d877e))) (q (q (w 0xb460ef882e859b 0x16a216ac2d71101 0x4d428d45a98f8a 0x19e61f887f68a37) (w 0x6da2d2c4970b49 0xfc42a541b789f2 0x1e00388a88a97 0x160235bc2631589)) (q (w 0x5f42a345818856 0x1e16f80068e1f 0xd2c09885790529 0x16942d584cf064e) (w 0x172c3de8795089e 0x3e42d641318afa 0x238422f805f0b0a 0x184207cc0230c52)))) (q (q (q (w 0x2aca193c0f90422 0x15e630585e50306 0x15a42bc820d10e1 0x16d430884b70baa) (w 0x3e419386090712 0x17c011830d0c52 0x3e64a7845f008e 0x1614193c8f50d6d)) (q (w 0x1922bcc45f01f2 0x19622f80230a6a 0x1b1c3268879163d 0x1942bc80f90046) (w 0x2aac43c862e8a6b 0x14522c2c45f0306 0x14fc35281290366 0x354021813d134a))) (q (q (w 0x295409d85511342 0x1e543de854f0a5e 0x172c2ea85cd0ba6 0x14d41df8047093e) (w 0x12d434b80f90b0a 0x253c2bc80650d26 0x23d4491840d08be 0x117c023858504ce)) (q (w 0x14d4032857901f2 0x1fd400b86c08087 0x17343de85590a9e 0x17d420685cb0baa) (w 0x6d410689230bf2 0x15e422f80470086 0x19a200bc53500ca 0x17d42be8985081a))))) (q (q (q (q (w 0x158c2b287bd0f72 0x5e0328535002e 0x1632021ca710eb1 0x113c11d406591ea) (w 0x127c2e9852f0d4e 0x15e430d87f300ca 0x5c22f805f0046 0x186c3f985cf01f2)) (q (w 0x17c07c8579002e 0x1472032c02308be 0x12cc163804901ae 0x11a459984cf0962) (w 0x2954227894508d6 0x1ef429780ed0093 0x127c2e585d30f2a 0x1bc34340d5877e))) (q (q (w 0x99a06bc40100df 0x19411080d701aa 0x15e401180470c36 0x253c22f805f01f2) (w 0x1be098806e81ab 0x5e403785c90d11 0x19411080d701aa 0x15e400b861b026a)) (q (w 0x117c02f804701f2 0x6b406b40658046 0x1ee42be83ef07f2 0x8c30d80650aca) (w 0x5c2bc845f00be 0x1ef454f406581f2 0x12d42e7849f0b96 0x8c47a86ab0d26)))) (q (q (q (w 0x19407c845f008e 0xefc02486c280df 0x1ef43ca894f0af2 0x17d42e9852f0b96) (w 0x194037820d0d8e 0x12622f804704ce 0x1b0c36381310d81 0x834528804902f2)) (q (w 0x4d422f804700de 0x1aaa00bc065002e 0x1a9a023c64d10f2 0x222c2fa8879130a) (w 0x1b1a024c023008e 0x1ee4024820d0bea 0x5c2b185650f7a 0x5e07c857900ca))) (q (q (w 0x5a024c4870c65 0x2b2424c406594d6 0x124424b84c70ec2 0x1d8200bc065002e) (w 0x17c24884971296 0x31424b86a708be 0x5a02fc45f00be 0x2b2c3638065869e)) (q (w 0xcdc00b406f8472 0x16ca06ac94b0e86 0x169429782950ad6 0xd3413385630ace) (w 0x113c00b818301de 0x1d642a38b0907fa 0xfc02083bf0306 0xc94101825904ae)))))))) (q (q (q (q (q (q (q (w 0x1d84037894f01aa 0x3ac0b940d59296 0x15a432682670712 0x1b1c4c285ef0422) (w 0x22c186876101aa 0x5c0c1805f096e 0x194037894f1296 0x5a037c94b0572)) (q (w 0x21ac33440d58692 0x35e0378023092e 0xd3c06b806f0ab5 0x125c353406f802e) (w 0x8c076c0c501af 0x35415386a281f3 0x17c29d8023018a 0x17e00b834f00de))) (q (q (w 0x1aac06ac0d70045 0x1aac591864c8253 0x3b402f806f0046 0x17e00b834f00de) (w 0x4a2076c34f0d8d 0x5e00b834f00de 0x19400b805f15f5 0x1d14042862a802f)) (q (w 0x1962a285b880bf 0x26005800907d5 0x188455183390c3d 0x76c0ec862880df) (w 0x88c3044129837e 0xe341bd82be8263 0x5e6112860e8277 0x189c0c188b70a95)))) (q (q (q (w 0x6b63118135121e 0x6b60d684f30981 0x18940d6838f0261 0x18ac06280230c3a) (w 0x185a0d6c60f02f2 0xaf40f282ad00de 0x182c0bc862b098e 0x314011861d035a)) (q (w 0x2802037c1290c1e 0x1ab20d6c4b70912 0x35c01681ad0546 0x89406bc4c704c6) (w 0x25ea0d6c12900de 0x1b220d9c3e100c2 0x13fc3b4820d166e 0x98c01687a109ea))) (q (q (w 0x1bc06b80c5098e 0x1d8a11dc1ad0252 0x98c01687a109ea 0x6b411d80c5098e) (w 0x8ee094806f01ae 0xb40d682a30eb5 0x35c06284c704c6 0x1be11d812900de)) (q (w 0x1aac47c812915fa 0x6aa037c06f0252 0x78c50140d7887a 0x6b610688008357) (w 0x1d8211dcb350ecd 0xb4c0ac42578f76 0x20820acc17f051a 0x252c34f4259882e))))) (q (q (q (q (w 0x35606a869e854f 0xae61a983410e75 0x1b1c115894b1649 0x894163c99d0426) (w 0x23e047868a8683 0x8d21f5c2190d8d 0x121e41486e7036a 0x83411185130d8d)) (q (w 0x22d2163c2c70682 0xcf437d4341818a 0xae615c86fd0572 0x1db2244c17f0645) (w 0x249224cc2c70b12 0x126415044b390d6 0x13d41e442a1858e 0x22d44248ade8793))) (q (q (w 0x29ba24cc4c704c6 0x1fa435444cf8792 0x13fe34f81e5002e 0x22d4156c1e50559) (w 0x131c13184ff018a 0x144e0f28aa289ff 0x1a7c45a84f50931 0x98c4a581cd0046)) (q (w 0xf2415c41cd898e 0xde44af41cd839a 0x83435442b98982 0x131c45a869e8793) (w 0xa840e6806e8933 0x13d40a180f4839b 0x1be400b870081eb 0xa8420e8a0e8287)))) (q (q (q (w 0x5c1a9872c8a3b 0x131c267814305d2 0x1bc0e682a10a3a 0xba61d482a08287) (w 0x1a6437c80c50045 0xba407a82a08753 0x1a041138ab881eb 0xd1435142e98b52)) (q (w 0x13041748023018a 0xba61d484f31506 0xea634f80c50931 0x3d40a182e90541) (w 0x131c07a8a6f1296 0x13fc42380f5839a 0x144a0a1c0f50542 0x3d40a181cd055a))) (q (q (w 0x146207ac2a1098e 0x1aaa0a1c17b0246 0xb4c262417b8442 0x7361c0831b0ac2) (w 0x2cd43b380170e6a 0x253a156c0f50542 0xab439a82db85b6 0x31c17342e981ea)) (q (w 0x89c11b86c70c9a 0x12dc1318143041e 0x1a3423e8a9c8287 0xc34205814305cf) (w 0x3dc3368703002a 0x3d415682e90e9e 0x98c263806f0542 0x5ec43580f50eb2)))))) (q (q (q (q (q (w 0x98c0e682e701ea 0xa8417480f5098e 0x3de1f8859481eb 0x28aa0a1c4f31095) (w 0x3e41d441cd889e 0xab614582be8543 0x23b426042e98636 0x1f4c07c80d50446)) (q (w 0xb1c1df84f51416 0x98c4a582a081ab 0x1ed432240f981aa 0x1d2456084210446) (w 0x1d34554874b0d46 0x1e451780b08543 0x131437384448753 0xea61d4838f1532))) (q (q (w 0x158c3de820d153d 0x12d41e481831446 0x252c15083a90d8e 0x50c07c808b0336) (w 0x1bc06a80f5058e 0x22c1d48afa81ab 0x252c32a80f500de 0x3d4163814301aa)) (q (w 0x148c26040d581f2 0x3d415e80d481f3 0x8a45848af481ab 0x1db406a80f58456) (w 0x1f1c32642a181aa 0x1d9c59a82da858f 0xa8406a8735002e 0x11a4227876085b7)))) (q (q (q (w 0x13143368421080a 0x99c2b3852f10d6 0xb6c1c0806f01de 0x3543ac819b0542) (w 0x28ba037c0d515de 0x1bc29d419b80f2 0x354150823b01aa 0x98c11382e680df)) (q (w 0x35415082db098e 0xb6c163806f80de 0x95c3b3423b81aa 0x1d6411d86ab166a) (w 0x1a3212bc2a101aa 0x8ec3558257035a 0x6b606a806f0c9a 0x13142878a2f0a3d))) (q (q (w 0x131c13180770f8a 0x12dc16d830d018e 0x1bc32681ad0542 0x2b4c06a817b01aa) (w 0x98c03780c7035a 0xc3425b80d5098e 0x732037c2a105b6 0x101c37f40c787e2)) (q (w 0x2c4c35640d587e6 0x6b6549814d046a 0x18720a4c01f0291 0x131c131802d129e) (w 0xafa11dc06f0922 0x6dc31342578876 0xb1e40a8672836f 0x19cc16382b100fd))))) (q (q (q (q (w 0x13e441c407f89f2 0xb1e10986108563 0x2c2a16dc22b0ec5 0x1a4a173c22311ea) (w 0xb9c57443a9843e 0x6b447a8ae885cf 0x894578864e8793 0xb9e17383c90442)) (q (w 0x3521e4c8f50469 0xf2206ac6690356 0x12020d5cae905ce 0x5c0db42e7882e) (w 0x1dca0dbc1ab0476 0x127c1f9840901aa 0x88404786c481ab 0x23d4354820d0446))) (q (q (w 0x1fa1e4c017036e 0x219203fc22711ea 0xe241588699080e 0x1bc03f88f50c66) (w 0x1fe27c85cd0fea 0x13e431d80d70cf5 0x10f42c784c281af 0x250c06b82b10c62)) (q (w 0x101e27c82210446 0x18c2205c34b00dd 0xbf4158862f04b2 0x88c205822101ae) (w 0x1fd41e4807f080e 0x124411d80d50b9a 0x1fe0db81ab00de 0x35611188f50d49)))) (q (q (q (w 0x1a9440a82210d0d 0x35432388790712 0x1fc00b875709f2 0x1fe11d81ab036e) (w 0x88c06ac8f50d3d 0x6ae03f80d78c3a 0x1a7a0a4c4170291 0x187411081b790f2)) (q (w 0x96603f81ab0c82 0x6ac32088790c39 0x1b9c4bb42b180fe 0x96434082b10d3e) (w 0x1fc0d5864104c6 0x2334114885c8357 0xc34045886e84b3 0xf260eb8b2e8563))) (q (q (w 0x19ba203c34f00dd 0x12b4391440b90d6 0x252c58444819346 0x1bac30087cc8933) (w 0x82c1b087d0899f 0x2bd227fc4d90417 0x133a289c34f1596 0xe1c3a844cf8e1a)) (q (w 0x48c09c45198c9e 0x2240e94139880a 0xe6c54a82be8113 0x26743b6439b8982) (w 0x131228ec34f0a26 0x16fc51545359132 0x3b656580ec8a77 0x1fe405c83b906c5))))))) (q (q (q (q (q (q (w 0x71401084c50bca 0x22c3a1868d10d6 0xd3c57f84df061a 0x3b40ff820f0a26) (w 0x2b82076c2b10a3a 0x8dc28e86a110b2 0x138c17640ed81da 0xcdc07642b18e9e)) (q (w 0x98c101898081db 0x1d3a076c0ed046e 0xd3c1a4874310b2 0x2052176c0ed046e) (w 0xcdc176451d89c2 0x1d24538874a85db 0x137c11b839a8a8b 0x1ae2076c0ed05da))) (q (q (w 0x29ea176c4c1152a 0x8141ca80ad152a 0x144c1768770872b 0x27fa176c0ed080e) (w 0xbb41ca86cb0422 0x144c3b8830d046e 0x1b2a176c40701da 0x1abc10683958406)) (q (w 0x131436987528a8f 0x3b428987710692 0x2e40e24551880e 0x11041e68a7b06c6) (w 0x17941078691153a 0x22c4358acb0d96 0x154425d830d04c6 0x144c076877105da)))) (q (q (q (w 0x8441ca40b9880e 0x3b411b80b90ca2 0x8dc2a3894b080e 0x1b0a05cc0ed080e) (w 0x2a5c16040ed8e16 0x96c1cd42c189c6 0x3d64a580f485db 0x3d607a894b0ed9)) (q (w 0x3d607a88e70469 0xc4a1b1c4e10fdd 0xd3434c431392c6 0xc4c26f8add108e) (w 0x137c176439581ea 0xe5410686c7079b 0xac2189c0f50626 0x2bfa158c0f50692))) (q (q (w 0xe5607a82b109be 0xf3607a83cd0561 0xd7413382dd09a9 0x15b44ae8183080a) (w 0xb04317864b0c8e 0x1b1c2ef82111506 0x130454b83130172 0xac426f84bf0842)) (q (w 0xd3c1e6839501ea 0x8ac10986348173 0x89c110863281eb 0xb063f385988563) (w 0x2e416ec94b0edd 0x1dba189c34f080e 0x70c3484395869e 0x1aba0e1c20d0ca2))))) (q (q (q (q (w 0x101c05c831306da 0xe3c42386608173 0xbb457d43138982 0x1a34435817a86db) (w 0x8a439b417b8cda 0x5ec0f288430172 0x194a1e6cb071526 0x5ec3408a93108a)) (q (w 0x29921e6c3cd0172 0xf3426f82ed0626 0x1a320bdc0b902f6 0xc4e0bd864d044e) (w 0xc4c25281db157d 0xde44cf43cd82f6 0x18bc1138652880f 0x1f2c0f288d68a27))) (q (q (w 0xc4c0f2808b079a 0x5020bdc17b0a26 0x19b2029c0530316 0x1cd4463818b8966) (w 0x110454343138172 0xf3422d8884879b 0x96c433847d098a 0x138405c873515f6)) (q (w 0x62c0bd855b0d56 0x235c252417b8626 0x22c0f287cb03ca 0x252c536418b82f6) (w 0x2362189c18b02f6 0x844363447d937e 0x13041bc89c28967 0x101c2604513897e)))) (q (q (q (w 0x62c33084df152e 0x5ee05c817b0626 0x72a0c5c1270279 0x1bc371431383aa) (w 0x101e12d82450ee2 0x1b8c33b821d0d61 0x48c32c425984b2 0x19da2a3c6db0cee)) (q (w 0x1546037868d09ee 0x4e22b0c2370409 0x10bc2a5413982fa 0xc262cf83088ac7) (w 0xc5a2b2c2bb0889 0x100424f45678b3e 0x18da2bcc0c50ad7 0x1ac03386d5071e))) (q (q (w 0x1ce405c862c8b0b 0xfcc41a458980de 0x91e123877c8b1b 0x6fa2c7c1db14ad) (w 0x15bc2c5459983e6 0x1b7c279863e8adf 0x1a522c5c94b0d2a 0x13cc4ad894b14b6)) (q (w 0x162e2c586df13d2 0x1b9c2c588630c7d 0x169643189810b42 0x3141fb8a2712c9) (w 0x16940ed86948b5b 0x137c1a045a5894a 0x162c2d245b389ea 0xa242b885428b17)))))) (q (q (q (q (q (w 0x110c26245438266 0x110e24f85cd0fea 0x19da2b8ca350b99 0x87c31945a5938a) (w 0x23ec48545b58d5a 0x24b436245b98b6a 0x177e4f487a08b9f 0x17be040824f11c9)) (q (w 0x9ec13981130ded 0x171606285c48beb 0xb22fcc3611155 0x314194888d0772) (w 0x186e2c586e08c03 0x1a5e11788df1301 0x1ea434a46b98dc6 0xd1c36a46b98d72))) (q (q (w 0x54c58146b98d72 0xc7c36a46d382a2 0x6ec030858500d6 0x184c2ac814d0c7e) (w 0x101442885a3023e 0x2634498411f885e 0x161621784050e1e 0x18fc372893b05d9)) (q (w 0x122c28a853f0b0a 0x15ac35886e1023e 0x18c10a81390242 0x15642a785bf0b9a) (w 0x168c2cf87f50f7a 0x17ec36688510b36 0x5f430980c5029a 0x295a08fc42f080a)))) (q (q (q (w 0x31408f802d03ce 0x58a08fc58b077e 0x139c250412189f2 0x1cc06841638826) (w 0x13d442f802c8a2b 0x27943aa453f89ee 0x127c2e687f50636 0x13143b98421018a)) (q (w 0x8c410c83688b0b 0x1bae3b18369845e 0x1c439880b90c49 0x1e6c41546fb80ee) (w 0x1c5c0e546ff83c6 0x6660f186ff0332 0x1bfe3b2806f0db9 0x1c5e05c88f50c49))) (q (q (w 0x844519473b8dba 0x1cec39887a90c92 0x1ea4324473b8dba 0x1d923cdc22b0ee7) (w 0xde4058473b8e76 0x84434486c3153a 0x253c39880b5044e 0x124436e83bf098e)) (q (w 0x1dcc4a587610e76 0x1d84248894f0e62 0x1b7439d83bf1296 0x1dcc3cd87628ee7) (w 0x1cec248894f0e62 0x1b744a58761077e 0x8dc494875e8e77 0x1b0c34482030242))))) (q (q (q (q (w 0x17542b48211044e 0x8ac2048763093e 0x19a407788970eaa 0x1bec324873b0e96) (w 0x1d840e280750c4a 0x48643586dd1296 0x1cc403fc0b900fd 0x4863b286dd0242)) (q (w 0x48439d89390e95 0x1b743d4864905b6 0x48438b87308243 0x1ff2090c9870dba) (w 0xb6e13d8275049e 0x12f2334c3711575 0x138417646fb89c2 0x253c1b187648e2f))) (q (q (w 0x1a2421e87b50e62 0x1a7411182210c92 0x98c09086a7018a 0x7e42544363877e) (w 0x91c05d815a8953 0x1cee1bc893c82b7 0x1a9a3aac2310ec5 0x16da3afc1210462)) (q (w 0x2a543b2c2bf06be 0x8c43b184c10ee7 0x48435383630dba 0x91413b479b8c92) (w 0x3b23d1c1a9021a 0x1e6c3d1879b03fe 0x290a076c3630dba 0x1a9c07686c3042a)))) (q (q (q (w 0x8643b1479b8242 0x1a9c07686c30f36 0x85c32440ed8242 0x3b427d86ea8f37) (w 0x48435383630dba 0xd8e29f84c081db 0x1a9c06280790eaa 0x1d5637386490242)) (q (w 0x1d843af85850ec5 0x192407686a70eaa 0x1302076c1210dce 0x24b436e458589ee) (w 0x1a9c07686890442 0x1cc3cd40ed8242 0x3b436183550c4a 0x22723aac1210d4e))) (q (q (w 0x16143b1475f89ee 0x1a9c10682190dba 0x137c016479b8242 0x1e6c3b047a389ee) (w 0x3b607686c30eaa 0x3b439883490c49 0x4841b486a68eab 0xefc3d183698ec6)) (q (w 0x1d5409086a7018a 0x1ca23aac3690982 0x67437b472983c2 0x1d820cec27b04ea) (w 0x3b43988755068e 0x1d564f2889081db 0x3b60768347030d 0x31441687e10059))))))))) (q (q (q (q (q (q (q (q (w 0x13dc26f86fe830f 0xda407687610982 0x1bfe37b820281db 0x1a240ce80bd048d) (w 0x86411786490d86 0x1a9c25b869d0462 0x3b2344c0ed0242 0x1e6e34487630042)) (q (w 0x1a243b1877301d9 0x1e6c32482170d86 0x90a3b9c1210d4e 0x1b74121c0b90446) (w 0x3b409086a70ee6 0x1b72344c6890ec6 0x1a9c111876383c2 0x1d8a3b9c6890242))) (q (q (w 0x4ec34487310172 0x4ee07687730c92 0x4ec344c3550ec1 0x1b74121869c8277) (w 0x1a22121c1210d4e 0x4ec121836909ee 0x1e8c252413b81da 0x48435380c5077e)) (q (w 0xdf4324424383f2 0x90c36e82bf0446 0x1a9c06287a3152a 0x90e07683bf0242) (w 0xda609089910d4d 0x192607688310c91 0x192410b87650d85 0xda407681210d4e)))) (q (q (q (w 0xda41c58af686d3 0x189407682430ec2 0x48435386eb0276 0x4ee18c80a281db) (w 0x171c121c867143d 0x9c40e885528633 0x159c2f0436983be 0x192621584b90acf)) (q (w 0x21446987fb143d 0x52c3a54689803e 0x1fd4359414b81da 0x262c353469d8b9a) (w 0x19422b46c38242 0xf60ef803c80cb 0x1b7427e814b0981 0x1bac076874b0d86))) (q (q (w 0x9e2076c1210d4e 0x1024409412183be 0x1a6034812c8297 0x1582096c49100dd) (w 0x1bb439940a5814a 0x1586095846288af 0x1b0e16b835f1381 0x1b76362892d0dbd)) (q (w 0x23e118822f011d 0x1bae16982d70635 0x233a376c6e70161 0x4042a941a38346) (w 0x1b122fac19d0bea 0xcba047c219011e 0x1daa197c4a7148e 0x1b7c313806f02f6))))) (q (q (q (q (w 0x4d424e81f703f6 0x1d2e49380ec8e63 0x1d443a9852310bd 0x1b6429185848ec3) (w 0x1d443b0849d00de 0x1d8e44784a48ec3 0x8c3a9849d06d9 0x1cb43b18751018a)) (q (w 0x8c218436d8ec2 0x1d84396836d11a2 0x1d4a011c0c50ea2 0xdb6062894f11ce) (w 0x2c523b0c081007d 0x1f7a1b6c72d06da 0x1a2429c47638726 0x7d439685398eea))) (q (q (w 0x9a40e887fc8d13 0x1a2436c41d183ea 0x1a26011874f06da 0x54e0a9814f08d1) (w 0x23c23b2ca5d0d7d 0x199434487738046 0x24b435f46898e5a 0x1e8e1b686d90f37)) (q (w 0x3223d8c2d10ee9 0x174401284bb0186 0x21ec1b482690e32 0x1ac03686210c8a) (w 0x1a1443481bb00c2 0x15643d181af042a 0x269c34489130baa 0x1d441b686d90fba)))) (q (q (q (w 0x30e39680230e9e 0x1914134c3ed0e41 0x6ec342806d03be 0x30c39681af042a) (w 0x1d3c48985d50ab2 0xdb6310879b0046 0x1d441b6826b0ea5 0x1afa1b6c8690c42)) (q (w 0xfb60dd81af05a2 0x171225dc7b10c41 0x1afc0768809061e 0x15542ab87890976) (w 0x1d4c322806d07da 0x1dd439688690e92 0x6a438c430f8c42 0x6a60ef827504f6))) (q (q (w 0x1884131830f10f6 0x1d441b6874d04d6 0x188406180230e9e 0xc3e0fa85388187) (w 0x6a4139824d143d 0x287c04c87fa86db 0xc3c3a7409983ea 0x188406186650e5a)) (q (w 0x77413940c38046 0x1cb40458772861f 0xfcc07640c38186 0x12ee37b820487db) (w 0x1d4c10688e70d7d 0x31406186d9129e 0x118c07640c38e5a 0x155e29184c48a73)))))) (q (q (q (q (q (w 0xc5a04bc0970c89 0x1dce2e686898fea 0x10843a48127093e 0x1d342ab840d018a) (w 0xa0418d45578e9e 0x15e42e687f507b6 0x1ed43a484210802 0x1b64412874d0a46)) (q (w 0x1d3c3a880c315da 0x85c3b247498046 0x19943a4864503ba 0x2bb436c88250aae) (w 0x155e06187510046 0xc6a3a4c4fb117d 0x28f43bb474d8a46 0x1d963a7874d055a))) (q (q (w 0x127c2e687f50a89 0x1994342840d018a 0x1afa2a2c74f0eca 0x3e2332c245042a) (w 0x30c0118545134e 0x155c57686d90ea2 0x39415680c08a8b 0x1afc2db81d301c2)) (q (w 0x18841ab86fd042a 0x3063a786d90cca 0x1a12070c52305d1 0x30c01185450182) (w 0x1302011c55715da 0x1592060c379134e 0x131436c80c108be 0x2bb42ab802306f2)))) (q (q (q (w 0x3b2011c7510186 0x89c32240c18926 0x188405c872c8187 0x8c35188790f52) (w 0xba652580ec81cb 0x9ba061c0e50185 0x1cb405c86210046 0x96c1bc8a9c81cb)) (q (w 0x98c24e82030dda 0x3943a880c30d0a 0x1dc10886448187 0x1a8c0e280230d46) (w 0x30c35f80e50046 0x9be4c386a28187 0x30c36c80238046 0xdb408081948187))) (q (q (w 0xafc1bc80e48203 0x1d443a9885f152e 0x1d3c01186d900de 0x4d40bd40238186) (w 0x39622485308187 0x14e21b6c77d0a79 0x8bc01145318256 0x15243fa89dc8a7b)) (q (w 0x14f629e86848a8b 0x1a1411489870db1 0x14f629e86a30046 0xb0c144856f05ed) (w 0x1dec1b684fe8513 0x1b9c29e42c389de 0xdb60ee827085ef 0x6fa27fc7190625))))) (q (q (q (q (w 0xbdc4b0455783d6 0xbde0118b210046 0x8c1188219012d 0xbdc36c826f0a7a) (w 0x25e25b85a08047 0x89404b84b70d2d 0x88454e860c84df 0x9bc315849d071e)) (q (w 0x314016862d0476 0xd54062802d0262 0xd5430941318046 0x31401680230477) (w 0x1de41a041318262 0xbdc0cd89c485ef 0xd04062802d036a 0x21844e2419b8cee))) (q (q (w 0x1ed217bc38f098a 0xf1a29ec3410b4a 0x8fc2cd859f0b7e 0x16541ed82010482) (w 0x12d4076844f07e2 0x1b6c210831b0502 0x1b1c29e83590f6a 0x19dc0cd838f05ee)) (q (w 0x162c1a086cd0bf6 0x8c37281310dc2 0x1b6c08f811c8337 0x85411686c70c6e) (w 0x1b842c580230336 0x196208ec4b70262 0x162c22f850d13ee 0x47e08e81310dc2)))) (q (q (q (w 0x167c3de85bf1261 0x1efc0cdc44f0b36 0x47c202821901da 0x162c06285fb0856) (w 0x1b8c25681310dc2 0x47636d86e5023a 0x160a08fc2150d8d 0x162411186510f8a)) (q (w 0x47403780c5005a 0xbac26042018262 0x1f14328423f952a 0x88c40d8a4c8483) (w 0x8041128221041a 0x4c408e806f0ede 0x4c64df8a7a823b 0xf9a100ca410e65))) (q (q (w 0x127a175c2e105ca 0xbac17bc7950b96 0xd06062871507e6 0xd6627b84df0239) (w 0x61e20c8453030d 0x197438a87b30b59 0xb841ac8add078f 0xd0438f872305ca)) (q (w 0xb8420c83c688a7 0xd0438f84f505ca 0x1c8c22984f50942 0x1b421e3c3410e3e) (w 0xd643d0445380de 0xd661a0871f0e46 0x1c8c1a082a30e3d 0x78436842a386b2))))))) (q (q (q (q (q (q (w 0x129449c872700de 0xd34011870909ea 0x1bd4151861906a6 0xd0438f8723078e) (w 0xd3611286d08547 0x1c7c4f683598546 0x114c39343c78682 0x114e38f84e90a06)) (q (w 0x129a1e3c341078e 0x10ac510453d83ee 0x105438d87150adf 0xb9417082df07de) (w 0x3141a0871f0a7a 0x160e0f084a68a7b 0x1c6c38a842b0b59 0x1c7c17282e10826))) (q (q (w 0x1c7c2c185958682 0xa8c29e865d0682 0x14f41a986f48a7b 0xd341e380230c32) (w 0x7e44ed434d8546 0xa8c2ca835986b2 0xf1e1a683410e3e 0x140438d87bf0e29)) (q (w 0x7e42f484ab0fea 0xf1c393802d14d2 0xb8c17280c5077e 0x16541a683410e3e) (w 0x114c092402d8546 0x1c7c2ca802d0046 0xb61a682a30682 0xd341a083590e3d)))) (q (q (q (w 0x107427384a4824b 0xd0438f802d026a 0xd0438f81e7024a 0x17d4363402d869a) (w 0x1c6c33e82190a02 0x1c542d6842b086a 0x1c9c03786d103f2 0x1c7c17282e1005a)) (q (w 0xb61a682a30682 0x49620a85010951 0x10540928a150239 0xb432e81fb14fa) (w 0xb61a0871f069a 0x1c6c21583f11441 0xb8416f80c5005a 0xb638a82a305ca))) (q (q (w 0x60c4d6412581da 0xd0603f87088547 0x47627084f90239 0x17343fa812712a5) (w 0xd360628409093e 0x8a1acc4fd0045 0x13d401143c789d2 0x446088802288a7)) (q (w 0x8a254c4f10045 0x138c01144ab8a06 0x13a627c802289c7 0x8a1c0c3810045) (w 0xe2401144f18a0a 0x43e08780228713 0x8a085c10b0045 0x13b401143838706))))) (q (q (q (q (w 0xbe617c802289db 0x8a1c2c3850045 0xdfc0114387870e 0xbee17d802286ff) (w 0x8a1d9c3b30045 0xed401143b7876e 0xbf617e8022876b 0x8a17fc2ff0045)) (q (w 0x45c01143038606 0xdce1b98022822f 0x8a1bac3750045 0xebc011437786ee) (w 0x4160828022875f 0x8a081c1030045 0x46401140ff81fe 0x45608a80228233))) (q (q (w 0x8a1ecc3d90045 0xf4c01143cf879e 0xf561ea802287a7 0x8a1e8c3d10045) (w 0xefc1dd402387ae 0xc161df83048777 0xe621ebc3bf0a1d 0xefc2854399877e)) (q (w 0x13e61df850689eb 0x4721dfc3bf0a19 0xe04476411d89f6 0x140e0ff85b889fb) (w 0xb6a282c37b1521 0x44c0d142db83ba 0x68e08485148227 0xb0a080c1df0201)))) (q (q (q (w 0x98c21242c38496 0x141e1318950884b 0xafa285c3fd1489 0xf62286c38506ea) (w 0x1004301450f822e 0xabc0198031005e 0x1c2228ac2b50566 0xd541a386190806)) (q (w 0x16561c084c08a7b 0xc7a2dcc50d0981 0x191603a86218702 0xe02332c30d00fd) (w 0x1d418f8a2f0776 0x1a16092869a8cfb 0x65434bc71904e5 0x1a8e39281050232))) (q (q (w 0x3b2267c3b3099d 0x191430c46bf85d6 0x1a6c19a83430e12 0x1f4a36cc0ed005a) (w 0x1b6437ec71f08a6 0x1c34076802d0d36 0x1cb61ac85948db3 0x1d3e386833b0db1)) (q (w 0xc401783f10c05 0xad415982af0066 0x13cc3cc475181da 0x1a6c1f787510e36) (w 0x1d3c38f80ed005a 0xb43cc869a8ea3 0x1d3c38f84f301da 0x1d9619c86f48ea7)))))) (q (q (q (q (q (w 0x1b6438687530826 0x1b423a9c74f0e3e 0x128c393806f0fc2 0x3b4016869b03e6) (w 0x1862251c74f0e3e 0x1c3436c84a3067a 0x1d3c50e871e8947 0x1dd415186d08eeb)) (q (w 0x16ec3a9871b0cba 0x1c3424d82eb0f2a 0x1d92151c0ed0ea2 0x128c3a7871f0832) (w 0xa8e151870d0db2 0xb424dc1db0d35 0x1bc50387268947 0x1b66076871f0946))) (q (q (w 0x128c36c88070da1 0x1b42251c0ed0e3e 0xb434d84a30a7a 0xb0438a453d81da) (w 0xc7c07983650796 0x186442a807513a6 0x14f41a383550e12 0xbc17182df0946)) (q (w 0xacc15780330062 0x3b4016869b056a 0xb041ac85b88583 0xb8416f8a2c8947) (w 0x21ac32e453d85ca 0xb434d853d0306 0xfe425186d10926 0xb0428643f981da)))) (q (q (q (w 0x1bd41a587088a7b 0x1c6c38883cf05fa 0x46a36cc2c107f2 0x1b6442b831f00ea) (w 0xbf414b832b01b6 0x1a6c1e983cf00b2 0x128c15180ed005a 0xb041fc87110e36)) (q (w 0x3841ab86f481b7 0xb434d867d0c32 0xecc1d783b501da 0xd0416082a301b6) (w 0xa8c06d83b30e4e 0x14f416084a30da2 0xb434d82c10dfa 0x126c25240db81da))) (q (q (w 0xa8e38f811b824a 0x180a160c373057d 0x15ba195c9e70856 0x1c8c17282e105be) (w 0x124c30182e181b6 0xc4017854101da 0xad415982af0066 0x3b21fcc71b0546)) (q (w 0xdfc1e744a387e2 0xfe4160853d85f6 0x15061fc853d13d6 0x150417e82c1079d) (w 0x1c9a1fcc3f90a7a 0xbc2488495099e 0xacc15780330062 0xe4c2be4495856a))))) (q (q (q (q (w 0x1b4415087268727 0x133e17080ec8543 0x127c2e587950d7d 0x1c541f683f9092a) (w 0xf1c15042a38546 0xa8606d871f0956 0xb7c215840108cd 0x180c06d872305ca)) (q (w 0x145415043f98a5e 0x8ac4e944958546 0x1b44092869b0f52 0xabc0198031005e) (w 0x36c39182b50566 0x124424a832a8a2b 0x13c4393871b095a 0xa8c15085150952))) (q (q (w 0xbc17182e505be 0xacc15780330062 0xa8e06d8723056a 0xbdc16fc3f305d5) (w 0x204432e840901da 0xd5430c42e38e2a 0x30434282a305c6 0x1c9c24b80ec85c7)) (q (w 0x1c7c092869b147e 0x1ea431e42e585c6 0x1c8c17286d10456 0xb96092869b01b6) (w 0xb840ed8a090e35 0x1974076871507ee 0x1c7c092869b1032 0x126a171c2e505c6)))) (q (q (q (w 0x1d450242e5824a 0x1a6c15183530c32 0x49617186f5024a 0x10ac24287c31395) (w 0x3b438d871505c2 0xa841b583ef0826 0x36c391849d0236 0x129a08dc1250e12)) (q (w 0x1c2208dc11b05ca 0x46c37a8125068a 0x46c15084a48237 0x1c7a08dc2e5093a) (w 0x17b2150c11b0182 0x1c9c38d848107f2 0xacc06d84a909e2 0xbc0198031055e))) (q (q (w 0x1c241a382a1056a 0xa8e08d871f024a 0x1b4409283410e4d 0x100426742a38546) (w 0xa8c276871b0542 0x1c7c0928709068e 0xc401786030236 0xad415982af0066)) (q (w 0x46c174871e8543 0x124c16f87950b96 0x180c076811b0e3e 0xabc0198031005e) (w 0x224a151c2b50566 0x3b4016869b03ae 0xbfc08c802285c3 0x2e436884ff05c7)))))))) (q (q (q (q (q (q (q (w 0xa8c32e82e10c32 0x1a6c15081250e12 0x1bd2016c0ed005a 0x46c38f802d0696) (w 0x180a016c1250e12 0x46c38f849305be 0xcc15782b30062 0x14a407682b5005e)) (q (w 0xecc39384810bda 0x3b424980db005a 0x1c32016c11b0e3e 0x494384802d066a) (w 0x1c7c1a3811b0e3e 0xb609287090236 0xbe30680b90ced 0x2e403886e7058d))) (q (q (w 0x217c13e86288063 0x138c0d5862d0c56 0xc431580210982 0xc3405c81ab0c5a) (w 0x1b5a010c071005e 0x4040d44031866e 0x36e1d289988067 0x1c62080c4f70b65)) (q (w 0x1c64472411b8232 0x6a617d83d8824b 0x14b201ac02d0069 0xb42bf42a1805a) (w 0xabe01689488547 0x622159c02d0f4d 0xb42954189805a 0xb60168782856b)))) (q (q (q (w 0x38216fc5170069 0xb861e780e1875e 0xd0c17e83810e8e 0x47404583550b62) (w 0xb961a787390ed6 0x1abc1a787a90e71 0x1b92172c76f05ca 0x1c6444f42eb930e)) (q (w 0x77c08b80a10036 0x20c1dd42f7810a 0xbee1ba89cc8107 0x1302195c6e70c81) (w 0x8ac195434189fa 0xfe63b189448657 0x2b0c36a4413895a 0x1a0423e86408903))) (q (q (w 0x1b545688978892b 0x1bc39c897909be 0x136224dc49d0daa 0xe1417d44cf8766) (w 0x1456134898289ff 0x1aec28a82170c81 0xa9c28082630902 0x12061188736854f)) (q (w 0xa9a28ac9110329 0x10d423142a783c2 0x130454a82fa8a53 0xd02295c4e305f7) (w 0x21f417d434189c6 0x10ee21d89cc85f7 0x2732296c4c10e6d 0x15aa29ec737152a))))) (q (q (q (q (w 0x178425c84850ee6 0xfa242c42b0b02 0x11fa2a0c1050232 0x4b4460456f831e) (w 0x14f42c984c08aff 0x154a195c32b0e6e 0x7540ce827301ba 0x67619586d5048a)) (q (w 0x19044e881d504d1 0x1aec10f819d0d76 0x84c35d4269833a 0x14f60f687348657) (w 0x19044c382110da9 0x1aec134873708fa 0x21ac330419d833a 0x67410d868084d3))) (q (q (w 0x86c22386408437 0x83c36a421b84fa 0x86e0ce86810436 0x16c636a819d12f9) (w 0x114001829d0511 0x5f409e83df08da 0x1ff2022c42f0246 0x7a41398275020a)) (q (w 0x153c3fa8044853b 0xc242ea85cd0b7e 0x1ce2022c4010afa 0x67434080450a56) (w 0x87439b829d0cc2 0x1ce214ec19d0d02 0x1a0414e804504a2 0x1ccc10d85b1033a)))) (q (q (q (w 0x46416d452b8e5e 0xa7433081198e32 0x86c2d8852b0e66 0x255c076421b8e5e) (w 0x6ac1aa8044853b 0x11a42248a670e72 0x21ac33083090b7e 0x1a0421786d50402)) (q (w 0x1ccc3978401033a 0x3b2100c21b0d76 0x198439c852b8e1e 0x3740b687fd14ce) (w 0x9140ea889b04ea 0x1ccc0ce86810402 0x5b610d86bb0e5e 0x80603788e70e71))) (q (q (w 0x1a04100820f0d75 0x14f2100c16d033a 0x5b610086d502da 0x1064076870f0cc1) (w 0x86e1d682848403 0x6fc0ec83570c39 0x118a1d6c7d30e6a 0x14a229ec7370f66)) (q (w 0x1f4c39a853d0246 0x674340872f0246 0x7bc00f81468a53 0x5b42948661082e) (w 0x207a0a3c3ad0df2 0x5b20a3c14703b2 0x22c0d586d50066 0x14b20a3c1470e72)))))) (q (q (q (q (q (w 0x1a0411487370a1a 0xed4011416d833a 0x5b436a419d820a 0x1cd40a3827d130e) (w 0x6520a3c0ed0fa6 0x754392889b01ba 0x5b6087803e81bb 0xeb61cf82ef079d)) (q (w 0x4f2294c14712fd 0xaba007c185001e 0xe9c1d0893f085a 0xf7c144846c855f) (w 0x12f2296c52f0f12 0xe041e2453d8702 0x16c627889de878b 0x1dc22d9c4350a71))) (q (q (w 0xf5a301c23f0462 0x10043594619823a 0x186430182408c7b 0xb9443c862c8483) (w 0x14cc279811d0d5e 0x137436542e588be 0x12dc10c82310cfe 0x14fc1c78ae489bb)) (q (w 0x24ec06283530c5a 0x13cc1a2873889e7 0x1abc2a68aa689e7 0x14fc2cc85888a7f) (w 0x24ec24e84f30d5e 0x20e300808289e7 0x10c63b884f30861 0x462279c80f0c5d)))) (q (q (q (w 0x13c4139453f89e2 0x14fe0ee81a50a7e 0x46408287fd04e5 0x4660ee835905b6) (w 0x182a2c4c11d0fdd 0x180603a8613101e 0x1f6430981e90c15 0x6460c88a1e8c07)) (q (w 0x18da32ec1a504e1 0x1c74362467d8d72 0x6aa33fc64b0d16 0x18aa342c08b0f3a) (w 0xf6234dc60f0432 0xbfc01146b985fa 0x96c48446bf822a 0xafc1c885348da3))) (q (q (w 0x85447386c48a6b 0x25b2332c6650ed6 0x192c332868b0dce 0x40c01f46658446) (w 0x1b441eb4115822a 0x1b143da87c5127a 0x88c110820d0c96 0x19943998263093a)) (q (w 0x1312368c2250ed2 0x9429246d98702 0x1314385893d021e 0x88c106864b0d8a) (w 0x1da436883810d16 0x14963328733044a 0x14922b2c14d0ac9 0x13c43b346658442))))) (q (q (q (q (w 0x6438c87ae8deb 0x7460f181d1027e 0x74416d81910131 0x6461fa89408133) (w 0x106a0e8c39707b1 0x106c0a243f58606 0x1c260f1892a8dfb 0x1c3604c82230dad)) (q (w 0x1a84388c8110355 0x1b5c3a3808b0e1a 0x22c388470d8132 0x1c4604c86d70e8e) (w 0x1a0c3a2873f0d79 0x1cc1108225041a 0x26436b808b0356 0x1a8438686430e8e))) (q (q (w 0xf1c3d0470d8e22 0x1c560cc870c8e23 0x1c5435e820f0d05 0x26436b81e314ae) (w 0x1aaa386ca3d0e1a 0x1c563868a170676 0x640f184770555 0x11de19d870c8557)) (q (w 0x28c0858b19157d 0x27e38a81e3013e 0x32c38482bb1129 0x27418e817f051a) (w 0x7c0f1810b0706 0x175c0ac83208197 0x1c540658abf0072 0x272065c09f003e)))) (q (q (q (w 0x32c01f80810206 0x1c540f1809f0032 0x1abc19f806e813f 0x7c00c86991056) (w 0x21043d740cb8e1a 0x78c4058081007e 0xcfc34c41038196 0xc9414c81030556)) (q (w 0x1c4435741598e1a 0xfd2155c06f0d56 0x134c1de42ff85fe 0x74401583d10576) (w 0x1aba015c05d072e 0x167c26985bf039a 0x4ec1ed83d107b2 0x106c21782a90502))) (q (q (w 0x19cc01581a70d52 0xbfc35283f30532 0xaac0ac81cb093a 0x24c58c810301da) (w 0x1cc065880b0102 0x1c3419281e3013e 0xcd4355402b8e2a 0x1c5438683c700bb)) (q (w 0xac0d586af0d3e 0xccc34c40938116 0x24c0f1805d109a 0xae386802b0d3e) (w 0x1b8403781990edd 0x130202ec66d0132 0x78c52b409389c6 0x264370806f0ede))))))) (q (q (q (q (q (w 0x1a3404c86e115d6 0x1dba02ec05d0cda 0x174314806f02f6 0x774073409f8dc2) (w 0x19b404f87fd0cda 0x9444ab876e8197 0x1e418f4103846e 0x19b446d809e8277)) (q (w 0x19320acc55b0d56 0x10c34682171202 0x1d9c08185e90fea 0x1aac12286c70e32) (w 0x10c08e88c68087 0x564149876d0d56 0x19b404f80cb01da 0x8643b640438ab6))) (q (q (w 0x1aac12286c70197 0x40c1a481188207 0x156c02187350526 0x27c02e86290cda) (w 0x9cc27c85408087 0x13ec22e405d84e2 0x1a440378676813f 0x56627385010207)) (q (w 0x40e1e384ab0205 0x5ee34681fb094d 0x19da0ccc4eb1159 0x2a4a0d3c06f0132) (w 0xd1434081d18a9a 0x6641e384df0cee 0x19ec0d38691115a 0x5ee346817b0832)))) (q (q (q (w 0x113c44989e10d05 0x56434641998d22 0x1a3c2a88a4c82b3 0x1ef40cc41a78d1a) (w 0x1efc3434199898e 0x194c07681990b36 0x66625581f9095a 0x19dc0cc84030ce5)) (q (w 0x69c346817b00de 0x19da0ccc1590d16 0x664348890703a2 0x183434681a7096e) (w 0x7461bc831a8333 0x183434681990f41 0x1a343d0860c8333 0xa1416b84448533))) (q (q (w 0x6fc54942858b0a 0x69c30681e7096e 0x11a2155c68d0532 0x16ac44482ff826e) (w 0x167c29780ed089e 0x176c2f085e30f2a 0x194c21584050972 0xdac0ac868b02f6)) (q (w 0x12b430681990d02 0xaac33b84eb0d22 0x1a1c14c81a70d1a 0x40e34682990206) (w 0x27b20acc1f70f21 0x27b4346417b8956 0x2a2a0ccc4b7034e 0x1f4c346429986f2))))) (q (q (w 0x18c2155c4b7034e 0x1a0411183218f8a 0x12dc0d3808b005e 0x19cc08181990cee) (w 0x113c07641038556 0x297c23c863e8333 0x1a34081868f0ce6 0x19ea081c68d1296)) (q (w 0xd2c306868305ee 0x23d401741a7866a 0x1e7c33942ab8ce6 0x1a043d486728667) (w 0x3978556 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008532686258180),(3,237708971094752496350132379657),(4,1612353544764841991),(7,89464680084040120937881605),(8,16711630906),(11,69826572361793),(16,58035117770003944061804588),(17,1153043564357484640),(21,810740851927425076),(22,32039854976030797620887556),(23,864785696656367660),(24,963875879078330393),(25,140753663172761),(26,1783450743219552262),(27,139103053717532),(29,121510330073116),(30,1153027620029595801),(31,11678236816),(33,16643981352),(34,314473344153949009359831146537),(35,1116976828280897564),(36,864793395117391900),(41,1044936280230928542),(43,12819243169),(46,5152356036069580241902734438432942),(47,1134990127547465752),(49,11363649242107258019859),(50,10884146518071693852718),(52,11363649242107861999621),(55,8523808833),(63,116556756066369),(65,5152284225572114146999965187842101),(68,117660496150680),(70,1603340847951945795),(71,131949784858677),(72,10331032382800413229064),(73,140204712886368),(75,105563586273333),(76,12953395353),(79,628950013407439397947771846830),(82,12549873691),(84,16711131201),(87,120409476784287),(88,14631264412),(92,5704785945),(96,991351),(97,1148510821765619737),(98,974901),(99,111225861386503995819302957),(101,1135043453592756277),(106,116558500888628),(107,954809304853225496),(109,115457101795693092269727831),(110,1153054008711536821),(112,9335056922225732558944),(114,15496341444356620484656),(115,1507487),(118,102),(122,102265051390017),(123,314473646385435442063948152894),(124,17181941973),(127,88521357631584),(128,1157564209166975029),(129,11543707692),(130,106113677910112),(133,88521223381088),(135,88521223315552),(136,106113677893728),(137,7674714822310257369228),(138,95668317397088),(139,106113677860960),(140,139101174308960),(141,106115691192416),(142,141304224686133),(143,102262634881069),(144,9445602264932790042777),(146,106113140965520),(148,12147687448),(150,8523800641),(152,9372085520008555503742),(153,161635054764071),(156,10920981453922304860198),(157,990909028090740888),(161,139104932995273),(163,140751716917332),(164,8892235968219786322073),(165,4464643549974147440676),(169,13577312605488242073637),(172,1153058409979322537),(173,71333744642745472147267741),(176,13208400238713585934383),(177,140204444623049),(178,108203214782563847118512175),(182,783714856452989024),(185,66498742336049359281422377),(188,810731504199540760),(189,16711688288),(191,13423386765),(192,11806208975237504245777),(195,9335174008116509614133),(196,158471136067117589551607054342),(197,89464348029142593159110664),(199,132503030833310),(200,13134545706773861965860),(201,132503030800542),(202,132504104607902),(204,8523751535),(205,3980855901653232607363856777873601708385705990),(206,9445701354021337686112),(209,8117526765266242052236),(211,58337017021355550939906072),(212,9445818454209524400224),(213,116556755902488),(214,138550545227828),(217,107602515472418330764410901),(219,954849442933669940),(224,12148088980),(225,9371513478735185936412),(227,12550873239),(230,911162256478245238453284905005),(232,139102919499972),(246,16711688373),(248,1121498023382646808),(256,5050896935448057525483227922989101),(261,122608298713244),(269,9445872513350320529580),(282,138550948823105),(285,864774699459813440),(287,1153061159563862142),(288,628950013665608237786195566645),(289,106115422757017),(291,869297543225516186),(299,139104396091610),(300,138551351525548),(306,89464237222583958203867144),(308,116560379936808),(309,140204712665241),(310,8154023897059201384501),(311,12885925941),(318,116558434082913),(322,1139547611030102188),(323,120960574529689),(324,29017319088586640263872516),(327,120960574726297),(329,12953567401),(330,179226167279687),(331,1638599),(332,9335047913926361972780),(334,1720444884227702843),(336,1841997538375368710),(337,1769972933713297474),(339,1121528812595060820),(341,864785692159803436),(342,119861063262405),(343,33615953909756118042083266279011795824522855317510),(344,98966516015149),(345,487303957775044286251545894066902337191942),(346,19345137664821423367127046),(347,15237839337042702377063),(348,9445872493556695203892),(350,16711753897),(351,1786060),(352,121510330728544),(353,140203907358907),(355,837753101963763736),(357,13134550210374026240036),(358,1693419987928522793),(360,118210453528729),(362,9335119975916029411356),(365,140750441750688),(366,139650124464248),(367,19948973259214048160956420),(368,633901772789741109507687784544),(369,9445732875370438467680),(370,1144053409747542142),(371,77380144857950869198864553),(372,25233924137),(373,139650124464192),(374,140754603188411),(379,968384433756512352),(380,114912724066400),(381,1139527261474259028),(382,132505178546272),(383,911158025127214137753154674725),(384,72845197015620544632070284),(385,132505178087520),(386,1080978823225868385),(388,1896077572308312105),(389,131957301805101),(391,1153027620231053481),(392,107598235323379625314517013),(393,12953567413),(395,13134590746619499847716),(396,106115422855321),(400,9445872493554546606108),(403,102264849571869),(405,954865383973224513),(407,1121514517064654998),(409,959361288897986604),(416,1148556999643529244),(422,77380587498696009467732009),(428,141304224292960),(429,128150638308093626264731674),(433,1139547609687597174),(436,869299193298288793),(438,869299193499689120),(439,756636626188566556),(441,121510733455456),(442,139103053766752),(443,121510732996704),(447,121510330736736),(448,139103053717600),(449,121510330343520),(450,139103053652064),(451,121509793472608),(452,139103053258848),(457,210565000536168),(458,1144050653250363417),(459,864785696991641644),(460,9298154428527721807969),(461,140754603188414),(462,1693419988264558633),(468,837768495126446109),(469,106114214461498),(470,1153042457329131601),(471,122610245099616),(472,837725059920863261),(473,140202699579488),(474,122609976205408),(475,140202699120736),(477,1144036915529629793),(479,9482770506746634436705),(480,2576168112700828914875934930903133),(481,943348697831747054072993980513),(482,1153060607123587168),(483,141304358969440),(484,1085478023262970014),(486,9335169524311380041848),(487,1153043565163184224),(488,999920077515260000),(489,1153043565162791008),(490,9445732885816805687392),(491,9482770504547611181153),(492,1153042464845856864),(497,1157562001888378944),(498,107598382910851808959569961),(501,102262970974261),(502,8121032805),(508,38387896323318895109529662),(509,111225861386506744732852297),(513,117110941851801),(515,1135012122008191096),(517,138550612820008),(519,89464679944432381115793433),(521,38388007003783337366839358),(527,140754468864172),(530,477897147441575260404673323061),(532,13134563722822712401961),(536,9482770505089716027465),(540,1135001668459790365),(541,9335137999113988767828),(545,76472675203018160580894788),(547,106115020071065),(549,112162736677019),(553,141304224751712),(554,14093884496543895527471),(555,1080980467190964308),(557,16108085422),(561,544994935452770340),(571,92919001194593),(572,136902150651962),(573,869299193499590809),(574,9445872493004858826836),(576,1135023659967488029),(577,77380144830936419401334960),(578,37783396483985288825479204),(579,138549001723957),(580,990909029432852621),(583,1878068122742308914),(586,9445872492998885212188),(588,842272644174020636),(589,1121512868333387829),(593,7584161893),(596,141304358510688),(597,141303955857504),(601,102262634979357),(605,106115422699664),(615,1153061706769350752),(616,842265492248133660),(622,139646433468469),(625,141304359002208),(628,141304224686176),(630,141304358903904),(632,141303418986592),(633,869294244354129948),(634,9482770506747171307617),(636,9482770506747171700833),(638,1139532208202743836),(639,1139532215987470420),(641,138550545973307),(642,999919528095211677),(643,596745435989643792530539192373),(645,7627097211617881758842143203786793),(646,16980353120),(647,9445723872019474489440),(648,25390246441303524050518020),(649,1153060607123366000),(650,1085473625820504217),(651,1787965337157812228),(652,9298154421375527026716),(653,66498742336049359281397801),(654,1148557009375428781),(655,9335169526511678734456),(656,3547417),(657,16980353237),(658,8854982152512510271532),(659,1135008271435792470),(660,1153038065322328129),(661,572019281861386281),(662,4739062180264293245549874890880678384057319428),(663,3481969),(664,544994935318159405),(665,1153061159563403390),(666,1139530563230867604),(667,3547421),(668,66527702065188),(669,126941380519149862096740397),(670,1153060608667197536),(671,132504104542304),(672,106114550341728),(673,252565158260658879605351178244),(674,10957928986368522166313),(675,864785697729937445),(677,38387564223370526038818852),(678,136903493329049),(679,3547433),(681,106114751766686),(683,12953493657),(684,3547445),(686,132503500562568),(687,102815880953900),(688,4464598511229094764589),(689,38387564200851424833544228),(690,131957301927981),(691,14056927950304977428516),(692,3547457),(693,1693419988264558693),(694,119860458913820),(695,77380144857966262831390878),(696,1697916440126726212),(697,92369244815400),(699,102262634881053),(700,1693419987928916021),(702,206716709838952),(703,14093884498192558989374),(704,127244054745455832122859556),(705,16712007873),(706,139104932823233),(707,9150341748867803717656),(708,139104395567157),(709,136902083477568),(710,4464643547225368592420),(711,140204444180661),(712,756690502862282780),(713,14832853179),(714,140754468642912),(716,16711590041),(718,117110941851805),(719,3449189),(720,138551351279669),(722,9335119974268372779052),(724,140754468184148),(725,13208440776058035019814),(726,33249445000048515221987369),(727,120409476784285),(728,8892199939422767284320),(729,563016480653156388),(730,1135006072613330996),(731,12953542810),(732,17181941856),(736,136902150692917),(737,7121298991500185829529),(738,1860056470595788853),(739,869297544030847129),(740,102815948415129),(743,131954348261434),(744,8117346601489669456017),(747,97318390276254),(748,21103786607843360405955800021114101766),(750,3416445),(751,1121480428177195072),(754,66498742336053757865033852),(755,1603411766451937316),(759,12953313433),(762,9445602263284059578521),(764,14966800539),(766,13134644792564009181220),(768,7859128208850734612504),(769,833265441161150488),(780,77682855995776426979369013),(781,105561170247744),(784,139102516314208),(798,13134626778165297979437),(799,138551351410741),(802,1139527815861051488),(804,37783433377473436244582436),(814,8892199942722040438944),(815,6862909458232288379020),(817,532374366486834592351400026213),(818,1080930438539124789),(820,314474553374970576763074813981),(828,38387564200851426981093421),(830,9298023770805032714268),(831,72542670417288912957702172),(834,828761847507181633),(836,15385093523612065144868),(843,1153027619828400272),(845,1135006072344895512),(846,13909353995516277858349),(849,9445818439364708311136),(857,13134590744420476690477),(859,102266661511197),(860,9445818454209255964768),(863,9445732875367754113120),(865,1080994217529139312),(867,12483231802),(872,8854982152514657853493),(873,89464975254480891217780761),(876,139104060350560),(878,131948912050234),(883,12550774941),(885,15906545869),(886,14631264429),(890,9482743452705223475296),(891,106115691405456),(893,1148557009375559900),(894,9150666034434018713736),(895,12953542800),(901,12550643856),(902,11342651478),(903,4685981958111746170921),(904,140204443902048),(905,140200686117008),(907,140204713058491),(908,12953575568),(912,1153027619828375712),(916,1153058406757933213),(918,139102516682848),(920,1121528261027111024),(925,9335119975919049900076),(932,1139543211641512129),(933,15237978948631150862437),(934,16980287684),(938,881489780609914633399999201381),(943,139104932602009),(944,95667780509840),(959,4686036011203349512284),(960,761196308627398792),(962,138551350435869),(963,9482743415871583944800),(964,3481957),(965,1148554807130595497),(966,140750441750685),(967,299617156988159718045254025248),(969,12147957908),(970,3383655),(971,2941285),(974,117110337872025),(975,14295670937),(976,17181909145),(978,435807185773673309542933856309),(980,14295670941),(981,2576128491667288936085706539925510),(982,1139547607875788957),(983,12752068761),(985,17181941869),(986,139104060350621),(988,3449209),(990,3383679),(991,107599010140683813456879657),(992,1139527816598888512),(994,140754468642973),(996,14295400517),(1001,17181909173),(1002,77380144857964063808299177),(1003,9482437169997410730036),(1004,833265447134036008),(1005,9445881489759491457181),(1013,869295894763479176),(1014,797230050293841964),(1015,140754468872365),(1016,136902688047273),(1018,3416421),(1023,9445602263284059545757),(1024,95118292877370),(1025,15495773988054524100656),(1026,140204712665272),(1027,139104932602040),(1030,94569274712101),(1031,12953493673),(1032,117110136447129),(1034,1153060609002799277),(1038,140754468577477),(1041,140204713058524),(1048,139103053643933),(1049,102266124640309),(1053,139102516387988),(1054,13134590746619634556964),(1061,140754200436937),(1062,1153058407294894249),(1063,17114292399),(1064,13134568226422339772457),(1065,14093884496543493054526),(1066,139102516387993),(1069,1085478023464296584),(1071,140204713124060),(1072,14698373277),(1075,1532079),(1077,1482921),(1078,1153060607526346952),(1081,1121489226148773912),(1082,111225861386506744800010320),(1083,12550660253),(1084,12147990681),(1086,9482765981148183789652),(1087,1116991671687782437),(1091,140754468642989),(1092,13134644792563942072356),(1093,206718655995932),(1097,14429913241),(1102,140754200043673),(1104,95668317429913),(1105,14430027929),(1106,1135017065582436377),(1107,1697916440126726180),(1111,13208440776058035019846),(1113,1228863),(1115,16980344941),(1116,89464680070535919931039752),(1117,1139532216055365696),(1118,9482747966750614061140),(1120,14093884498194169839678),(1121,8892235968219853430942),(1122,1693419988264460329),(1123,1153060609472503928),(1124,17114341560),(1125,111225344855152483302449200),(1127,62870636635070971071570060),(1130,14899929241),(1133,869287645204643893),(1134,869299742717722664),(1137,774704906203734060),(1139,2089147),(1140,121510733267131),(1143,9445881516151327760577),(1145,118210252177567),(1146,1482905),(1149,102265051390005),(1150,121506639339669),(1151,7416419872882147139732),(1153,140204712886465),(1154,1080966173539827765),(1155,140204444229785),(1158,837753101963665432),(1159,756688303839027224),(1160,106115624067225),(1161,1693423287000768553),(1162,1153027620230922393),(1163,999909078707388488),(1164,1117009263874285593),(1165,13134550210373489074181),(1166,131949516365865),(1171,124829523547186387865100389),(1173,12550865071),(1174,1581243),(1175,13134626775416653520932),(1176,34897455101275552323147618288940118525485949198342),(1178,206716307120231),(1179,9482747966750479515712),(1181,1157564209166270528),(1182,1139541012483276844),(1186,14093884496544566927422),(1189,2039989),(1194,1603389776219381796),(1195,14093884491596093177915),(1196,34156213151735780800331821),(1197,136902084083837),(1199,119860459110452),(1202,13134568225872584024105),(1204,38387564200851425169113133),(1207,119860459208768),(1208,140754200363201),(1211,954868686601748533),(1213,120960574455877),(1216,138551351525429),(1219,1581237),(1220,138553096503420),(1223,14093884494344469569567),(1227,1135023666812846133),(1228,14093884496544566927454),(1229,116561655308313),(1231,119860459012136),(1232,14093884494345543311407),(1236,17114341557),(1240,12953493652),(1241,810731500172959768),(1243,140754200043689),(1244,864785694038827049),(1245,9335119974267567374380),(1246,8121032745),(1247,139101979648157),(1250,9335119974268373672000),(1251,105565196886075),(1252,89464348029139843910148101),(1254,119860996178004),(1255,16913006645),(1258,954862085438341179),(1260,10920972448372451778596),(1262,13134644787066249257001),(1264,14093884496544365551703),(1265,9445818439365110898848),(1268,1157562001754292288),(1269,120960574914760),(1270,17181909185),(1271,684579032150540312),(1273,1139547059998621724),(1275,17181909161),(1277,139104395952321),(1278,136902553829545),(1282,14295826580),(1283,140204713124024),(1286,117659892261016),(1288,1116958685332824105),(1289,89464680070535919931039782),(1292,9150670558376892497964),(1293,990909029164490905),(1294,16980582593),(1295,106114550341785),(1297,11806353092076257017881),(1300,140754468692181),(1303,139102919499924),(1307,11806488226453558517792),(1308,14093884494345342271579),(1310,14429790361),(1316,15385147564608570368041),(1317,206716307038249),(1321,1139532214243139642),(1323,17114292408),(1324,2576168112700828883344689084383282),(1326,12953542840),(1328,138550546104379),(1329,864776898751234107),(1334,1135006073418686504),(1336,13134590743870720876589),(1337,13245334264205453803579),(1338,12953542825),(1339,108206203470368407036928052),(1340,963880283500453940),(1341,139652608131198),(1343,1139547609687375936),(1344,1144036915731415198),(1345,139104932995245),(1347,136354073247864),(1348,119860459159610),(1349,119860459044908),(1350,17114341545),(1351,1153060608667246805),(1352,999920078253678749),(1353,138550546104385),(1354,17181941965),(1355,140204713124045),(1356,117111747322013),(1357,16107503721),(1360,139102919499976),(1362,1135006072613380148),(1365,8855247895676850700337),(1367,860288695240237192),(1368,16711663785),(1370,102258474131485),(1371,1135043461646319725),(1375,98967590502465),(1376,314470926117851349310339678249),(1377,16711688379),(1379,815237304729370652),(1381,1531967),(1382,66800973817955370804969525),(1386,9335137999113988505652),(1389,139102986543277),(1393,1144016568389738549),(1395,9335038892430503157900),(1408,1144000075715813441),(1410,138546787115066),(1415,138550545973313),(1416,963869284424753204),(1419,842272094753923124),(1420,828757450534666376),(1422,1135008823070654504),(1428,9150539924846278541409),(1429,13134568225872583958569),(1431,1085478023464296606),(1433,13208400242012188368963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2295837 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c1cb822b0c61 0x1cec25f43978cee 0xfd62708823077b 0x130426284e90889) (w 0xd541c0831b0516 0xccc1cb860d0206 0xa62145c2ab0d02 0x12741eb84c1152a)) (q (w 0x183214cc45f0206 0xd5c33d43338f3e 0x1a0419981030516 0x1a1a145c6730556) (w 0xa2a155c49f0802 0x14d2199c6771066 0x1a440d5807310c2 0x22c4958a571142))) (q (q (w 0x6d431f8abf03c6 0x194c19986770516 0xab41bf831a872f 0xd5c33d83551516) (w 0xbc34081030c1a 0x10e4318445d872e 0x40c1aa83830702 0xebc548813a8873)) (q (w 0xd0c341843908ba 0x40c14581b506aa 0x1a0430683330cee 0x14b2017c397005e) (w 0x295c3da82990842 0x272411180130c62 0x26e41ab8a930316 0x19d42a785d3024e)))) (q (q (q (w 0x102424f85d5041a 0x6d404581fd018a 0x127401781350516 0x19dc05c86810206) (w 0x7f608e85a88277 0x1a2c0da863f157e 0xa2c33b80b90276 0xa660d5855e8277)) (q (w 0x10841f282811435 0x40c20487b5071e 0x17343fa8abf0532 0x6d4549813b0c1a) (w 0x102424f820d0cea 0xa2c33b8103018a 0xfd2017c687005e 0x298433a413b88be))) (q (q (w 0xbc09d81b50586 0x2a34017413b8d02 0xe2c1a686868517 0x194c10c868f09ca) (w 0x1a0401781030516 0xa6621586888517 0xa2e14588e70ce9 0x2a3a199c1b514c1)) (q (w 0x2a2c19984e5088a 0x13941cd4397805e 0x2a2c2d788e28737 0xe5c33a839b0d1e) (w 0x4ec01782510d02 0xa4c017413b8516 0x85c10186748517 0x179c3da43978c62))))) (q (q (q (q (w 0x1fd4145880d072e 0x1a1c200857d0b9a 0x1a0409d86910206 0xaae15581028517) (w 0xc5a1cbc04b0311 0x19d453a8653101a 0x1a3c343842b0432 0xaac2e687f50516)) (q (w 0x1832145c02f018a 0xbc08182d106ae 0x4441c186b88557 0xd54306439b89e2) (w 0xe6c19d868305a2 0x19d4340868b0206 0x1a0a1fac02f0432 0xfd433d82ab067e))) (q (q (w 0x86433a82310c62 0xd32155c1030516 0x4740818687077a 0xa2c155868f0d16) (w 0xc3a1dec6530d02 0x1a3c08e83bd0fda 0x98c145868b0556 0x230c345428b805e)) (q (w 0x3140ee80ed07f2 0x93c12682370206 0xbc1228675096a 0x85c19042ab8d22) (w 0x1a2c199811d061f 0x18c4030883a8643 0x156440682170376 0xc8448985d50666)))) (q (q (q (w 0x6bc08182ab0ca6 0x1a4401782450cea 0xc861a881028557 0xccc1908359061d) (w 0x19ec01782450cea 0x1a0409d828b0556 0x19cc4c3802e8277 0x4140ca413b8276)) (q (w 0xd3c1a381a6820b 0xbe09d802f0206 0x16c35f8a8107b1 0x9ec128824f0e32) (w 0x40e08b82f704ea 0x13c413a810504e5 0x4ee088827a820b 0x119a0d3c2fd0045))) (q (q (w 0x130a145c469072e 0xe2404942ab86b2 0x133c17187128127 0x11143da42e38766) (w 0xc863e284e9061f 0xe3c19082d30635 0x19e407642d38f6a 0xd4c309432185e6)) (q (w 0xcce169883b00e6 0x18a21cbc4f70f89 0xb4e169835306a2 0x1cc1c784890345) (w 0xccc1cb82d30536 0xb4e3d686d48347 0xcce10a8a750d75 0xccc1cbc80f0d3d)))))) (q (q (q (q (q (w 0xd441ac43338daa 0xe2421088ca877b 0x174c29784c1097e 0x127c0be83bd0822) (w 0x1cca1dec411018a 0x1cd41dec3bd03fa 0xfd633081bf0d3e 0xfd449b82a70435)) (q (w 0xbc19986d5096e 0x78436a421b8346 0x1a7a10dc21b0346 0x198439a8147077a) (w 0x10bc1848802877b 0xd6439982f302fa 0x104439783bd09f6 0xccc10d86610e6a))) (q (q (w 0x68e01781a30daa 0x15ac2e687f50c79 0x1cd427287390922 0x150a10dc39709ee) (w 0xf7c22882f10006 0x4e4234846d027a 0x86c330817d0246 0x17542a78401085e)) (q (w 0x174c29785cd0fea 0x1ce424883590ad6 0xe27b873509ca 0x2cac34f880f0cc1) (w 0x17343fa800314e2 0x1244397842f0ad6 0x13dc27287350e72 0x24d439a40038daa)))) (q (q (q (w 0x29c43fa85cd05a6 0x86e0a3869f0e5e 0x5f44738ac30a15 0x85435d821b0cc2) (w 0x167c3fa85bf0b9a 0x10bc0a3869f14e2 0xc07686d50e5e 0x130a001c1a3005e)) (q (w 0x65421d8277017a 0x21dc2db85af048a 0x1a7c10a86bb09f6 0xc39984fb028e) (w 0x1b5a001c6d5005e 0x86e30980bd8686 0xa169ca990005 0x13ec18743338f52))) (q (q (w 0xc3a1cbc2d30006 0x1a5408e800305a6 0xc3e28333072e 0x85449686b485a7) (w 0xc3c2ce8698861f 0x68c01782d30d9e 0x3fc0b640038006 0x5960b4816482db)) (q (w 0x53e0a8814f125d 0x20f20a8c3a11471 0x1ce41c7875d116e 0x10a0b4c06b0372) (w 0x4d43d681a386aa 0x201404c862d0232 0x85c32841b983ba 0x1b2c43586af0372))))) (q (q (q (q (w 0x6e653a81dd100a 0x68a169c2171569 0x1c6402c809f082a 0x69416d8273049a) (w 0x774402813509f6 0x7458c40598232 0x774149824f0e32 0x16420d8215005e)) (q (w 0xbc0cb8141093a 0x26430481dd042a 0x744078632803b 0x16601b84c0803b) (w 0x74281813509e5 0x27e10c8632803b 0x19020a0c4f7136d 0x50432741a380b2))) (q (q (w 0x50600e864d013e 0x50432681f7037d 0x1e2c3ed401d803a 0x4ea0a0c1f709d6) (w 0x7dc15b413b8956 0x1fc434c430f8d5e 0x1abc18785bb07f6 0x65c09d842b095e)) (q (w 0x7dc10e809f005e 0x12dc28180b50432 0xdac18d869e813f 0xf6c25c828106ca) (w 0x10ac15b859b0bb6 0x13ac25586af095a 0x78440386ad07de 0x160c35386a513da)))) (q (q (q (w 0x1404425413b8d52 0x129a09dc6990276 0x127420c80c303e2 0xc3e1c5831a83e3) (w 0xd7442f4333903a 0x1abc26a833312be 0x1e8430780b90d3e 0x127409d869500de)) (q (w 0x2261dc80888667 0x224156830f12bd 0x116c01c816f09b2 0x1a6435781630666) (w 0x1e8430780b90d3e 0x127409d869500de 0x1abc12d895a8113 0xab634a849d00de))) (q (q (w 0x18cc01786e712b5 0x16f43fa822b13ba 0xff426b844908d2 0x1ab4156842b0caa) (w 0x7c455586a50112 0x1bc35781630d52 0x4ec34c849d0d2a 0x137c4ad86ac8113)) (q (w 0x1a5403786af0112 0x1ab458b849d0276 0x1bc357808909be 0x3b424e813b0d2a) (w 0x29e449385ba8113 0x1aa4044829b07f6 0x1f5c03784308277 0x58e356849d09be))))))) (q (q (q (q (q (q (w 0x7c634a806f0d5d 0xab624e850109ce 0xc3e25583c703e1 0x1274255871103e1) (w 0x12b409d80ec83e3 0x1aa40f8842b0d5e 0x2243d08163055a 0x1a54015841c8277)) (q (w 0x129c156813b09d6 0x22414d81e70f42 0xd4c307413b8d4a 0x127418780890276) (w 0x1bc4f6869483e3 0xd941d642ad893a 0x17ac25c84670992 0xc3e25685e10b7e))) (q (q (w 0x12740378a970d5d 0xae60b186ad0572 0xcce54788ef12e1 0xccc4af838b0e91) (w 0x1ab40b182b90d2a 0xae6061869482c7 0x58e0b183450d3d 0xcce05c81e10d29)) (q (w 0x2b520b1c1630111 0x1a7c0a1853d10da 0x50e35681630666 0xba0b1c54504c9) (w 0x50c503419f833e 0x4ec30784e70d5a 0x1b1c3738aa48287 0xbc34a84b7138e)))) (q (q (q (w 0x3b40f0869502c6 0x183c32a8015093a 0x4ec0a186a50112 0xae200ac4e7094a) (w 0x4ec307801502b2 0x128200ac49d09ce 0x127434a80c3083a 0x7c400a80890536)) (q (w 0x540f088c8802b 0x5409d860e802b 0x2261b584b8802b 0x7c400a82ad0d5d) (w 0x50e394802e8277 0x1aaa0acc721005d 0x15020b1c13b07da 0x654122827710ce))) (q (q (w 0x67627882fd033a 0x257a0f8c44f1261 0x7c4076426585f2 0x172c2e987bd0a5e) (w 0x6b42fb865505d2 0x58c0ff84ad0922 0x1ab4215813b0d56 0x774495805c83e3)) (q (w 0x12b42638945046e 0x1a540cb86ad0276 0xa2202ec6a9005e 0x11a423380050096) (w 0x14bc002c92f07b6 0x1742f485ed0fea 0x6b40f880ed089e 0xd541a7835702c6))))) (q (q (q (q (w 0x1aa4215813b0d56 0x53c234404b8d5a 0x17a42f687f50a5e 0x141413283d080bb) (w 0x113c02e84c9073e 0xe0c09d86ab0922 0x8cc31980ed0222 0x674354842b0096)) (q (w 0xd5c34c835502c6 0xd3c34f83430d42 0x1ab425681ad0d2a 0x12e352813b0d56) (w 0x10042cd85bb0009 0x4ec355844f124e 0x1aa4352842b01da 0x12c34985b50736))) (q (q (w 0x1a841ab869906aa 0x1a541a7869f0686 0x1aac35684ad035a 0x12a417140058276) (w 0x6b434a80050d5e 0x1a641a186a106aa 0x1609d86ab06ae 0xca4025c29f079d)) (q (w 0xe0418d83b309c6 0x386070832880bb 0x1a8418d829f05c1 0x1a6400280e10702) (w 0x1a841a7869f06ae 0x4ec35583550686 0x1e5453b80e0833b 0x13a4354857d0b96)))) (q (q (q (w 0x58c02e86af033a 0x1a7c34c80050d4a 0xd0c1a783570d42 0x1609d86ab06aa) (w 0x15b202ec1150045 0x1462070c9890712 0x184a070c0e1070a 0xb640ae41638b32)) (q (w 0x6762c9839905ae 0x1404313809f01d9 0x188c53a878d0022 0x8c43048141036a) (w 0x27e13188730c26 0x50630f80b90e55 0x143a0d6c0b90c45 0x1bc36d41f185fa))) (q (q (w 0x1bc2c542658eba 0xa9c39942898ed6 0xa9e1bb80e0853f 0xbd41d283a70565) (w 0xab61fe844f05e6 0x74202ec2fd00b9 0xafc159c3db0502 0x1b6456d82b98842)) (q (w 0x1ea40bc42e18702 0x18ac0d5822b0c12 0xb8e376802e82f3 0xe042748815005d) (w 0x188c1f9844285e7 0x5e4312806f025a 0x4b60bc81ab0a46 0x6ac09682810e99)))))) (q (q (q (q (q (w 0x13a42ca412d82f2 0xbe6373802e82f3 0x16e2184c3090a75 0xebc1e9433389d2) (w 0xdae096861286a7 0x138c1ac83978c5a 0x1fbc01743998b72 0x83c01081c48737)) (q (w 0x18243d4861d04c6 0xe8647386108043 0x86096862d0042 0x84409683a10c59) (w 0x18b41d089b30042 0x6241574021825a 0x13342658041089a 0x85414982370e32))) (q (q (w 0x1ef4297898f1342 0x15ac20085cb0ba6 0x4d406085f10c2a 0x201431684b50732) (w 0x184c53a861103ba 0x85c30440418042 0x104313811d0f1a 0x843098a750c22)) (q (w 0x4d430089b08083 0x183c0208622855f 0x1060108613055e 0xc5a157cb19005d) (w 0x17343fa860b121e 0x184c4c3860f093e 0x10424e85870042 0x189a020c4210182)))) (q (q (q (w 0x84309804113f6 0x188c29184c50a46 0x1064c3860e8043 0x86010827d0731) (w 0xe8601084a50c51 0x183c176820d0c21 0x184c096862d03b6 0x8431483a103c2)) (q (w 0x137c27b83968743 0x8431483a1072f 0x1d6c42a86468043 0x51c34f43a18e5e) (w 0xeb62d8802e874b 0x12fc26083751389 0xef6002860e8773 0xba1e7c70d0cb1))) (q (q (w 0x29cc2d5415582aa 0x12fc36185b687df 0x40410b84c10d8e 0x2e436f830d0ece) (w 0xa14118876887eb 0x7e410b86c70bea 0x8c44f443fd8ece 0xff636f876707fa)) (q (w 0x1da2208c49d11b5 0x85c32584110f5a 0x1aa21d5c49d0756 0x1da21d5c3ab03da) (w 0x12741448731140e 0x1cc425244118756 0xf1c1988740882b 0x12741d58289082a))))) (q (q (q (q (w 0x189c3f882971146 0xa2439886df0186 0x1cca14bc49d0756 0x1cc43f88297140a) (w 0x2c64117802e882b 0x10540e780e7012a 0xa5c399854d0d52 0xa2406186270e62)) (q (w 0x10441d586df093a 0xa26400802e8187 0x1b7a14bc6d10d51 0x104633283ab8132) (w 0x1aa220ac425005d 0x30c3b386650382 0x104435443ab8756 0x30c3b383ab00e2))) (q (q (w 0x1aa433286de8757 0x19940eb86a88823 0x77406187670dbe 0x241220dc1bf0833) (w 0x8bc3b4441d85f2 0x1076117841c884b 0x189c06183550ecd 0x8543f643ab8756)) (q (w 0xd643ff827b0d8a 0x10743b483ab0222 0x1aa21d5c2630832 0xeae1d5841b8836) (w 0x106e36f86650835 0xeae06187670756 0x106e061841b0ecd 0x85c20ec1bf0d51)))) (q (q (q (w 0x106c0ee83ab0c96 0x199420e43ab8d8a 0x1b7a061c0c30ece 0x10641d580c314ea) (w 0x55e0ab802e8187 0x1ccc05c89870dbd 0x239c193864a8757 0x1b7c03f876b10f2)) (q (w 0xeac3138733130e 0xeae21e802e864f 0xba20cc43f005d 0x1104017415f82be) (w 0x9e013802e8837 0xba0aec15d005d 0x6340174197832e 0x6860d0802e831b))) (q (q (w 0xba012c025005d 0x1744017441d8fd6 0x63e0c7802e8873 0xba21dc7a5005d) (w 0x1724017443d8b8e 0x11062a9802e887f 0xba221c5c3005d 0x53454944459506)) (q (w 0x11464df802e889b 0xba22dc47d005d 0x14c017445d8a3a 0x119e289802e80a7) (w 0x151a1e6c3cd005d 0x53412c447d829a 0xda61b4802e84b3 0xba244c507005d)))))))) (q (q (q (q (q (q (q (w 0xc64017415b82b6 0x12862eb802e8633 0xba098c131005d 0x221c01744a78bea) (w 0x133e2c4802e895f 0xba269cadb005d 0x53453044f38ade 0x5260a4802e8a07)) (q (w 0xa20fc14d083d 0x5341424003829a 0x6760ce802e829b 0xba142c9e3005d) (w 0xee401742e185c2 0xee61868326805f 0x1b6a282c21314c5 0x1c120d6c72f035a))) (q (q (w 0x19aa283c6cf09ee 0x139c4f6450b8186 0x18ac05c87368a1f 0x143c106858a8a27) (w 0x139c3e9801508be 0x5438b8010802b 0x113417c820a8a33 0x139c12d84d90b1e)) (q (w 0x146422f850f0b16 0x82c00a86c68417 0x8842224015893a 0x11164a5813a8417) (w 0x82c222444d8432 0x5424e806f0ee2 0x14044f640158152 0x5622f80150b16)))) (q (q (q (w 0x4ea054c1bf0275 0x1134363420b845e 0x1944116839a89cf 0x13743b8811d05ca) (w 0x1ce400a83948737 0xe6c35787a9072b 0x1abc4c386e51602 0xbcc3b845018736)) (q (w 0xe52179c3950a02 0x1024428417982f2 0x1fd4179875d086a 0x5e43b882e90b9a) (w 0x21ac33880150ede 0x1dbc1aa839b0d5e 0x9141424179802a 0xbce26e86ae85d3))) (q (q (w 0x17342ee84350971 0x18d40cf8504872b 0x10ac325819d02be 0xe2c16b82d90972) (w 0xd9401d837f072a 0x192a0cec5cd0bba 0x222c32680150c92 0x252c32642d9824e)) (q (w 0x222c32643959116 0xb641ca86328737 0x67601d8365033a 0x56e084815b0c21) (w 0x184420c844b048d 0xa24244810902b6 0x56e117819f0432 0x8bc21e824311f5))))) (q (q (q (q (w 0x36c321424391f6 0x7453a863481b7 0x91e1e384a4803b 0x194403781e10c6d) (w 0xbb40244289893a 0x76c09d85a109be 0x452144c28903c2 0x17042d042d982de)) (q (w 0x18da176c445096e 0x13dc26f865100de 0x1294176864f093a 0x63413942898512) (w 0x77c0ac8a1f049a 0xbb653a862e849b 0x182432182f70c75 0xd1c1a783350696))) (q (q (w 0x7c21cac2890c9a 0x239c32841f189e2 0x3d4186807f0833 0x1062225c3950c6e) (w 0x140631981d90d0a 0x1062287c8f50091 0x1824287864b002e 0x5e1ca86370172)) (q (w 0xac2280c4cf0a01 0x5c304850111ea 0x193c05c86090a1e 0x5e1ca86370896) (w 0x38625b837501c1 0x10f2121c2430b41 0xc0c38c42b1822e 0x112e224847f072b)))) (q (q (q (w 0xb820d1c0170345 0x191c07683f307ae 0x17343fa82890c9a 0x193a280c0170c82) (w 0x239c30c450f899e 0x193c14480490346 0xd0428040498c66 0x1240d1c0170346)) (q (w 0x1934445864f0a1e 0x18cc11286330512 0x5c56340498c6e 0x140630483418092) (w 0x143e14483550c99 0xd5430445018a02 0x5c27e84c48a33 0xeac0d1451d8a02))) (q (q (w 0xa24326888b0a3a 0xd9418d41a38a02 0xf6c14084ad0972 0x17342ee83f30fea) (w 0x193c32380ed1116 0x1904144864d0346 0x84c31a8419002e 0x106631b81a30c9e)) (q (w 0x193c31b88e701e9 0x193a07ac6510346 0xcb2280c1a30a0a 0xe7c3d58643038e) (w 0x18e42f98181099a 0x6fc2ea85690926 0x191c20c8433084e 0x3d407684ad08aa)))))) (q (q (q (q (q (w 0x222c2e587bd0c12 0x193431b81a30c9e 0xd04435862f0512 0x2b2c02485010c6a) (w 0x193a024c5010c6a 0x191c21084350df6 0xa241cd40f58092 0x10bc07a864a8303)) (q (w 0x190207ac0490c8e 0xf6c14080170636 0xfcc0c085cd0fea 0xa24326864701da) (w 0x18dc02482290076 0x3d20d1c0170c82 0x190411481a30076 0x3d60248637002e))) (q (q (w 0x5c1108ac70c65 0x193428c86370092 0x165432041a38512 0x73432584e9002e) (w 0x3b41f985d30a5e 0x604114864f0346 0x194402482890c9a 0x12631b864701ea)) (q (w 0xec48140f58586 0x12400b86410c9e 0x1220c0c6350432 0x3d40c041a39352) (w 0x12207ac1a30c66 0x68e3198181930e 0xec26041c78432 0x193c27d80170c82)))) (q (q (q (w 0x71e0e3803b8092 0x1904474819d0ad9 0xec2568647002e 0x12412280f50ca2) (w 0x255201dc1c70c6a 0x49c20485cd0fea 0x222c32381810c66 0xc8a07ac2890c9a)) (q (w 0x77c01d80f500f2 0x60402480170c82 0x1240e3863514ba 0x1240e3863505da) (w 0x13c42a082848077 0x7600e804880f3 0x192c44582990b99 0xa2432686470076))) (q (q (w 0x7600e85910c5e 0x12d4076889301b5 0x93431a865106b2 0x1ef40ef831904d6) (w 0xa24326888b0b96 0x74327803b0c96 0x143c30440db8092 0x1cb432040db81b6)) (q (w 0x193c06d8049002e 0x17343fa863d003a 0x191c01d864b1116 0x5e0d182890c9a) (w 0xec200ec44104ed 0x194099403b842e 0x1fd409c89d90852 0x48c2ea85cd0a9e))))) (q (q (q (q (w 0x48c21785388093 0x36e223801680cb 0xa0407685711495 0x134c2108a7b03a2) (w 0x8fc1eb8381098a 0x19c41318409093a 0x23d4316817910d6 0x1ea400b40f585ba)) (q (w 0x1dc409cc22b0267 0x5e43b5806501ea 0x19c416e88f50c5a 0x23d431640f590d6) (w 0x1d7407a87390172 0x446088801681eb 0x1b2a07ac0f505d5 0x88c10b86e5125a))) (q (q (w 0x14ca0c0c0f50d5e 0x1704372419d9276 0x6743b880f50d5e 0x68e07a82f2833b) (w 0x197c23d80250e31 0x1cc04e80810882 0x1dc20e3c10903c2 0x67400b41cd8346)) (q (w 0x1c641b4419d8302 0x8fe08480730872 0x49c0dd816901d9 0x6bc172876b0eba) (w 0x3d435782f90d96 0xe3c001823f0c5a 0x1d720b4c6e5061a 0xd3c39c406580ca)))) (q (q (q (w 0x15642e687f502d2 0x1dac206849f0baa 0x3d435780c505ca 0x68c3b880170ede) (w 0x5a63168181033a 0x1c6412780250cbd 0x49c0dd806106d2 0xbe436581af0eba)) (q (w 0x1b9408480f50d5e 0x17542ac816900ca 0xb943b5840d093e 0x6743b781a30ee2) (w 0x5c07a86af018a 0x1abc11080658302 0x70c357416981ea 0x1940c0816901ea))) (q (q (w 0x5a62fc83d480cb 0x606032843f0ce1 0x28c04e80190ec1 0x13743b84019822a) (w 0x6761c18016813b 0x12920d1c2f9002d 0x19c40e1c1e508a6 0x2b9a11fc1cd00ca)) (q (w 0x1c2c098810f004a 0x88c35986cb002e 0x19c408c86e5041a 0x17343fa8401039a) (w 0x1940bc850b0af2 0x1b92098c0f50d5e 0x8543658a750442 0x19433880f50d5e))))))) (q (q (q (q (q (q (w 0x8fc098876e82f3 0x5e40c041318eba 0x18b404c86e515c6 0x1abc03286710262) (w 0x6e4338413181ea 0xd44098417980ca 0x10c425241818e0e 0x1c1c0c0804303ca)) (q (w 0x60625b80650ce2 0x14cc0dcc223002d 0x26437281310c32 0x1943388181030e) (w 0x1aba0e6c0f50d5e 0x2e439c80f50482 0x19c415e862d0dca 0x1940e681810262))) (q (q (w 0x3d4357809d02f2 0x8b4001801680cb 0xdd41a940038442 0x3d60398016813b) (w 0x5a098c9fd0651 0x7e40544179850e 0x8c411781a28153 0x127422686c70152)) (q (w 0x2a625b8015077e 0x1e820c0c89d0da9 0x12ac44e40a98152 0xa2a11fc0a9039b) (w 0x1a52120c16501b2 0x12740378599012e 0xe0c143409780ca 0x2a411f86d5012e)))) (q (q (q (w 0x25e032849d00de 0x4ea054c0990cdd 0x25c054423f8a9a 0xf12054c1f9100e) (w 0x20c098426b88a6 0x9ac19c86d7065e 0x7ec0c389fd0d9e 0x8fc05486e30cb2)) (q (w 0x25c032849d00de 0x20c49b81808107 0x25c032849d00de 0x1bc0a686d48107) (w 0x1cdc1268015093a 0x127403786d5126e 0x5a054c09700ca 0x2b0c36381c7042e))) (q (q (w 0x2a424e80650e1e 0x22ec1b140838106 0x2a406280830dc6 0x19424e806f012e) (w 0x19424e806f0bbe 0x992041c0ed012e 0x1d7c3ad414d893a 0x20e04b8083029a)) (q (w 0x1274037840302c5 0x2a4041813b0116 0x68c363408380ca 0x1cf40fc8892812f) (w 0x9940bd80830662 0x5ec37140a9893a 0x536032849d00de 0x5a0b1c1cd0dc5))))) (q (q (q (q (w 0x252c105410b8216 0x273c09d414d829a 0x50c00b41819296 0x12ac25384e68287) (w 0x5340f38181093a 0x19424e806f02c6 0x149c1838a58829b 0x31425a81af01da)) (q (w 0x1b8c0fc894b0276 0x20c0a6849d00de 0x1bc371847900ca 0x1b1a0b1c065093a) (w 0xbd40c44181925a 0x21d423483a702ca 0x1efc0048999128a 0x3b41f8844f14e2))) (q (q (w 0x1e543de859f0a5e 0x2242ed85e10bc6 0x5340b184ad0856 0x1bc4a5813b018a) (w 0x2a40418065093a 0x53608087a08153 0x2a40b1c445061a 0x7e425340a98106)) (q (w 0x61e20d899e82cb 0x5405483b90105 0x1da400a808e8107 0x1bc00a86df0ebe) (w 0x2a4041813b093a 0x8bc3b6408380ca 0x6263d983dc8153 0x1920e3c879002d)))) (q (q (q (w 0x1dc00b41cd9352 0x8fe00a850a8417 0x261c32a42658cda 0x1b82143c23104d7) (w 0x19f4370428980de 0x1da413687328517 0x2d415342998d52 0x1a5456686e2854f)) (q (w 0x1aa433282988587 0x8bc34a4299864e 0xb9609d86aa85bb 0x25ba175c5290da9) (w 0x1982176c375070a 0x13fa179c6590172 0xffc33343238702 0x1fc397434187e6))) (q (q (w 0x26432a43538db6 0x13c4144878686c7 0xc7a1c2c01508be 0x144c371439b86e6) (w 0xe261c483830763 0x5a1dfc2f9161d 0xc7c03b83c58456 0x266c1bf8225077a)) (q (w 0x1312206c3550116 0xdfc20687050dd6 0x1cb2206c3551336 0x1ad220cc99b06aa) (w 0x864117801705f2 0x2c435a44278462 0x1dc00b8705043e 0x1c1421383bd063e)))))) (q (q (q (q (q (w 0xd541bf82bb0832 0x1b3a03bc99b0116 0x266a03bc077081a 0x1dc160807713d6) (w 0x5a03bc3551336 0xe0c1e240b186f6 0xa9e15380168583 0x5a1bdc3270821)) (q (w 0x13ec019438386fa 0x8c410c867e881b 0xebe1d783d08833 0xfaa213c2d7150d) (w 0xb9411880170b5e 0x10c62ce80168853 0x90a219ca1101d9 0x56e04584b702b6))) (q (q (w 0x90e0ea84f10d45 0x10e609a80151535 0x8641178231012d 0x26f421c8432887f) (w 0x34606880168867 0x1aea1d9c3b300c9 0x138c3e2443985f2 0x111e2768064888b)) (q (w 0xccc39b82f90789 0x20c21e2c26306f6 0xdec1d584c508a2 0x5c107873704c6) (w 0x1e3a107c6bb0422 0xe242f2872f01d6 0x83c22f818307ae 0x98c1758211002e)))) (q (q (q (w 0x8e424884c7093a 0x3ae09a808b0d76 0x9a2107c86b0d3d 0x7fc4bb869f01d6) (w 0x3ae0d5806f04c6 0x186427e88b70a59 0x22e44e4845b0026 0x19940c186b306ae)) (q (w 0x6ac39b826303fa 0x17343fa854f0ba6 0x88c00b872f024e 0x10cc248849f0baa) (w 0x1a7c037849d098e 0x60c1aa887c83ff 0x1cdc0a3806f0356 0x2b2c511423983fe))) (q (q (w 0x127c2ea85690356 0x1aec219806f0922 0x2da175c23901d6 0x5c077878f014a) (w 0xb240e2806105f2 0x1244216846d058a 0x1c04840a580de 0x1e3c51b8237047a)) (q (w 0x18417c801701de 0x2942908569038a 0x8e417582fb008a 0x14dc2e9852f03fe) (w 0x6ac248849f0baa 0x1aec03784330e5e 0x1312022c73701d6 0x11423684210a1a))))) (q (q (q (q (w 0x14bc11c82eb05f6 0x1244219849f0ba6 0x83a022c73700de 0x5c02286610446) (w 0x29602282688123 0x1a7c30c822108b5 0x131c1318091014a 0x24639b806f093a)) (q (w 0x83c0dc80eb0871 0x15e2022c0450cc2 0x1cbc05bc4010d3a 0x1cdc048833306f6) (w 0x29434f806f04c6 0xf141954045808a 0xe94284845f09ea 0x12dc037849d098e))) (q (q (w 0x112048c263008a 0x11411280910452 0x24612d8064808b 0x2961958203008a) (w 0x138c1d280930371 0x1cdc1aa804500ca 0x126c09d40a5814a 0x98c05287351296)) (q (w 0x6da06bc0d7014b 0xbe430e86bb041a 0x35e05280d7002e 0x138c13e8227038d) (w 0x8a434f83a50e6e 0x118c024839d018a 0x11403283090246 0x35c397842f0802)))) (q (q (q (w 0x3ae45385788093 0x35c39780b7041d 0xe92024c0490cc2 0x8a439b84e10442) (w 0xdec06b804500ca 0x126a024c2630092 0x6de024873504c6 0x6dc1d282291179)) (q (w 0x11406b80490e6a 0x1264738064808b 0x11206bc84f00c9 0x88417c41b7868e) (w 0x5c17c82348373 0x83e1ac84c083ff 0x8e61118487002d 0x6e611181b9002d))) (q (q (w 0x2a2211ec4e300c9 0x1ed422884210eaa 0x1fd404981b700e6 0x1b04200849f0b9a) (w 0x294c062845d0d8a 0x5c0dc82210d8e 0x24e11c820d0446 0xe6c3da841b1511)) (q (w 0x6ac26080730c32 0x44529809300ca 0x83411082630372 0x22c11c8223002e) (w 0x18a426f84be80e7 0x11405c8399036e 0x6dc31440938f6a 0x6ae02280b90732))))))))) (q (q (q (q (q (q (q (q (w 0x6e600b88610c21 0x6ac0dc83550889 0x106c15f837d10be 0x5c039820d0126) (w 0x1b1c11c82210446 0x5c106822105f2 0x186417040938446 0x1fd4200838f0982)) (q (w 0x83436085790b9a 0x2e40fe852504c6 0x6ac1118017025a 0x1bc11c8073093a) (w 0xbe4110809300ca 0x1ce1108223002e 0x1bba049c38b09a5 0x189a0d5c6f1002a))) (q (q (w 0x3b20dcc629002a 0xdcc4c441fd915e 0x21c1da832c841b 0x5b60b68016810f) (w 0x91a11cc3270d51 0x11436a41fb83f6 0x9a6483808284b7 0x96a03fc07f0089)) (q (w 0xd5c03b429f853e 0xb1600a851e80ef 0x20a164c045126d 0x1c4404142e1940e) (w 0x91e123808285d7 0x83a17cc0151431 0x7ec041420f86ea 0x7ee00a88c68107)))) (q (q (q (w 0x132a17dc4930b19 0x67c33f4309895a 0x40e0ef81028657 0xfe200cc1e30031) (w 0x125c1564375892e 0xdee2758064855b 0x1921bec4df00c9 0x1384032438989ca)) (q (w 0xe3e27780648717 0x1921cdc45900c9 0x92c032425184a2 0x98613080648497) (w 0x19212fc25f00c9 0x954032425384a6 0x97612e806484ab 0x1921cec3c700c9))) (q (q (w 0xedc03243b58952 0xf1626d8064876f 0x1921e3c4d700c9 0x135403243f989b2) (w 0xeee26383ba80cb 0x13e2219c4c70a11 0x131c1eb4439898e 0x2ee05d801687af)) (q (w 0x5a055c0ab002d 0x2b400b40bf817e 0xe461c88016815b 0x5a1c6c38d002d) (w 0x1c400b4027804e 0x426084801680e3 0x5a083c107002d 0x9400b410d821a))))) (q (q (q (q (w 0x3f607e8016804b 0x5a07dc0fb002d 0xe1c00b437786ee 0x43e0878016870f) (w 0x5a07fc0ff002d 0x33c00b40cd819a 0x5e0648016819f 0x1ea014c0b50051)) (q (w 0x244358407b816a 0x3261cd83c6816b 0x12920c9c19305cd 0x1244c042e787c6) (w 0xb9e0f282e6888b 0xb9a226c1010949 0xb9e15e86cf068a 0x10ac25680f701d9))) (q (q (w 0x8dc22682830dc6 0xc342c582e71562 0x79415e86cf0db6 0xfe207bc94b0d2a) (w 0x3b449383b30122 0xa0c3a583e28507 0x15640dd848b1302 0x12dc035859b0b46)) (q (w 0x162c34a81270692 0xc5c4a580f70cb2 0x1a5432c858b024e 0xc6018894b01ee) (w 0xd24017822d01c1 0xc437181010982 0xc64a58695061a 0x1b8c18681010f65)))) (q (q (q (w 0x1a54018858b0856 0xbac30940319296 0x97c0e5406b8062 0x256c25680488507) (w 0x1b8a173c42b0112 0x167c2f082e7029a 0x162c4a58695061a 0xc6018861300d6)) (q (w 0x10843718101097d 0x3b401889650f7e 0x252c34a830d0b16 0xc636d80f70cb2) (w 0x1302035c1e705c1 0x122c498893b1176 0x168c2ac82170376 0x3141f885fb12ca))) (q (q (w 0x162c2de85e9024e 0x96c035861300ce 0x24ec25f40f78062 0x3c42ec83ca8203) (w 0x1ecc262845306ca 0x1b342fd84650202 0x10b421184210b2e 0x1ac309858b01ee)) (q (w 0xe8c1b3835a81e3 0x122c2468035014e 0x6ec28b802d0db2 0x168c3c4855900c6) (w 0x1b3c154828107c2 0x103c177800d0026 0x3c423588b91392 0x108c216861300ce)))))) (q (q (q (q (q (w 0x4bc07b806b0842 0x17ec1f383e90522 0xfc4018825b0d9a 0x169c09380c50b16) (w 0xea009c5bd0a92 0x113c49d83c70122 0x4e2c580130892 0xc412d8037116d)) (q (w 0xdc3878a7e805b 0xd62c5803104b6 0xab40dd848b0991 0x28bc227887500c2) (w 0x13042d284531276 0x3142fd84c5006a 0xc412d8037024e 0x15642cd87bd0f2a))) (q (q (w 0x25942cf85bf0b46 0xb62c583f1005a 0xa0404981d112dd 0x4c3fa8a7107c2) (w 0x49c2c583f1005a 0xeea009c03104b6 0x4c419780e91542 0xaf436783390dae)) (q (w 0x24ec018825b03ca 0x19644fb80130cb2 0x1bac4f5402d8026 0x4c0e186588063) (w 0x252c34a80ed0db6 0xd61b083ba8027 0x252c34a802d0db5 0x552009c01301da)))) (q (q (q (w 0x2440e5402d804a 0x1a5400989ce80d7 0x2ac10340a79296 0x3d40ce831c81d3) (w 0x3de058831e81e3 0x33a080c19d063d 0x1614009412f804a 0x1e0402b81c88027)) (q (w 0x7c157813f0102 0x20404a82ae80af 0x4ac2b180b48103 0x1a5407686db042a) (w 0x157437e40b580ea 0xa6c0f181cf012a 0x2d40e54095814e 0x4fc20b81710dbe))) (q (q (w 0x254367801f028a 0xccc371409583c6 0x2040e740b58dbe 0x1ac2040c1e3012a) (w 0x21ac34a40958346 0x4fe27d81888263 0x13041bc8ad5097d 0x53612883c6828b)) (q (w 0xafa0c4c0710379 0x9441fc41c385ae 0xcd446a86d68393 0x73e1ae82be8397) (w 0x1f520e8c44700c9 0x79e20b82fd09e2 0x94e12a8253007d 0xeb2148c11104f5))))) (q (q (q (q (w 0x2e437042a98a82 0xab600a845f0372 0x1ac2157c22b0a25 0xd3c30942bd843e) (w 0xddc0a382af05c3 0x11c416b82bf06e6 0x72c0a342e78666 0xb5c4b7835d06e6)) (q (w 0x8a0e5c2e708e2 0x1fc1cd8115039e 0xb9c239847105ae 0x456173879f0396) (w 0x1b8415683730149 0x45454388f50372 0xb5c00a845f0486 0x4561a7836a814b))) (q (q (w 0x185a0e5c3730385 0x109a0e7c99b0696 0x16dc36342ad802a 0xab41af821905cf) (w 0x543b6824305ca 0x1cc17242ad8666 0x74437080a505d7 0xd741c280150392)) (q (w 0x744156828883a3 0xb5c00a8a87002a 0xab61d9832883a3 0x1cda177c3b300c9) (w 0x72218fc7050696 0x94c1e2432986ba 0xecc01184730606 0x1874395825b022e)))) (q (q (q (w 0x111c03b833f0696 0xdda197c1d10396 0x29415f86990462 0xccc0e8831f05ae) (w 0x1920e5c1cb065e 0x72c15f806586ba 0x70a0e5c44705ae 0x120a032c44700ca)) (q (w 0x11bc0e582fd088e 0xb0a0e1c06508ea 0x74419980a50392 0x1940e1835d06e6) (w 0xddc02e82af088e 0xe6c0e1835d06e6 0xccc22381cb00ca 0x4b405c804480cb))) (q (q (w 0x70e1a781d0808b 0x18ac13682430c1d 0x74419981150386 0x1160328373008a) (w 0xccc02284810749 0x245a022c37706e6 0xd740e8834b066a 0x64c32c41c3808a)) (q (w 0xb0c07680a507fe 0x17843dc857d00fe 0xd9419984ad0972 0x7441b980650842) (w 0x8c08b805d0072 0x1140e1835d05fa 0x70c08b81a68073 0xd7419987370dc6))))))) (q (q (q (q (q (q (w 0x114032837300fe 0xe411883a4808b 0xe61bb8373008a 0x3b42be83f306a5) (w 0x12b425c85e10f72 0x1fc01c84f10dc6 0x10841b2833306e6 0xb5c15f806503a2)) (q (w 0x1161bf820c8073 0xcd431582f70e89 0x1db403f86e3069e 0x1961868333002a) (w 0xe6c23f816b0789 0x18ac3a283b300ba 0x543b6834f066a 0x19422382fd0666))) (q (q (w 0x11439b405d8072 0x196199805d008b 0x1db4382834b0089 0x1160328333002a) (w 0x19603783ed0eb5 0x342052c1350815 0x764342416b82fe 0x5fc1ab862a82ff)) (q (w 0xd54037419380de 0x4061058100834f 0x70e03783430c55 0x3bc1088b0504cd) (w 0xb8a077c1830202 0x1340e288fd075e 0xfc0c781550412 0x89c3648867010e)))) (q (q (q (w 0xbf43a281010422 0x69c07787690386 0x15a4337807f0c56 0x194052849f0baa) (w 0x64c382806f0922 0x247424f404d82fe 0x199c03784910666 0x5fc096806f06aa)) (q (w 0x60c0cc846880cb 0x1b6448e87570842 0x199c03f806f0666 0x19603285d30a5e) (w 0x194052c1a70259 0xeac1eb406582fe 0x292077c4c1098a 0xd5409640a582fe))) (q (q (w 0x3b41a083da825b 0x17343fa831b0502 0x10841c0806f00ca 0x142a0aac07f0db2) (w 0x554462849f0802 0x124403280a50666 0x3b2026c04d00de 0x21ac0264065818e)) (q (w 0x29610581c0809b 0x31e260825707ad 0x1a4a0aac03702f1 0x8440aa417f80e6) (w 0x5fe026807f02fe 0x3d407b80c70989 0x1cc35240c7806e 0x127411180c6831f))))) (q (q (q (q (w 0xd2063c06f04c6 0xcb40e9820901c6 0x5fc0638b11010a 0x4b403f806f009a) (w 0x14bc032403580de 0x1244200849f0ba6 0x24c15c406580de 0x17343fa8065098a)) (q (w 0x12443528401093e 0xccc208807f0702 0xd4039806f04c6 0x5ac0784035809a) (w 0x31e03986ac80cb 0x1bfa01ac04d006a 0xed413c404d804a 0x13c401140e384a2))) (q (q (w 0xe541ea4023822e 0x124411b88c1073e 0x4b6172839305ca 0x130454a8383057d) (w 0x1c410581ac82d7 0x64e1c882be82ff 0x98c0bfc17f0389 0x28a41aa823c834f)) (q (w 0x188c0498759057e 0x1d6c01a894b00ea 0x23d40d64075838a 0x5fc115826300ea) (w 0x39c029407584c6 0xdf425f405383ae 0x21e04383c88127 0x1d603a8227034d)))) (q (q (q (w 0x1d603a89870db5 0x9cc13a818d0a81 0x5fe086803e81cf 0x3f408684410d2d) (w 0x24ac2a0418d82b2 0xe3401380d0834f 0x56408d80e6835b 0x46e07084c281cf)) (q (w 0x5ac1af821705cd 0x1a9420d82bf0982 0x4a0e0c4bf00ea 0x7042b2822d0326) (w 0x12fc13180750d4a 0xb4a009c759002a 0x13040b5835f0b6e 0x106c15f80750d4a))) (q (q (w 0x42401e4193897e 0x854360822d0c46 0xd3c03a86a50326 0x1a9400981930006) (w 0x11240a6401380ea 0x2b409784ba8327 0x188c1a383a08383 0x13dc3ac8359096e)) (q (w 0x8dc14e41c38026 0xd641aa81c2838b 0x4e00984f70eb2 0x1a9410b892d0d81) (w 0x5aa009c01300ea 0x1d40c7416b86fa 0x1302009c0130db6 0x11020c7c0e1047a)))))) (q (q (q (q (q (w 0x3d403240e981d2 0x8643604065833a 0xa942fc83d08387 0x3c403280a3019a) (w 0x1960ef819d01ea 0x1102051c19706d9 0x80a0e5c27504aa 0x68c0e141d18496)) (q (w 0x4c3ad80750d4a 0x3ec06b803e8387 0x92c13a40fb820e 0x1d6a083c111076a) (w 0x1a940e18013045e 0x97c3d741c380ea 0x145413c41d38032 0xe3c128810903be))) (q (q (w 0x826278803283b3 0x4c3ad82310385 0xa4a009c0750d4a 0xedc0e4407584a2) (w 0x12ac0fb884c8387 0x9140d380a2841b 0xdec4f641a783ba 0xce1c7803284ab)) (q (w 0x91a064c25d0191 0x6a414641f383e6 0x91e07a831d0353 0x95e13781c70d29) (w 0x95c0ffc4b703fd 0xe1c15f425d838e 0x6a635c81a884bf 0x95e12b822904b9)))) (q (q (q (w 0x19ba12ec0a70dc1 0x63c3b64267831e 0x95c03982e503e6 0x8f401741f384ba) (w 0x95c039802f8dc6 0x3402f809a84db 0x168c2a7813d066a 0x360c184090116)) (q (w 0x1ab204dc40907b9 0x9b412b818f038e 0x9b611e8594827b 0x26a13cc34b0e09) (w 0x4c2178123001a 0x96c0ce828e801b 0x2dc3568071001a 0x95c08586e30ed2))) (q (q (w 0x36009813d03e6 0x3204dc59504b5 0xccc13c400d831e 0xbf402e83d8827b) (w 0x3c202ec447027a 0x17412d819d0352 0x95c085800d088e 0x3612b826703e6)) (q (w 0x2e4314894b05d5 0x4cc12d405d84ba 0x974175805d01e3 0x49c075413d801a) (w 0x3ae009842b0812 0x3c20d4c1a30a35 0x1ac20f9c69505c2 0x1b8c10c82578092))))) (q (q (q (q (w 0x97e1bb825e84cf 0x4f4006826703e5 0x35c16341f3831e 0x6a407f810f007e) (w 0x2e41cc83b104be 0x68c34940d7861a 0x4cc0ff40ff8426 0x4f40f980d704b6)) (q (w 0xe64315410f801a 0x96c09986ac8353 0x96c136810f00e6 0x3409e81f301ae) (w 0x43e12e822901af 0x129403981db05c9 0x63c087876d073a 0x40412d410f84ba))) (q (q (w 0x4f61178695069e 0x35a0edc34f04b5 0x34309810f027a 0x43c0c786e2821f) (w 0x4040398004821f 0x8a40d480b904b6 0x35e087800d01ae 0x1cc17981330ca9)) (q (w 0x3406b86590c16 0x35e1188694801b 0xbbc1e982d907f1 0xcd436b823d0766) (w 0x26c087c2ed04ba 0x4f606b86e3047a 0x4f41cc834f0135 0x97406b86e3047a)))) (q (q (q (w 0x4f610f82568137 0xd3c1cc41f3801a 0x96a087c25d021e 0x9720ffc10f0c8a) (w 0x12c0184257817a 0x95c1d982ad0636 0x14f41c081ff0732 0x1b8c11e810f04b6)) (q (w 0xc6006809b03e6 0xc2025c79d04b5 0xcd4350409b85d6 0x96c006809b0446) (w 0xecc46a409b8062 0x8ac006409b8136 0x23d404d410f8062 0x7ce11581a88137))) (q (q (w 0x7cc00641ff8172 0xc412d80b90136 0x12410886c88137 0x34018859503e7) (w 0x7ca04dc10f0136 0xc4006809b047a 0x8f42dc400d821e 0x1a5410c80948063)) (q (w 0x26e1378694812b 0x43e03887d90379 0x252108c135079d 0x3443586950462) (w 0xcd4386402f805e 0x96c006825d012b 0x88c04081d28447 0x12412c41d3801a)))))))) (q (q (q (q (q (q (q (w 0x9844794223805e 0x63e0c7822284af 0x74e12e81d30435 0x63c11982ed0dc5) (w 0x144557421b805e 0x12f418582cf07aa 0x85c34a81d70436 0x24413086b1007e)) (q (w 0xecc17783f902de 0x8cc371833303a6 0xbe0c7802f001a 0x8f4371886b01ad) (w 0xbe006818f005e 0x10a028c1ef0311 0xaa041c1350106 0xcd4041418980e6))) (q (q (w 0x1b1a041c25b0e1a 0x10c0f2821300d6 0x1ae05c81a9026a 0x2e40c7c0730c1d) (w 0x50419a806a83a7 0x28f4035c25b0106 0xb2041c00d005e 0xa0c250803f03fe)) (q (w 0x1ac0e981d704ae 0x20c017825b001a 0x42c03888fe805b 0x2e411481a8807f) (w 0xbc041825b005a 0x1ae43580fe805b 0x1c60178073001a 0x1c60388229005d)))) (q (q (q (w 0x1c6038822b005d 0x1c4041c86b0d59 0x9b4017800d00e6 0x77c0c6400d805a) (w 0xbe0e18440805b 0xed4088825104ee 0x50c3b64071801a 0x784083811e81ff)) (q (w 0x2a41728071001a 0x340e6807105ca 0x341da89ec80e3 0x50611882e4820f) (w 0x320c6c2370625 0x41c3b68141039a 0xbc071407180e2 0x9d2017c11703be))) (q (q (w 0xed408b81df04a2 0x41e01d869281c7 0xed41db84410241 0x9441da81c9022e) (w 0x16040724121801a 0xedc31383c50856 0xed40b88441033e 0x44413b40e58812)) (q (w 0x3940e1c2310283 0x7343078251024e 0x484009800d076a 0xbc30540e580e2) (w 0x17bc2204121876a 0x39401781a883a7 0xbe00683b50242 0x2452072c2510019))))) (q (q (q (q (w 0x3940068117076a 0x16f40c9846881cb 0x10d41da817d1492 0x73430741218812) (w 0xbc00680e5045e 0xbc07181a8805f 0x59c003402f801a 0xb2c236846901a6)) (q (w 0x5c42208a130316 0x5042df854f0fea 0x160424285d50b9a 0x102409382cd0462) (w 0x9440e680050856 0x1c4009800d076a 0xed40a64005805e 0x9441db801c800f))) (q (q (w 0x11040e1401d876a 0x341da8251076e 0x1aa41cd800681a7 0x73400e854101a6) (w 0xed40e4800d000a 0xa1c0a04005801a 0xed41db844104a2 0x1400683b50392)) (q (w 0x1e1a18740800b 0xed406e822f0779 0x87435e401d801a 0xecc003801d0686) (w 0x14009800d0242 0x724038802f0116 0x1952003c00d076a 0x1c0e6801d845e)))) (q (q (q (w 0x1d12002c00d000a 0x1c401783b30686 0x341da81c9000a 0x1e2fc812e800b) (w 0xc400680750009 0x3840b480ce800b 0x4c54d83dc801b 0x29c09e828a805f)) (q (w 0x1c600286e30063 0x6dc222812905c9 0x35a03ac071000a 0xa2c371861311ea) (w 0x2a1a069c005014e 0x2b44af40d7815a 0x24407d8205035a 0x48c2d9409181ea))) (q (q (w 0x8ac0488234815b 0x4c1758073015a 0x4e40698075031e 0x31a048c0d300ea) (w 0x18ac03a80d30f3e 0x34c53680918122 0x1d4048860b0f3e 0xc6018800480eb)) (q (w 0x96c09980490469 0x8ac03a80310172 0x4cc1d840318062 0x1b8c03986ad0116) (w 0x1b8a03ac03100ea 0xc603a803103e6 0x97203ac34704b9 0x1f0409380c50296)))))) (q (q (q (q (q (w 0x1434a834704b6 0xc447a801304ba 0xe0c49e40918c26 0x1d9a056c4bf0982) (w 0xbaa063c37d0716 0xc340488005036e 0x34c1a3812881a7 0x5540c740d3800a)) (q (w 0x8dc10186b681bb 0x3040c180f30f1e 0x119a060c0050026 0xbac06082970716) (w 0x96c048800501ba 0x82060c03101a6 0x34c12d80c10f3e 0x1cc04840c18062))) (q (q (w 0x5e430740d385ca 0x3da06ec1b7016e 0x12f43078ad501ea 0x37414b838b069a) (w 0x1406981b7006e 0x4c06080910062 0x34e04880c1044e 0x18a206ec45f083d)) (q (w 0x30406e837d008e 0x11e01880d3036a 0xdc16283b904b5 0x31c26084bf0706) (w 0x11e01880d3008e 0x96c10587930041 0x34c0028047068e 0x24406082270062)))) (q (q (q (w 0x4cc02484b28063 0x1cc17280b904b6 0x1b1a023c03104ba 0x4cc34a40918092) (w 0xc41aa80468173 0xb542604031800a 0x1cc2b94047897e 0x30601886590c16)) (q (w 0x19544a583550cd9 0x196400280c100e6 0xd2c36740318062 0x1a5411881a28183) (w 0x21ac37186951302 0x8644f740c78062 0xc4115806a81a7 0x1cc04180c700e6))) (q (q (w 0xc2035c031018e 0x972041c6130422 0xd5400280830676 0xb4a041c25d000a) (w 0x12063c6950092 0x1cc1de40dd88ee 0x5ac02180dd10d6 0x20c0358031026a)) (q (w 0x21ac02486b680d7 0x126041803100d6 0xaa035c257165d 0x12403880510442) (w 0x2c740de40518062 0x144c03986ad0416 0x4d403880510452 0x972028c0490062))))) (q (q (q (q (w 0x1c6018886b05d6 0x1c4002834704b5 0x162041c05102aa 0xef202cc1b70716) (w 0x4d402c850b016e 0x4c02880490062 0x21ac03880050106 0x14041823b0062)) (q (w 0x854048405180e2 0x89c024405985ca 0x204412d407180a2 0x1c406380508107) (w 0x7c42d80c28123 0xc409a80910fb2 0x1ac018409180e2 0xc406181d7141a))) (q (q (w 0x144048822d0d2a 0x1582028c0710092 0xd1c041406b885e 0x184c12e806b0d2a) (w 0x144076825d06aa 0x12401880050026 0xd4412e403180e2 0x1403880310d9e)) (q (w 0x12607a88fe8063 0x652028c0990061 0x76401840718bde 0x2461c482748107) (w 0x1aa412881df084a 0x20e01881090106 0x77c12a80910151 0x24608482e504a2)))) (q (q (q (w 0x1ac32a812308c5 0x20c21780910153 0x20e02880310026 0x24612a80330ecd) (w 0x30e3368a1d0cdd 0xe240a6844912b1 0x30c0be82550eda 0x24617280910466)) (q (w 0x20c11680330d51 0x10bc05440338062 0x4c04180910066 0xc2019c0510062) (w 0xce0198051839a 0xb12041c94b0cd9 0x24625f84c10706 0x9dc1fc80df02fd))) (q (q (w 0x2a61c7824b0192 0xcc02c83550041 0x2ac2db40c7800a 0x8b43b480a9032a) (w 0x1ac11782150d92 0x4c02c80c7077a 0x94a019c0330062 0x1440194059821a)) (q (w 0x9cc02c827a8067 0x1ae407866e80b3 0x3b2054c3550c55 0x7e433640338066) (w 0x77c01840c783ea 0x37600a83fc8193 0x37e313834f0e65 0x1da2071c0fd02fd))))))) (q (q (q (q (w 0x1db2072c76d002a 0x1302079c37b0712 0xcc018814313e6 0xcc01880f301fe) (w 0xe24019824c81ef 0x1413e80fb8062 0x424128836881ff 0x1cda090c0310066)) (q (w 0x1407b80ff068e 0x141a4802081ef 0x130419489cc81ff 0x3fc39a80930836) (w 0x3ec01980310712 0x24e00280fb04fa 0x3cc3b681650aed 0x1207dc6ad068e))) (q (q (w 0x1cdc07d862b0692 0xc400280f70126 0xe2425740938066 0x1db207bc0330062) (w 0x3dc01880f313da 0x48405440f38126 0x3cc04980f7000a 0x1ab40e8803a8153)) (q (w 0x4c04980f70152 0x203c04140938062 0x24e02880928153 0x3ce02c81090395) (w 0x31c30581f70c51 0x1640cb860a818f 0x7c20e405981e6 0x19b431483450e06)))) (q (q (w 0x14063805906f6 0x141a380330062 0x94c01288ce803f 0x12413881ad060a) (w 0x3de0cb810901ea 0xc406481dd0c15 0xc14012811281f7 0x3d40248253035a)) (w 0x42432a869f0886 0x93 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842008532686258180),(1,139093858492461),(2,1032288),(3,67405731848665510044860444),(4,1612353544764841991),(6,633901772346888618207842402332),(7,89464680084040120937881605),(8,16711630906),(9,100),(10,2040049),(11,720660612707876892),(12,783719254163882080),(14,810740300292399144),(15,567500284977446936),(16,16979787800),(17,8892330557007442681952),(18,79724055724060),(19,112709404557340),(20,112159850864669),(21,810740851927425076),(22,1153027617746944028),(23,1603413420014403620),(24,1572990),(25,1032237),(26,8523841601),(27,139103053717532),(28,132507057758304),(29,102261359812637),(30,1153027620029595801),(31,60755311652698692699029532),(32,106113073053720),(33,16643981352),(34,132505983221856),(35,1153060604102377500),(36,2676352152386832857107539059069519794199134236),(37,864792295672848468),(38,869297541882413084),(40,1482878),(41,127555496910892),(43,905324691513876524),(44,633883637573880403476135247896),(46,105563317796949),(47,1134990127547465752),(49,11363649242107258019859),(50,64382421175448957329604636),(52,11363649242107861999621),(53,1135013221117165608),(55,8523808833),(56,132504104607897),(57,532533),(58,105559626522688),(59,13422764057),(60,8892199942721368752172),(61,116558434312221),(63,14228119617),(64,7859177759447725547584),(65,99517077585960),(67,8892299027960955215968),(68,14020088513050138386517),(70,1603340847951945795),(71,131949784858677),(72,1153060609001979932),(73,1032316),(74,92919001194581),(75,65974590341148),(76,12953395353),(77,105565196886080),(78,9445872496855968120928),(79,9187347836354373328920),(81,869299193029853228),(82,117110136447004),(83,16711680064),(84,106115019767848),(85,102815008776220),(86,1153060600344313884),(87,120409476784287),(88,121510733455388),(90,864759305693036608),(91,544997684097228845),(92,959372278041575452),(93,88521089064988),(94,963875881494249497),(95,85222151528476),(96,900825486711234624),(97,869287095381721128),(98,974901),(99,869296440961466392),(100,12416393342),(101,1135043453592756277),(102,990879889287708700),(103,990879889287643164),(104,990879888884989980),(105,5608373177501136158744),(106,116558500888628),(107,9150503897698661236764),(109,106115020038172),(110,75261277515190753479270429),(111,1080980469003001968),(112,139103052759068),(113,106114550341660),(114,138546787582064),(115,1153027619827744812),(116,7121298999197303144476),(117,563016481458528297),(118,102),(119,76473708666583334899163180),(120,105565263659036),(121,77378373727295171599892508),(122,117108257234972),(123,39881160504693525980462188558591295516),(124,17181941973),(125,101713281613848),(126,106113677910044),(128,117110135848988),(129,1153032018478702688),(130,1085473625820561504),(131,837768493515882525),(132,106113677860892),(133,88520954478620),(134,106113677795356),(135,815235649488879644),(136,106113677393948),(138,864774699862663253),(139,106113677860960),(140,139101174308960),(141,1153060608666239004),(142,141304224686133),(143,102262634881069),(146,106113140965520),(148,12147687448),(150,2854823454171316408881544481695123265045659700),(152,105564458188852),(153,14295670812),(156,117110136086593),(157,16711581748),(159,107603733083676913630486564),(160,9445602264932789518364),(161,1153058406756876316),(162,9445872508950461972532),(163,140751716917332),(164,8892235968219517755436),(167,13134626772667739807789),(168,14093884494345342296155),(169,13577312605488242073637),(170,139102516355100),(171,15839133740),(172,1153027619828269100),(173,8892199922377115213877),(174,15838838828),(175,129754184384556),(176,13208400238713585934383),(177,139104932274261),(182,95668316930076),(185,66498742336049359281422377),(189,16711688288),(192,12952993850),(195,9335119974266762002472),(196,98967389151297),(198,12953493567),(200,13134545706773861965860),(203,106114751733804),(204,8523751535),(205,3980855901653232607363856777873601708385705990),(206,121510329843740),(207,132504104607788),(208,132503030603820),(209,12549718044),(211,869297543761887276),(212,83571205996568),(213,8053981251),(214,7859236301294742634524),(217,107602515472418330764410901),(220,83570937692184),(224,66499000622006432549928988),(226,1720480069539733563),(227,12147957788),(231,954873082366861397),(232,12953542782),(233,106114751602732),(237,116561118437401),(243,8892402610753190043744),(246,16711688373),(248,8892321545959897243744),(253,1153060609002741880),(254,1612358493171130438),(256,5050896935448057525483227922989101),(260,132504104411232),(262,1121506821087240288),(263,139102919336032),(282,138550948823105),(284,131955623329844),(287,16711024680),(288,275402994914372475811291018227745180889815756388499462),(289,132504104640608),(291,5192893612132542474410899257688092),(293,106115691405438),(294,140750441619500),(296,12953575550),(301,14228652116),(302,12885884992),(306,92367030714408),(308,16711688345),(309,106114146795560),(318,116558434082913),(322,9445818439365110792236),(324,136352327786616),(328,9445602261634254635036),(330,179226167279687),(332,9298239998570445873264),(335,136903425654868),(336,1841997538375368710),(337,1769972933713297474),(339,121504357154844),(340,8892199939422833868844),(341,1139540462862344288),(344,869297542688145452),(345,107603732984608717213073509),(346,19345137664821423367127046),(347,15237839337042702377063),(350,864793391425650717),(352,995412624026632257),(356,1157562007659970644),(360,118210453528729),(361,12482682909),(365,140750441750688),(366,864790092890767405),(367,19948973259214048160956420),(369,14631264300),(370,12080578612),(372,9445818439364909465644),(380,1085497816954896428),(381,544992186539212836),(383,911158025127214137753154674725),(384,72845197015620544632070284),(385,132505178087520),(388,14093884498194169970750),(391,69789662390041171419368516780869615712),(392,107598235323379625314517013),(395,13134590746619499847716),(396,106115422691372),(400,38387564191842028233334829),(401,139103052759124),(403,131955623895152),(405,7121240411162475331612),(409,16980516960),(428,141304224292960),(433,869293694397087784),(437,105563317854232),(439,756636626188566556),(441,121510733455456),(442,4686022500404802936894),(447,121510330736736),(448,139103053717600),(455,141303418986622),(459,1157564209166483480),(466,140751716122676),(468,837768495126446109),(470,8892199939421894344748),(478,12080840756),(479,1135009922514690092),(480,2576168112700828914875934930903133),(481,943348697831747054072993980513),(486,9335169524311379607596),(487,864775246866546728),(488,999920077515260000),(491,9482743478548578689121),(498,107598382910851808959569961),(501,102262970974261),(503,38387564200851425773183014),(506,626470199855302324430798299161),(509,111225861386506744732852297),(513,117110941851801),(515,1135012122008191096),(517,138550612820008),(518,139104395731097),(521,38388007003783337366839358),(522,477895938183556624260329283628),(524,72542670417296063407235116),(526,869295894494773292),(527,140754468864045),(532,986394433346838648),(536,117110941851676),(537,9482761497348356440191),(540,9482761497348355907681),(541,435803255473469442647319289900),(542,869297543158374444),(543,8389591093),(544,106114751643692),(545,7121298989300558536748),(549,633898146602478984690291040352),(555,1080980467190964308),(561,544994935452770340),(574,864783491727204389),(580,596745435509870818425693446188),(583,1878068122742308914),(586,9445872492998885212188),(588,842272644174020636),(593,7584161893),(597,141303955857504),(599,140754468642860),(615,139104394584108),(616,842265492248133660),(632,141303418986592),(633,77380144857966262831267884),(641,138550545178669),(643,9482747960153409650752),(645,16107044904),(646,16980353120),(648,25390246441303524050518020),(653,66498742336049359281397801),(661,572019281861386281),(663,3481969),(664,544994935318159405),(671,132504104542304),(677,38387564223370526038818852),(679,3547433),(683,12953493657),(684,3547445),(691,14056927950304977428516),(693,1693419988264558693),(699,102262634881053),(700,1693419987928916021),(702,206716709838952),(703,14093884498192558989374),(706,139104932823233),(719,3449189),(722,9335119974268372779052),(725,13208440776058035019814),(726,33249445000048515221987369),(738,1860056470595788853),(743,131954348261434),(766,13134644792564009181220),(769,833265441161150488),(781,105561170247744),(784,139102516314208),(804,37783433377473436244582436),(814,8892199942722040438944),(817,532374366486834592351400026213),(820,314474553374970576763074813981),(828,38387564200851426981093421),(830,9298023770805032714268),(845,1135006072344895512),(860,9445818454209255964768),(867,12483231802),(873,89464975254480891217780761),(878,131948912050234),(890,9482743452705223475296),(891,106115691405456),(902,11342651478),(903,4685981958111746170921),(908,12953575568),(918,139102516682848),(959,4686036011203349512284),(962,138551350435869),(969,12147957908),(970,3383655),(971,2941285),(975,14295670937),(985,17181941869),(988,3449209),(990,3383679),(991,107599010140683813456879657),(996,14295400517),(1014,797230050293841964),(1016,136902688047273),(1018,3416421),(1031,12953493673),(1032,117110136447129),(1054,13134590746619634556964),(1065,14093884496543493054526),(1075,1532079),(1077,1482921),(1082,111225861386506744800010320),(1087,1116991671687782437),(1092,13134644792563942072356),(1105,14430027929),(1106,1135017065582436377),(1111,13208440776058035019846),(1113,1228863),(1115,16980344941),(1120,14093884498194169839678),(1122,1693419988264460329),(1130,14899929241),(1134,869299742717722664),(1146,1482905),(1154,1080966173539827765),(1158,837753101963665432),(1160,106115624067225),(1161,1693423287000768553),(1164,1117009263874285593),(1165,13134550210373489074181),(1171,124829523547186387865100389),(1173,12550865071),(1174,1581243),(1176,34897455101275552323147618288940118525485949198342),(1189,2039989),(1195,14093884491596093177915),(1202,13134568225872584024105),(1204,38387564200851425169113133),(1207,119860459208768),(1208,140754200363201),(1213,120960574455877),(1216,138551351525429),(1219,1581237),(1223,14093884494344469569567),(1227,1135023666812846133),(1228,14093884496544566927454),(1231,119860459012136),(1245,9335119974267567374380),(1251,105565196886075),(1252,89464348029139843910148101),(1255,16913006645),(1258,954862085438341179),(1264,14093884496544365551703),(1268,1157562001754292288),(1270,17181909185),(1271,684579032150540312),(1300,140754468692181),(1326,12953542840),(1334,1135006073418686504),(1336,13134590743870720876589),(1338,12953542825),(1347,136354073247864),(1371,1135043461646319725),(1376,314470926117851349310339678249),(1377,16711688379),(1416,963869284424753204),(1428,9150539924846278541409),(1433,13208400242012188368963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2295837 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x198435d824b0885 0x3fc07b836e81ff 0x12602482190212 0x12430781d11219) (w 0x7c07d8059071e 0x24c0198031000a 0x126118860e803f 0xc402cc23106c5)) (q (w 0x24c00f80490126 0xcc10c8096803f 0x3de04982310126 0x8c406940fb85ca) (w 0x24c01980c90c1e 0x42421e86c48193 0x1fd42fe80f3071e 0x31424f82190b9a))) (q (q (w 0x1842069c1270812 0x8c410c80d303a2 0x9c4488844081a7 0x1a4a079c10904a2) (w 0x183c079821f125a 0x7c07d80c901a6 0x24c01980310026 0xc60f08042803f)) (q (w 0x3da019c0bb040d 0xef4002801f06aa 0x16028801f0116 0x1cd200fc4fb0121) (w 0x7c3b34051853e 0x14037861b01ca 0x186c4f489ec803f 0x7e00f800500de)))) (q (q (q (w 0x1d9c39a84fb03f5 0xb94117801e8117 0x1eca00fc2e5045a 0xd43718463023a) (w 0x1972048c0050026 0x1b24122892b01c6 0xc33781dd0a06 0x142c0958091068e)) (q (w 0x19ba001c01f0026 0xccc37180938a7e 0x142c00280350006 0x47425f400381da) (w 0x108401a86df0dc6 0x23142e687f512ca 0x2ee00980050922 0x1b24122807104e1))) (q (q (w 0x173c0ef8109081a 0x1b7a038c2150176 0x24600280350122 0x2ee204812b027d) (w 0x153c0a789c90a21 0x10242e587950012 0x17343fa8965086e 0x1b4c2ea855900c6)) (q (w 0x153c1a380bb0c56 0x17343fa89650baa 0x1417d8491118a 0x189a05dc0130256) (w 0x24405d80c986aa 0x3b4009812b00e2 0xd2c123873680e3 0x11427881f10e0a))))) (q (q (q (q (w 0x1c02048c10b0666 0xd6400f834b0206 0x2ec39687328177 0x1c405a80910ed2) (w 0x1401a801f0006 0x2ee1a781a88123 0x13c435c83570e09 0x6a40888333008a)) (q (w 0x1da439680de808b 0x1c405a8091008a 0x1400f80350006 0xd1c34f4003845e) (w 0x1a5419984fb028a 0x1400f80350d5a 0x1c600180458d52 0xf7a048c2290d29))) (q (q (w 0x17341b287f512f6 0x48c20488c50efe 0xd1c34f80f506c6 0x1400984350922) (w 0x7c00180710122 0x183c1aa801e81a7 0x1a5200fc00301a6 0x1aa41de82290412)) (q (w 0xe00f80710006 0xc1198045045a 0x186c00fc9870007 0x1bda022c00500de) (w 0x1c613d8273021a 0x112069c3550089 0x3c400140df868e 0x3c600f80df01c7)))) (q (q (q (w 0x1412d879f06d5 0x1cda079c00301be 0xc06f840d0806 0x18ac27d80f881ef) (w 0x37c07980f70c3a 0x34e078823301a6 0x1b7c0018403064d 0x3240698005006a)) (q (w 0x1b7a022c04501a6 0x34c0228229003e 0x1161218002803f 0xd405a80c9803e) (w 0x1da2069c01f000a 0x2d406983270e5a 0x7c0018005006a 0x7c119803e81a7))) (q (q (w 0xfe00181ef01a6 0x14186807f0181 0xc0f7803f0096 0xfe00a80050512) (w 0xfc114847d08c5 0x541448013086a 0xdac07680d3000a 0xa2201fc0c9000a)) (q (w 0xfc0028015069e 0xfe069823301c6 0x13c40f481a50521 0x7c022803e8097) (w 0x4440ce86b8807f 0x404193404589e2 0x8cc00f8003007e 0x26412e400381a6)))))) (q (q (q (q (q (w 0x12c41d38998803f 0x15d42bd82a30542 0xcc41648070807f 0x278425a86c70086) (w 0x2ccc0a8803f052a 0x1e543de88af0012 0xbc42cd817102ea 0x113c41e896905ea)) (q (w 0x1bc12e842f0cf2 0x4ac06280050006 0x1c3c063801305ca 0xc037825d0026) (w 0x4c25180ed000a 0xd24060c0030536 0xb241008970818f 0x4c0608919018e))) (q (q (w 0x14001806f04ba 0x31e1cb862a8183 0x1bc12e89870181 0x14ac02140c1800a) (w 0x32600980050006 0xc419e80c700e1 0xa544f084b50d8e 0x22bc5998151007e)) (q (w 0x166c3ca87bd0012 0xbd4178817102ea 0x113c1f8896914e2 0xa6c00980ed0cf2) (w 0x9a417280c50006 0x14037825d0192 0x1400180130a56 0x1bc12e80c10862)))) (q (q (q (w 0xd6420f4031800a 0x1bc12e800308be 0xc43b68071800a 0x1bc0bd825c8183) (w 0xc601880c1000a 0x2222060c22f05c9 0x7b406040c782a6 0x14018806f04ba)) (q (w 0x16ec06340318192 0xfc4002844f0b36 0x3b2060c0130006 0x252c17240c792d2) (w 0xc60648031045a 0x14001870f0025 0x13c00640d381da 0x9d413d871900b6))) (q (q (w 0x45c1ac81df007a 0xf64c382e4801b 0x3240fb84ab0949 0x13e002806f04ba) (w 0xc8432d8a75023d 0x1bc12e80030026 0xc61728031000a 0xc4038804f0cdd)) (q (w 0x972018c2e5045e 0xc4041806f101e 0x31c0094031800a 0x14001803102fa) (w 0x1bc12e898705ca 0x2dc0014031800a 0x1a52027c0130062 0xc4009842f0a62))))) (q (q (q (q (w 0x16e00280350006 0x195404c83550c1d 0x14ac02d8031009e 0x46400180050026) (w 0x1401a86950d5a 0x4c295804f0caa 0x1882027c0050006 0xa540fe405b8102)) (q (w 0x20e435865880e3 0x261c0278005006a 0x292027c0d3009e 0x2441a3825b0466) (w 0x2460278031045e 0x29602782290cb1 0xb72015c02b0d29 0x96a05bc04f0452))) (q (q (w 0x20440528031012a 0xc204ac0b7014a 0xc6002836b03b6 0xc402782330201) (w 0x29404880b7012a 0x87453a86928063 0x13c00e804f045e 0xadc060401d8062)) (q (w 0x14001804f095a 0xc2048c0ed03d2 0x297432b409583aa 0xc40488095043a) (w 0x14295801d009e 0x1c0a001c0130006 0xbd401f401d8a0e 0x54443a829505e2)))) (q (q (q (w 0x22bc599800902c2 0x167c3ca87bd0b7e 0x113c41e854b0b36 0x7a004c013000a) (w 0x198200fc00500fe 0x7c336866f02c6 0xfe1e180ec8063 0x994330842b0112)) (q (w 0x4c01884ad003e 0x13dc0a1401f800a 0x15da027c0030063 0x252c02782e514ea) (w 0x13e002807f04ba 0x13c39b83490c55 0x9740618043003e 0x27a027c00500fe))) (q (q (w 0x29744cb40918692 0xb9404881f7096e 0x1fc12e80431296 0x246027801f000a) (w 0x24433083490c15 0x2d200fc347003e 0xccc00280350126 0x14fc28540918a16)) (q (w 0x25611a86948127 0xa24002807706d5 0x27e049823f000a 0x26c03983bf0129) (w 0x21e04380030666 0x27c04380bd06d5 0x24c11f80050512 0xef2043c50b0122))))))) (q (q (q (q (q (q (w 0xc043807300a6 0x14e285809f082e 0x624386833f0d9d 0x8fc00280930512) (w 0x78c0a480531022 0x14e02980030a16 0x8c410c88dd0281 0x24402989870caa)) (q (w 0x142c2788003033e 0xc11584d0810f 0x21c32c82130cae 0x1a82029c0530122) (w 0x172c256833f124e 0x4c00284910ad6 0x15420e40878d32 0x28c38c800707a2))) (q (q (w 0x8c4001811103ba 0x10ac200877f06ca 0x1e02980050026 0x113c20982411331) (w 0x100421584ad0006 0x14bc2e587bd0f2a 0x14248856b0ba6 0x69c00340558026)) (q (w 0x15407640918006 0x244049c5fb00ab 0x2464358053077a 0x25612e817b0085) (w 0x26ec26140918122 0x1ab41ac83811452 0x1de03b81a8813f 0x1da052c003034d)))) (q (q (q (w 0x3b2048c0950122 0x1bc039886b010e 0x14c0028091006a 0x1b8a048c099010f) (w 0x16e002803500b6 0x20400c892b1301 0x16c25b822503c6 0x21c04888110056)) (q (w 0x71408882708033 0x29416986c903ba 0x15e42e587bd0e5a 0xc0cb880f013e) (w 0xae0298013000a 0x2944c380070779 0x1cb43b640078056 0x83400380428057))) (q (q (w 0xacc2d240078032 0x17343fa84c50842 0x4c20080030af2 0xd4371838100a6) (w 0xd40988007000a 0xc3a02dc005000e 0x12442be87b90332 0x10cc009842b0802)) (q (w 0x1274002845f096e 0x21e11582bc8103 0x21c08089c70d25 0x14c040805a8123) (w 0x1bc12e4053800e 0x14003805300b7 0xc0f18056800f 0x130a003c019000e))))) (q (q (q (q (w 0xd641c08a29030e 0x14e00181a28033 0x19bc10c823106dd 0x9ac00380030032) (w 0x4e45364019800e 0x6432c8035096e 0xad2003c005000e 0x118426584c901b2)) (q (w 0x144400789c902ee 0x122c18b83e1085a 0x85c39681bb0c0e 0x1244131830d00ce) (w 0x172c3de81270812 0x18c2e687f50a9e 0x1448985d50ab2 0x3e14d8013000e))) (q (q (w 0x1b240d781b30375 0x3c396819d0346 0x17342ac87f500ee 0xc00289130baa) (w 0x4c00381270812 0x219c03c400f8352 0x4c01d8019848a 0x3c001872d0ed2)) (q (w 0x1dc3968769008a 0x3ac003400f801e 0x13c41ab870080af 0x1ad2033c2450282) (w 0xc195806706ae 0x13c4122814080cf 0xcac03386270c22 0x8c410c800300ae)))) (q (q (q (w 0x1140474067801e 0x3c02b823100ce 0xc4c3809e801f 0xbfc2d54045801e) (w 0x1024002844f08c6 0x14bc07680578026 0x19e2e585d30f2a 0x1024037c42b0afa)) (q (w 0x1402280070026 0x1e610f810680ef 0x1aa403c80030031 0x11400789870026) (w 0x4b413b401980ee 0x404354819f09e2 0xc002819d0222 0x3c02280770032))) (q (q (w 0x3e00380130812 0x66007817b0055 0x1ef42df800b1261 0x113c2cd859f0b5a) (w 0x3c10c81808017 0x12ac37a40198032 0x3c00c803c8057 0x66158803a801f)) (q (w 0x1e7c04f40458006 0xc158800e80ef 0x3c00c807680f3 0xb8a00cc0030026) (w 0x1e41d440778576 0x3c3cf80190462 0x1e637b82848033 0x6408b81a300c9)))))) (q (q (q (q (q (w 0x15a007c003001e 0x14bc26280ed0842 0x244c2e585d30f2a 0x1b8c1c080b5000e) (w 0x660078005006a 0x10ac00280671225 0x15e00980070032 0x55c0ae81a10051)) (q (w 0xc6c14083db0842 0x21c001801300ee 0x1fd402b84090dbe 0x124400988c50b9a) (w 0x1c0078019000a 0x25ba003c0190456 0x1c1b9837f0582 0x4cc003c019001e))) (q (q (w 0xa600780190136 0xa403980530121 0x16c00780070032 0x96a003c005001e) (w 0x3e0028007022a 0x4a00cc1150009 0x3a014c0050cd2 0xcd4038405391ea)) (q (w 0x6c448d80010af6 0x1e542ac87f50376 0x244c2e585d50b9a 0x8c4093834b016a) (w 0x1024029869500da 0x17ec366825b0026 0x6002800700fe 0x1fc12d8335079d)))) (q (q (q (w 0x3c0008005000e 0x3e1ac81588003 0x45c04c81df0cde 0x402c80030002) (w 0x4c022800080a7 0x15e1ac824c808b 0x400180450d5a 0xc2422484f2808b)) (q (w 0x1e411b82490606 0x1aa434984f1050a 0x10843de8231043e 0xa42be877f0b96) (w 0x1400084910006 0x14c204804506e2 0x11600081170026 0x11602285570001))) (q (q (w 0x100401440538176 0x12402940598026 0x102c024c34f008a 0xaac407818680cb) (w 0x5bc0f3406d841e 0x1c628581050552 0x124032850d00d9 0x142a032c0010006)) (q (w 0x1140e740778486 0x1640384081800e 0x1fc1a7860b0c06 0x1240228005000e) (w 0x20403280010006 0x1661218326808b 0x4c02284090051 0x1c024805900a6))))) (q (q (q (q (w 0x46433040298002 0x11600080070052 0x198410f81a70d75 0x11439b80010006) (w 0x2312022c029000e 0x4c022849100ce 0x1cdc27884570e66 0x1c000814706b2)) (q (w 0xaaa024c0050052 0x10241ee84210646 0x17343fa8001024e 0x1cdc19987331226) (w 0x12434f80050462 0x4c0228029000e 0x1ac070806c8003 0x152014c0030002))) (q (q (w 0x1fc014834f0be2 0x1fc0878005000e 0x1dc0008005000e 0x14003807f0106) (w 0xaac0e089ba8053 0x1b22022c1110d5a 0x46405181a7038a 0x1ef400081110006)) (q (w 0x4c200857d0b96 0xd640234049800a 0x11e00080490cde 0xccc27882db0cdd) (w 0x408880470a16 0x10540e28692808f 0xc01480a3034e 0x11c00280010222)))) (q (q (q (w 0x33c013899e8093 0x110432b80ab015e 0x12432a843b0432 0x172c3bf87bd06ca) (w 0x1fc200857d0856 0xc0148013000e 0x1402380010222 0x122429f86548093)) (q (w 0xc01480490a16 0x11e02380010222 0x68c18385c50d61 0x172c1a781a90e1a) (w 0xa434a86590afa 0x1fc00980b50802 0x40238005000e 0x11c04940498006))) (q (q (w 0x14024800700fe 0x86443386b080a7 0x14c3f6843b02da 0x1a5432c80010006) (w 0xa4003807f008e 0x5ca014c0050092 0x40888007054e 0x2ac06740478052)) (q (w 0x754138804d0882 0x44412282a7008a 0x1160008003008e 0xb2023c5570d59) (w 0xc023804986b2 0x123a022c0450002 0x12d40d781bb0622 0x10242ac84910d92)))))))) (q (q (q (q (q (q (q (w 0x175402287f5024e 0xa400989130b9a 0x6a40018049000a 0x6a421e8001069e) (w 0x40888003069e 0x11e278802c808b 0x11400080030ed2 0xc02b40458176)) (q (w 0x1bc022c0450176 0x4c0148409000a 0x8dc22583088093 0xe40cf84f10282) (w 0x1244003851b0532 0x12dc00081110006 0x10242be85cb0f7a 0x11400280130052))) (q (q (w 0xeb419340398092 0x11c354405383d6 0x444024803900a6 0xe600180070002) (w 0xc01c84891209 0x12402280010222 0xc27882e88073 0x189a023c0010222)) (q (w 0xe40248047069e 0x23041cf8022808f 0xa1403c82370606 0x444001849109e2) (w 0x10ea011c0050002 0x11c01182390832 0x172c3de80490072 0x1fc00180450afa)))) (q (q (q (w 0xa42048005000e 0x8e00081110026 0xc540dd40198032 0x15643fa88b707ca) (w 0x102448985d50b9a 0x6bc0098127000a 0x68c35881c70d2a 0x2d437180e10006)) (q (w 0xa4002800700fe 0xa600080190046 0x1a5400081c70031 0x8c002800700fe) (w 0xa425b8023139e 0x6408c825a8033 0x1543994023800e 0x17fc002807f0096))) (q (q (w 0x8c39b825b0002 0x275400380190cc2 0x198401187370d76 0x96a011c0070032) (w 0x19840118003034e 0x146a011c019000e 0xa612d811101c2 0xe943bf84f108ad)) (q (w 0x1cdc28d821906ca 0x44400286bb0052 0x4003801904b6 0x68c00980230812) (w 0x96a011c0010006 0x40038019001a 0x36c34f400d8046 0x96c00687370432))))) (q (q (q (q (w 0x8c00080070032 0x415886ba8003 0x6412d80030046 0x8641724001800e) (w 0x75403d81bc801b 0x14003807f04ba 0xec17240198002 0x6600980010032)) (q (w 0x8e25581e101cd 0x412e892d0031 0x66002800700fe 0xf3404e83370e85) (w 0x4443b683590236 0x14003807f04ba 0x50a014c0030002 0x6a401480398956))) (q (q (w 0x1fc000825d0032 0xa60018005000e 0x344066802701ad 0x140c68956804f) (w 0x1d9c36380ed0f7a 0x1fc000825d0486 0xfba022c005000e 0x5c409b8271046e)) (q (w 0x14227888908d2 0x16ec0768013080a 0x1d9c55b80450b36 0x974088824303aa) (w 0x12dc002800700fe 0x6400680010d8e 0x436380430052 0x9c24c807c801b)))) (q (q (q (w 0x64088800306ca 0x1fc000825d001a 0x4a022c005000e 0x11e00284ad0c92) (w 0x11c01582850ecd 0x914022849910fe 0x4440018043001a 0x1fc000825d0032)) (q (w 0xe40148005000e 0x412e80030032 0x36002800700fe 0x1b1c0ef800f0195) (w 0x1c03f825d022e 0x3447a82e5000a 0x97415880010006 0x34002800700fe))) (q (q (w 0x9740bd80010006 0x14003807f0002 0x1fc011825c801b 0x439a80050006) (w 0xb2000c007001a 0xb94118815b0872 0x1425b800311ea 0xb4408340078002)) (q (w 0xd1c000400d8d42 0x2003c007001f 0x1d200cc30d003e 0x14186807f000e) (w 0x10fc01e40078002 0xd541b5400f801e 0x1c007805d003f 0xfaa003c0050002)))))) (q (q (q (q (q (w 0x252c09d849d087a 0x1fc00380a70006 0x29c0848005061a 0x1c002830d00fe) (w 0x10ac2b38088801f 0x12b4118800f0372 0x49c24e8001000a 0x64003894b0276)) (q (w 0x1e00083490026 0x9740ef8b290001 0x18a4002830d00fe 0x6600181d2801f) (w 0x3e00783490001 0x1c000833100bd 0x28400d81248047 0x18ac08481e10046))) (q (q (w 0xc0a184f7000e 0xc3403f825d001e 0xadc2cd401b800a 0x49c00d801d0322) (w 0x4c027894b0276 0x1b1c25a81e10002 0x1c3158109087a 0x974007814309ee)) (q (w 0x14001830d00fe 0x6e000834901da 0x1fc12e8ac30aed 0x4ec00d830d000a) (w 0x6e200dc00f1296 0x27a405680dd07ea 0x252c09d801b0ed2 0x1fc001800f002a)))) (q (q (q (w 0x1e0038005061a 0x3e00981bf020d 0x1e0008347000d 0xc39a82c90929) (w 0x2ca00dc4b7000e 0x9406880170162 0x67c1388719049e 0x265c17240178872)) (q (w 0x1be200ec0070252 0x1c64012830106a2 0x127421c819f04e2 0x140038001003a) (w 0x42421e802d03be 0x3d400b401d8006 0x77c21e801d04d2 0x4002802d0212))) (q (q (w 0x1a6c4f740178006 0x5e0018017130e 0xdd411b801904e1 0x1ccc00d86bb096a) (w 0x77c18c840d02aa 0x1400180070212 0x5e07680170042 0x110437b803302bd)) (q (w 0x2a1a00cc0fd021a 0x7601381ad0162 0x8602680e902bd 0x5c011c3550001) (w 0xfc422783c0804b 0x31400284ad01da 0x10ac00080a90276 0x4c0128043047e))))) (q (q (q (q (w 0x9c01f84b8804f 0x94021823f0856 0x400284ad0026 0x81c05f815e804f) (w 0x643b3801d033e 0x1d9c21482f9048a 0x1b7200cc003130e 0x8643638019002a)) (q (w 0x944c382e504c6 0x1efc10c800a8033 0x261c17280190856 0x125c256802504c6) (w 0x9c07683f7000a 0x8640cd400b8026 0x252c09d842b0f7e 0x1c2ff873500a2))) (q (q (w 0xfdc0028497095a 0x9c076800b0026 0x82005c02504c6 0x1fc44524019880e) (w 0x1f2200ec00103c2 0x166c0dd83e100c2 0x12d40d782b70aaa 0x78421080190022)) (q (w 0x19bc0938405000a 0x4ec00b80e5003a 0x2c39b89870eda 0x3b40018025000e) (w 0xcf400440118026 0xbc2cf85bf07f6 0x101409380ed0022 0x4ec062801d0cde)))) (q (q (q (w 0x1db40728987002a 0x1400980250016 0x2b2004c0170002 0xc003808b09ee) (w 0x1a403182de8017 0x6143de8559131e 0x2b042cd85a302ee 0x21fc07688b7107a)) (q (w 0x31401886050086 0x261c04b82e5035e 0x9400d800b006e 0x1400980170012) (w 0x1612004c0030002 0x1e5c046400b806e 0x10ac07683f1115e 0x1bc40d5800b0de6))) (q (q (w 0x2413f86e9004a 0x2600380050026 0x2e00280350dc5 0x2400380b904b5) (w 0x1a841cf88d48023 0x12b400088530afe 0x1a8404288b3000a 0x1ef407a87930676)) (q (w 0x127c01185cb06d6 0x4c00880ed07e6 0x14248800704b6 0x2e004800b0002) (w 0x1cc004867d0001 0x7c002400b8016 0xdc07740118002 0xc002849d0016))))))) (q (q (q (q (w 0x1c004825b0002 0x26002800900b6 0x1ab2005c4fb0289 0x8c0204015930e) (w 0x24b416940118022 0xf5c25740178012 0x5c3c28019899e 0x240008003000a)) (q (w 0x413e8011093a 0xc00c80048023 0x87c00640178002 0x1e7c0098009064a) (w 0x363cf80011622 0x4c04286631145 0x12d40768b11000a 0xc64005800f0d52))) (q (q (w 0x14004800d002a 0xc3cf81df0002 0x2e18c803a8003 0x400980090006) (w 0x5c4e740018022 0x1274000879f0d2a 0x1c06a40018022 0x44000825b0016)) (q (w 0x2400380030026 0x2411580348003 0x16a000c001000a 0xec0028001125a) (w 0x16c4c382e50012 0x280130002 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h28 h30 h44 h58 h64 h81 h91 h105 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2295837 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u30 Z1449 30),Z2658,Z3923⟩,⟨(R u91 Z525 91),Z1712,Z2910,Z4008⟩,⟨Z790,Z2056,Z3308,Z4110⟩,⟨Z1199,Z2367,Z3665,Z1199⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u30 Z1511 30),Z2753,Z3953⟩,⟨(R Z597 u108 108),Z1848,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4026⟩,⟨Z876,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3339,Z4127⟩,⟨Z1224,Z2385,Z3780,Z1224⟩⟩,⟨⟨Z334,Z1569,Z2799,Z3971⟩,⟨Z685,Z1905,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4059 u114 114)⟩,⟨(R (R Z1018 u82 82) u83 83),(R u44 Z2232 44),Z3501,Z4143⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R u44 Z2436 44),Z3829,(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z440,(R u91 Z1598 91),Z2863,Z3990⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3292,Z4076⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),Z3613,(R Z4159 u115 115)⟩,⟨(R u91 Z1427 91),(R (R Z2565 u49 49) u58 58),Z3876,(R u91 Z1427 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z2662,Z3939⟩,⟨(R (R Z541 u67 67) u73 73),Z1734,(R u57 Z2924 57),(R Z4012 u115 115)⟩,⟨Z796,(R u57 Z2070 57),Z3312,Z4114⟩,⟨Z1203,Z2371,Z3690,Z1203⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u30 Z1515 30),Z2760,Z3957⟩,⟨(R Z623 u5 5),(R Z1866 u108 108),(R (R Z3103 u108 108) u123 123),Z4030⟩,⟨Z880,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3385,Z4131⟩,⟨Z1228,Z2394,Z3787,Z1228⟩⟩,⟨⟨(R u7 Z343 7),Z1582,Z2806,(R Z3975 u115 115)⟩,⟨(R Z699 u94 94),(R u37 Z1909 37),(R Z3232 u64 64),Z4063⟩,⟨(R Z1022 u82 82),(R u44 Z2236 44),Z3509,(R Z4147 u114 114)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u44 Z2453 44),Z3854,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩,⟨⟨Z454,Z1641,(R Z2881 u64 64),(R Z3994 u115 115)⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3296,Z4085⟩,⟨(R u7 Z1149 7),Z2335,Z3619,Z4163⟩,⟨Z1431,(R Z2616 u49 49),Z3882,Z1431⟩⟩⟩,⟨⟨⟨Z155,(R u30 Z1503 30),Z2667,Z3944⟩,⟨(R Z567 u28 28),Z1765,(R u57 Z3000 57),Z4016⟩,⟨Z800,Z2126,Z3317,Z4118⟩,⟨Z1213,Z2375,Z3738,Z1213⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1519 30),Z2767,Z3961⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1875 37),(R u57 Z3116 57),Z4050⟩,⟨(R (R Z938 u17 17) u27 27),(R u44 Z2224 44),Z3436,(R Z4135 u115 115)⟩,⟨(R u57 Z1245 57),Z2412,Z3803,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1586 91),Z2815,Z3979⟩,⟨(R Z704 u94 94),(R u101 Z1936 101),(R Z3236 u64 64),Z4068⟩,⟨(R u30 Z1091 30),(R u44 Z2240 44),Z3519,Z4151⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R Z2483 u108 108),Z3861,(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩⟩,⟨⟨Z478,(R Z1653 u94 94),Z2887,Z3998⟩,⟨Z771,Z2025,Z3300,Z4097⟩,⟨Z1182,Z2348,Z3639,Z4167⟩,⟨Z1435,Z2648,Z3895,Z1435⟩⟩⟩,⟨⟨⟨Z184,(R u30 Z1507 30),Z2693,Z3949⟩,⟨Z577,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u57 Z3011 57),Z4022⟩,⟨Z804,Z2161,Z3322,(R Z4123 u115 115)⟩,⟨Z1220,Z2379,Z3760,Z1220⟩⟩,⟨⟨(R u71 Z330 71),Z1557,Z2778,Z3966⟩,⟨Z679,(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64),Z4055⟩,⟨(R Z992 u28 28),(R u44 Z2228 44),Z3469,Z4139⟩,⟨(R u30 Z1305 30),Z2420,Z3825,(R u30 Z1305 30)⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1591 91),Z2841,Z3984⟩,⟨(R u7 Z725 7),(R u101 Z1940 101),(R (R Z3260 u123 123) u125 125),Z4072⟩,⟨(R (R Z1125 u82 82) u85 85),Z2276,Z3570,(R Z4155 u114 114)⟩,⟨(R u91 Z1423 91),(R Z2487 u108 108),Z3868,(R u91 Z1423 91)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z1657,Z2903,Z4003⟩,⟨Z780,Z2048,Z3304,Z4105⟩,⟨Z1191,Z2361,Z3649,Z1191⟩,⟨Z1439,Z2652,Z3907,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z2659,(R Z3927 u114 114)⟩,⟨Z526,Z1726,Z2911,Z4009⟩,⟨Z791,Z2057,Z3309,Z4111⟩,⟨Z1200,Z2368,Z3668,Z1200⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u30 Z1512 30),Z2754,(R Z3954 u114 114)⟩,⟨(R Z598 u108 108),Z1854,(R (R Z3100 u122 122) u123 123),Z4027⟩,⟨Z877,(R (R Z2168 u105 105) u122 122),Z3352,Z4128⟩,⟨Z1225,Z2386,Z3783,Z1225⟩⟩,⟨⟨(R u7 Z339 7),(R Z1574 u27 27),(R (R Z2800 u114 114) u117 117),Z3972⟩,⟨Z687,(R u37 Z1906 37),(R (R Z3208 u94 94) u125 125),(R Z4060 u115 115)⟩,⟨(R (R Z1019 u82 82) u83 83),(R u44 Z2233 44),Z3505,Z4144⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u44 Z2440 44),Z3830,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z443,Z1606,Z2869,Z3991⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3293,Z4077⟩,⟨(R u7 Z1139 7),(R (R Z2325 u105 105) u125 125),Z3614,(R Z4160 u115 115)⟩,⟨(R u91 Z1428 91),(R (R Z2566 u49 49) u58 58),Z3877,(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2663,Z3940⟩,⟨Z546,Z1749,(R u57 Z2925 57),Z4013⟩,⟨Z797,(R u57 Z2074 57),Z3313,Z4115⟩,⟨Z1209,Z2372,Z3691,Z1209⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u30 Z1516 30),Z2764,Z3958⟩,⟨Z628,(R Z1869 u108 108),(R (R Z3104 u108 108) u122 122),Z4031⟩,⟨Z882,(R (R Z2218 u105 105) u108 108),Z3386,Z4132⟩,⟨Z1229,Z2401,Z3789,Z1229⟩⟩,⟨⟨(R u7 Z344 7),Z1583,Z2807,Z3976⟩,⟨Z700,(R u37 Z1910 37),(R Z3233 u64 64),Z4064⟩,⟨(R (R Z1044 u5 5) u17 17),(R u44 Z2237 44),Z3510,(R Z4148 u115 115)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R Z2459 u64 64),Z3858,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z456,Z1642,(R Z2884 u64 64),Z3995⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),Z3297,Z4087⟩,⟨(R u71 Z1163 71),Z2341,Z3620,Z4164⟩,⟨Z1432,(R Z2618 u49 49),Z3883,Z1432⟩⟩⟩,⟨⟨⟨Z158,(R u30 Z1504 30),Z2690,Z3945⟩,⟨Z573,Z1773,(R u57 Z3001 57),Z4018⟩,⟨Z801,(R u44 Z2128 44),Z3318,Z4119⟩,⟨Z1215,Z2376,Z3756,Z1215⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1520 30),Z2770,Z3962⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 Z1879 37),(R u57 Z3117 57),Z4051⟩,⟨(R (R Z943 u17 17) u27 27),(R u44 Z2225 44),Z3439,Z4136⟩,⟨(R u57 Z1254 57),Z2414,Z3810,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z366 71),Z1588,Z2817,Z3980⟩,⟨Z705,(R u101 Z1937 101),Z3247,Z4069⟩,⟨(R u30 Z1094 30),(R u44 Z2241 44),Z3545,Z4152⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R Z2484 u108 108),Z3862,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z479,(R Z1654 u94 94),Z2888,Z3999⟩,⟨Z774,Z2028,Z3301,Z4099⟩,⟨Z1183,Z2356,Z3642,Z1183⟩,⟨Z1436,Z2649,Z3897,Z1436⟩⟩⟩,⟨⟨⟨Z185,(R u30 Z1508 30),(R (R Z2694 u114 114) u115 115),Z3950⟩,⟨(R Z594 u108 108),Z1818,(R u57 Z3013 57),Z4023⟩,⟨Z805,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3327,Z4124⟩,⟨Z1221,Z2380,Z3775,Z1221⟩⟩,⟨⟨(R u71 Z331 71),Z1562,Z2793,Z3968⟩,⟨Z680,(R u101 Z1891 101),Z3198,Z4056⟩,⟨(R Z995 u28 28),(R u44 Z2229 44),Z3471,Z4140⟩,⟨(R (R Z1312 u28 28) u58 58),Z2432,Z3826,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1592 91),(R (R Z2855 u115 115) u117 117),Z3987⟩,⟨(R u71 Z736 71),(R u101 Z1941 101),(R Z3262 u123 123),(R Z4073 u114 114)⟩,⟨(R (R Z1126 u85 85) u94 94),Z2299,Z3604,(R Z4156 u114 114)⟩,⟨(R u91 Z1424 91),(R (R Z2562 u49 49) u58 58),Z3873,(R u91 Z1424 91)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z1658 u94 94),Z2906,Z4005⟩,⟨Z785,Z2051,Z3305,Z4106⟩,⟨Z1193,Z2362,Z3651,Z1193⟩,⟨Z1440,Z2653,Z3909,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2660,Z3933⟩,⟨(R u91 Z529 91),Z1729,(R u57 Z2919 57),Z4010⟩,⟨Z794,Z2058,Z3310,Z4112⟩,⟨Z1201,Z2369,Z3670,Z1201⟩⟩,⟨⟨Z287,(R u30 Z1513 30),Z2755,(R Z3955 u115 115)⟩,⟨Z599,Z1857,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4028 u114 114)⟩,⟨Z878,Z2170,Z3382,Z4129⟩,⟨Z1226,Z2388,Z3784,Z1226⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1580 91),(R (R Z2802 u114 114) u117 117),Z3973⟩,⟨Z689,(R u37 Z1907 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4061⟩,⟨(R (R Z1020 u82 82) u83 83),(R u44 Z2234 44),Z3506,Z4145⟩,⟨(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),Z2444,Z3833,(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z450,(R u30 Z1609 30),Z2875,Z3992⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3294,Z4078⟩,⟨(R u7 Z1146 7),Z2329,Z3616,(R Z4161 u115 115)⟩,⟨(R u91 Z1429 91),(R Z2567 u58 58),Z3880,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨Z141,(R u30 Z1501 30),Z2665,Z3941⟩,⟨(R u44 Z553 44),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z2928 57),Z4014⟩,⟨Z798,Z2117,Z3314,Z4116⟩,⟨Z1210,Z2373,Z3696,Z1210⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1517 30),Z2765,Z3959⟩,⟨Z635,(R Z1870 u108 108),(R u57 Z3106 57),Z4032⟩,⟨Z884,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3390,Z4133⟩,⟨Z1232,Z2404,Z3792,Z1232⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1584 91),Z2808,Z3977⟩,⟨(R Z701 u94 94),(R u37 Z1913 37),(R Z3234 u64 64),Z4065⟩,⟨Z1076,(R u44 Z2238 44),Z3512,Z4149⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2471,Z3859,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨Z459,Z1650,(R Z2885 u64 64),Z3996⟩,⟨Z764,(R u101 (R u71 Z2000 71) 101),Z3298,(R Z4091 u114 114)⟩,⟨(R u71 Z1165 71),Z2345,Z3632,Z4165⟩,⟨Z1433,Z2619,Z3884,Z1433⟩⟩⟩,⟨⟨⟨Z161,(R u30 Z1505 30),Z2691,Z3946⟩,⟨Z574,Z1787,(R u57 Z3002 57),Z4019⟩,⟨Z802,(R u44 Z2132 44),Z3319,(R Z4120 u114 114)⟩,⟨Z1217,Z2377,Z3757,Z1217⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1525 30),Z2771,Z3964⟩,⟨Z652,(R u37 Z1880 37),(R u57 Z3118 57),Z4053⟩,⟨Z970,(R u44 Z2226 44),Z3443,Z4137⟩,⟨Z1288,Z2415,Z3811,Z1288⟩⟩,⟨⟨(R u71 Z367 71),Z1589,Z2824,Z3981⟩,⟨(R u7 Z713 7),(R u101 Z1938 101),(R (R Z3258 u123 123) u125 125),Z4070⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),(R u44 Z2242 44),Z3563,(R (R Z4153 u114 114) u115 115)⟩,⟨(R u91 Z1421 91),Z2485,Z3864,(R u91 Z1421 91)⟩⟩,⟨⟨Z482,(R Z1655 u94 94),Z2889,Z4001⟩,⟨Z775,Z2031,Z3302,Z4103⟩,⟨Z1186,Z2358,Z3644,Z1186⟩,⟨Z1437,Z2650,Z3899,Z1437⟩⟩⟩,⟨⟨⟨Z186,(R u30 Z1509 30),(R (R Z2696 u114 114) u115 115),Z3951⟩,⟨(R Z595 u108 108),Z1831,Z3052,Z4024⟩,⟨Z809,(R (R Z2165 u105 105) u108 108),Z3328,Z4125⟩,⟨Z1222,Z2381,Z3776,Z1222⟩⟩,⟨⟨(R u71 Z332 71),Z1563,Z2794,Z3969⟩,⟨Z682,(R u101 Z1895 101),(R (R Z3205 u122 122) u125 125),Z4057⟩,⟨(R Z996 u28 28),(R u44 Z2230 44),Z3475,(R Z4141 u114 114)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u94 94),Z2434,Z3827,(R (R (R Z1335 u82 82) u89 89) u94 94)⟩⟩,⟨⟨Z386,Z1594,(R (R Z2858 u115 115) u117 117),Z3988⟩,⟨(R u71 Z739 71),Z1958,(R (R Z3263 u123 123) u125 125),(R Z4074 u115 115)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R u101 Z2304 101),Z3610,(R Z4157 u114 114)⟩,⟨(R u91 Z1425 91),(R (R Z2563 u49 49) u58 58),Z3874,(R u91 Z1425 91)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u37 (R u1 Z1666 1) 37),Z2908,Z4006⟩,⟨Z787,Z2054,Z3306,Z4107⟩,⟨Z1195,Z2365,Z3661,Z1195⟩,⟨Z1446,Z2654,Z3918,Z1446⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1497 u85 85) u94 94) u125 125),Z2661,Z3935⟩,⟨(R u91 Z538 91),Z1732,(R u57 Z2922 57),(R Z4011 u114 114)⟩,⟨Z795,(R u57 Z2067 57),Z3311,Z4113⟩,⟨Z1202,Z2370,Z3689,Z1202⟩⟩,⟨⟨Z293,(R u30 Z1514 30),Z2758,Z3956⟩,⟨Z603,(R Z1865 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4029 u115 115)⟩,⟨Z879,(R u44 Z2175 44),Z3384,Z4130⟩,⟨Z1227,Z2392,Z3786,Z1227⟩⟩,⟨⟨(R u7 Z341 7),Z1581,(R (R Z2804 u114 114) u117 117),(R Z3974 u114 114)⟩,⟨Z696,(R u37 Z1908 37),Z3211,Z4062⟩,⟨(R Z1021 u83 83),(R u44 Z2235 44),Z3508,Z4146⟩,⟨(R u91 Z1373 91),(R u44 Z2446 44),Z3835,(R u91 Z1373 91)⟩⟩,⟨⟨Z452,(R (R Z1631 u28 28) u64 64),(R Z2880 u64 64),(R Z3993 u114 114)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),Z3295,Z4082⟩,⟨(R u7 Z1148 7),Z2333,Z3617,Z4162⟩,⟨(R u91 Z1430 91),(R Z2615 u49 49),Z3881,(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨Z153,(R u30 Z1502 30),Z2666,Z3942⟩,⟨(R u44 Z564 44),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4015⟩,⟨Z799,(R u44 Z2119 44),Z3315,Z4117⟩,⟨Z1212,Z2374,Z3708,Z1212⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1518 30),Z2766,Z3960⟩,⟨Z641,(R u37 Z1873 37),(R u57 Z3112 57),Z4033⟩,⟨Z924,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3410,(R Z4134 u114 114)⟩,⟨(R u57 Z1242 57),Z2409,Z3801,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z363 71),(R u91 Z1585 91),Z2811,Z3978⟩,⟨(R Z702 u94 94),(R u101 Z1934 101),(R Z3235 u64 64),Z4067⟩,⟨(R u30 Z1087 30),(R u44 Z2239 44),Z3515,Z4150⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R Z2482 u108 108),Z3860,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z460,Z1651,Z2886,Z3997⟩,⟨Z770,Z2011,Z3299,Z4095⟩,⟨(R u71 Z1175 71),Z2346,Z3635,Z4166⟩,⟨Z1434,Z2647,Z3886,Z1434⟩⟩⟩,⟨⟨⟨Z163,(R u30 Z1506 30),Z2692,Z3948⟩,⟨Z575,(R (R (R Z1814 u67 67) u97 97) u115 115),(R u57 Z3010 57),Z4020⟩,⟨Z803,(R Z2142 u58 58),Z3321,(R Z4121 u114 114)⟩,⟨Z1219,Z2378,Z3759,Z1219⟩⟩,⟨⟨(R u71 Z322 71),Z1553,Z2772,Z3965⟩,⟨Z674,(R u37 (R Z1888 u5 5) 37),Z3158,Z4054⟩,⟨Z971,(R u44 Z2227 44),Z3458,Z4138⟩,⟨(R u30 Z1293 30),Z2418,Z3823,(R u30 Z1293 30)⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1590 91),Z2832,Z3983⟩,⟨(R u7 Z714 7),(R u101 Z1939 101),(R (R Z3259 u123 123) u125 125),Z4071⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),(R u44 Z2243 44),Z3568,(R Z4154 u114 114)⟩,⟨(R u91 Z1422 91),(R Z2486 u108 108),Z3866,(R u91 Z1422 91)⟩⟩,⟨⟨Z485,(R Z1656 u94 94),Z2896,Z4002⟩,⟨Z777,Z2033,Z3303,Z4104⟩,⟨Z1189,Z2359,Z3645,Z1189⟩,⟨Z1438,Z2651,Z3903,Z1438⟩⟩⟩,⟨⟨⟨Z187,(R u30 Z1510 30),(R Z2722 u49 49),Z3952⟩,⟨(R Z596 u108 108),Z1845,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4025⟩,⟨Z875,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3335,Z4126⟩,⟨Z1223,Z2382,Z3778,Z1223⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1568,Z2795,Z3970⟩,⟨Z683,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4058⟩,⟨(R (R Z1017 u82 82) u83 83),(R u44 Z2231 44),Z3500,(R Z4142 u115 115)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),Z2435,Z3828,(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z410,(R u91 Z1597 91),Z2859,Z3989⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z3291,Z4075⟩,⟨(R (R Z1128 u82 82) u94 94),(R u101 Z2311 101),Z3611,(R Z4158 u115 115)⟩,⟨(R u91 Z1426 91),(R Z2564 u49 49),Z3875,(R u91 Z1426 91)⟩⟩,⟨⟨Z493,(R u37 (R u1 Z1672 1) 37),Z2909,Z4007⟩,⟨Z788,Z2055,Z3307,(R Z4109 u115 115)⟩,⟨Z1197,Z2366,Z3663,Z1197⟩,⟨Z1447,Z2656,Z3921,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
