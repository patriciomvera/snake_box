import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 15301640271) (lf 95119098552483) (lf 95119098552483)) (lf 12953526449) (lf 7047274597)) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 8707854109071898083468) (lf 16040927441)) (node (node (lf 30238650343447) (lf 1278024) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 123159866687640) (lf 1048694)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 12550840477) (lf 123710025212121) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 126458199326806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111747289221) (lf 7449960491)) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 1008921229322190992) (lf 1007699)) (node (node (lf 1253401) (lf 13087604776) (lf 1253401) (lf 1253401)) (lf 169328347742228) (lf 68725987057755) (lf 17114816747)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 1135012671697354924) (lf 6913024035) (lf 3211543))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 127005875364007) (lf 12101532530700077023240) (lf 68726792233005)) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 6789122479188201341064) (lf 11543314476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 123709890863261) (lf 2089087)) (node (node (lf 106113677893777) (lf 1597512) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405487) (lf 13134550210374361710628) (lf 3326247))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104447402149) (lf 1925339) (lf 1957999)) (node (node (lf 117110136283283) (lf 13892780056) (lf 117110136283283) (lf 117110136283283)) (lf 97318390276241) (lf 12618104422856248573974) (lf 974935)) (node (node (lf 981886983952629915) (lf 12080242740) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288604825) (lf 123710025195679) (lf 9408965512754617893054)) (node (node (lf 12013838499) (lf 17047249022) (lf 12013838499) (lf 12013838499)) (lf 9371810785588751548590) (lf 108203214782563847118798886) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 16912449615) (lf 125905692565667) (lf 125905692565667)) (lf 581699) (lf 7047274537)) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 909391) (lf 15906513073)) (node (node (lf 100615582834835) (lf 14362574934) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 6376087579) (lf 2056315)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 16980074653) (lf 123710025113761) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 16040943843)) (node (node (lf 14027071633) (lf 1597575) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 5704933395) (lf 679987)) (node (node (lf 1261021641035644936) (lf 116559507521576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9002839869819446395028) (lf 68725718556749) (lf 16846119099)) (node (node (lf 53330676293649) (lf 13087801408) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244535) (lf 15369789603) (lf 3408153))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 876623) (lf 15906726061)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 26941189365801) (lf 121510599237829) (lf 1728691)) (node (node (lf 7969822190145161576584) (lf 117659287601196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925142) (lf 139103053717661) (lf 115457101795695841518534718)) (node (node (lf 123705863905425) (lf 14228676692) (lf 123705863905425) (lf 123705863905425)) (lf 106115691372703) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 112710479126669) (lf 3391859) (lf 112710479126669) (lf 112710479126669)) (lf 128105521160359) (lf 6241755205) (lf 17114718443)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 9076798002144061571270) (lf 7986798679)) (node (node (lf 10537361549) (lf 123157382692916) (lf 10537361549) (lf 10537361549)) (lf 1531963) (lf 140202699612375) (lf 8658083905)) (node (node (lf 15235080355) (lf 14362001480) (lf 15235080355) (lf 15235080355)) (lf 1581121) (lf 131407277777095) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 57731139051561)) (node (node (lf 1187857) (lf 1278087) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 1958095) (lf 130857723101360)) (node (node (lf 118209782161559) (lf 16912711804) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 14832853147) (lf 8389615675)) (node (node (lf 10671579287) (lf 13087752250) (lf 10671579287) (lf 10671579287)) (lf 12953428125) (lf 1013431976714764496) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196643) (lf 138553766936676) (lf 96218610196643) (lf 96218610196643)) (lf 963883583311200390) (lf 9224444023324234498218)) (node (node (lf 1543675923) (lf 1695879) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 14295916691) (lf 2007267)) (node (node (lf 119307280507029) (lf 126455112319016) (lf 119307280507029) (lf 119307280507029)) (lf 11437512784544503578662) (lf 123709890977949) (lf 1711438235534573676)) (node (node (lf 106113677910173) (lf 116561118134336) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211759) (lf 8634112179769926238370) (lf 3195163))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128485) (lf 1695949) (lf 15906676909)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 9003002018649834406036) (lf 16980549813)) (node (node (lf 87421711769747) (lf 138550008840236) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 9298154428528259072156) (lf 140204310388959)) (node (node (lf 8264866511433774596240) (lf 15033983072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309487) (lf 9003056068993060733092) (lf 3391797))) (node (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (lf 6789194545579406164104) (lf 14832771277) (lf 17114718383)) (node (node (lf 117108525670533) (lf 11275567144) (lf 117108525670533) (lf 117108525670533)) (lf 12953460881) (lf 9076798002144061472918) (lf 17114783959)) (node (node (lf 10537312397) (lf 139650057355316) (lf 10537312397) (lf 10537312397)) (lf 11585104749883086422042) (lf 9371950412022486253726) (lf 70926889394241)) (node (node (lf 55528088969251) (lf 16912449608) (lf 55528088969251) (lf 55528088969251)) (lf 1441222253865320496) (lf 131407143297191) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 138552693194836) (lf 99517413499013) (lf 99517413499013)) (lf 55530505183301) (lf 15638257833)) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (lf 59926672416805) (lf 15101206733) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 100066832859176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 169328347856932) (lf 14698569883) (lf 17114833147)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 16980025517) (lf 1013430876934635680) (lf 3260687))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 57729796874309) (lf 68726792478765)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 1744981) (lf 2023651)) (node (node (lf 88520954912905) (lf 100067101294636) (lf 88520954912905) (lf 88520954912905)) (lf 101717107957927) (lf 123709890928845) (lf 16980599021)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148511) (lf 59930430971941) (lf 3244321))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 1794255) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 1761367) (lf 1135041811574325428)) (node (node (lf 120407194820755) (lf 105565196386356) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 105784551419033653416149022) (lf 1148555360443678910)) (node (node (lf 2886000675) (lf 15436636262) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 57731273482311) (lf 3522869))) (node (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 8560118009301034123400) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 7822230218758660702340) (lf 12483526714) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 123709622509721) (lf 16577650871)) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (lf 12953542829) (lf 12987084341976450695248) (lf 3227907)) (node (node (lf 55528894308389) (lf 14362001487) (lf 55528894308389) (lf 55528894308389)) (lf 12953575601) (lf 9076843046387410583718) (lf 3506497))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 15302516836) (lf 99517145063587) (lf 99517145063587)) (lf 12953526433) (lf 57731273498697)) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 663631) (lf 16040927409)) (node (node (lf 47832447000599) (lf 1278031) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 1794139) (lf 966760)) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (lf 16980074677) (lf 123710025212113) (lf 3416479))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377182341) (lf 16040960235)) (node (node (lf 11879456905) (lf 12482723847) (lf 11879456905) (lf 11879456905)) (lf 3288719403) (lf 1728595) (lf 1007667)) (node (node (lf 13745439023113) (lf 11274879016) (lf 13745439023113) (lf 13745439023113)) (lf 12416622757) (lf 68725718605909) (lf 17114816731)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (lf 1135012671697289372) (lf 106993846205060452603936802) (lf 3227927))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 12101532530700077006856) (lf 13429720636300764741676)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 1531274456545656852) (lf 2056371)) (node (node (lf 7969714099905612644488) (lf 11543371820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322647) (lf 139103322218653) (lf 115457138711704186634747998)) (node (node (lf 123705863938193) (lf 1597519) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405471) (lf 13134568226422339960868) (lf 3408169))) (node (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 101716705222823) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (lf 11879686313) (lf 119311441748167) (lf 974903)) (node (node (lf 981886983952621714) (lf 13893009460) (lf 981886983952621714) (lf 981886983952621714)) (lf 864792845495992472) (lf 140202833862871) (lf 8658083965)) (node (node (lf 15235063971) (lf 647240) (lf 15235063971) (lf 15235063971)) (lf 9371810785588751548574) (lf 108203214755541699262988326) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 16913129596) (lf 125906229436579) (lf 125906229436579)) (lf 680003) (lf 57731273269289)) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 1712335) (lf 130857723298000)) (node (node (lf 118207768879251) (lf 15033663584) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 14967087323) (lf 8523849851)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 12953493677) (lf 123709890961617) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 138553498501216) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 16846282987)) (node (node (lf 14027202705) (lf 589831) (lf 14027202705) (lf 14027202705)) (lf 7449468971) (lf 6107619411) (lf 13651140118577370775602)) (node (node (lf 1261025489527685128) (lf 117659019165736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1499191) (lf 12839492374438441861196) (lf 9372081034554964132026)) (node (node (lf 10625756950164884619280) (lf 12885491776) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 35738356244527) (lf 15772475619) (lf 3424537))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 876611) (lf 130307900350637)) (node (node (lf 46732801122323) (lf 10470227992) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622125) (lf 119311307415701) (lf 9224480056518695862450)) (node (node (lf 7969822190145161560200) (lf 123156845821996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076626847213796245654) (lf 139103053652125) (lf 140204578824415)) (node (node (lf 123708011454617) (lf 14362001475) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 9003074085041039229124) (lf 3195179))) (node (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (lf 97318121808009) (lf 7315497029) (lf 16040943791)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 8191327264458147414166) (lf 7986798647)) (node (node (lf 14832345243) (lf 125356405981236) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 140202699579551) (lf 70927023611969)) (node (node (lf 8338730055520019054755) (lf 15033172040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356162593) (lf 131407277777063) (lf 3473723)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 123159530176596) (lf 99517145063557) (lf 99517145063557)) (lf 1728707) (lf 7047028777)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 26941055131685) (lf 1712209) (lf 130857454665904)) (node (node (lf 100615985488019) (lf 17046929534) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 14967070931) (lf 8523833403)) (node (node (lf 12819095707) (lf 12482838586) (lf 12819095707) (lf 12819095707)) (lf 16980123821) (lf 1013431976714764448) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707747) (lf 139653278580836) (lf 100616656707747) (lf 100616656707747)) (lf 1035941177349128326) (lf 1941613)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 14698602707) (lf 2007251)) (node (node (lf 88520954929289) (lf 138549740404776) (lf 88520954929289) (lf 88520954929289)) (lf 11437512784544503578646) (lf 139103053766869) (lf 1711438235534573660)) (node (node (lf 123705863954589) (lf 117660629778496) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211743) (lf 1876069) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128457) (lf 1679555) (lf 16980484301)) (node (node (lf 46732801122309) (lf 100065759117336) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 9002984002601856041108) (lf 16443547861)) (node (node (lf 120407194837147) (lf 139649520484396) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 9298167940976408625308) (lf 140204310388927)) (node (node (lf 8265006124671624773784) (lf 15301640259) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911309471) (lf 9003074083391570215076) (lf 3424565))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 15906513101) (lf 140203773485287)) (node (node (lf 117110136348821) (lf 11544002604) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 9076798001593970114710) (lf 17114783927)) (node (node (lf 14832345237) (lf 102266795671606) (lf 14832345237) (lf 14832345237)) (lf 12819325107) (lf 1843297) (lf 8657838145)) (node (node (lf 29140078338083) (lf 17046683720) (lf 29140078338083) (lf 29140078338083)) (lf 1441222253865320480) (lf 9076870068535266394310) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 15638241449)) (node (node (lf 5436219409) (lf 12080021511) (lf 5436219409) (lf 5436219409)) (lf 11879686315) (lf 123709085556881) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 102265856147496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 169328347856916) (lf 16846119067) (lf 16980599019)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 16980025501) (lf 1859683) (lf 3293455))) (node (node (node (lf 73735) (lf 3293535) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 57729259970569) (lf 68726792429645)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 46734814781461) (lf 2023635)) (node (node (lf 119307280490633) (lf 102266124582956) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 139103322218709) (lf 16980549869)) (node (node (lf 88521223381137) (lf 138551351017536) (lf 88521223381137) (lf 88521223381137)) (lf 69823216705591) (lf 57731139018789) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3457383) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331913224) (lf 1925327) (lf 130307497500845)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 12618104422856248672326) (lf 2023543)) (node (node (lf 120409073901723) (lf 12080144436) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 105785658228184424664121374) (lf 1148555360443547838)) (node (node (lf 6644129827) (lf 16912449603) (lf 6644129827) (lf 6644129827)) (lf 140200551833775) (lf 61029942616103) (lf 3359031))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 15906611405) (lf 16040960233)) (node (node (lf 7822230220957683957892) (lf 12886179904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 123709622493337) (lf 8658018409)) (node (node (lf 2214846491) (lf 12214403126) (lf 2214846491) (lf 2214846491)) (lf 12953542813) (lf 12987084341976450695200) (lf 3252619)) (node (node (lf 55528088969221) (lf 14362992726) (lf 55528088969221) (lf 55528088969221)) (lf 12953575585) (lf 9076870068535266164902) (lf 3522881))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 15435874383) (lf 125905424130211) (lf 125905424130211)) (lf 869299194036617376) (lf 57731273498665)) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 647239) (lf 16040730801)) (node (node (lf 84023517546408279781031942) (lf 1695900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550840499) (lf 6376104027) (lf 8590901352)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (lf 12550774941) (lf 123710025212065) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 954875284410613892) (lf 16846266603)) (node (node (lf 14026940553) (lf 12483354682) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 5839167571) (lf 811091)) (node (node (lf 18143619768329) (lf 11274936360) (lf 18143619768329) (lf 18143619768329)) (lf 12416622741) (lf 53332555767885) (lf 17114816699)) (node (node (lf 35736342700049) (lf 139650460008506) (lf 35736342700049) (lf 35736342700049)) (lf 1135009372759752860) (lf 15504023779) (lf 3277079))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 647245) (lf 15906726117)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 119311307530437) (lf 1859795)) (node (node (lf 7969822190145161576596) (lf 13892943916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7010591510958326464662) (lf 139103053717709) (lf 115457138711704186634747966)) (node (node (lf 123708011454621) (lf 1695939) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 125909316706469) (lf 3424553))) (node (node (node (lf 756688309946753158) (lf 3482023) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318121824393) (lf 1679437) (lf 13503584176538449985582)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 122610110881991) (lf 8523800679)) (node (node (lf 10805813403) (lf 116560312827956) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 123710025162911) (lf 70927023841345)) (node (node (lf 11476983971) (lf 1695816) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751483038) (lf 108203214782563847118569510) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 17046683727) (lf 99517413531813) (lf 99517413531813)) (lf 811075) (lf 7047258185)) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 1695943) (lf 130857723297968)) (node (node (lf 100615985504407) (lf 15302099044) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 14832853203) (lf 8389615723)) (node (node (lf 12819112095) (lf 139650191573046) (lf 12819112095) (lf 12819112095)) (lf 12953493661) (lf 123709890896033) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (lf 98530627489893313900199942) (lf 16040943787)) (node (node (lf 7674638256168252833928) (lf 1105992) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 14430150867) (lf 2023669)) (node (node (lf 1261025489527668744) (lf 123156577386536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 34638307581975) (lf 123709890978005) (lf 2072701)) (node (node (lf 10625756967207516225552) (lf 12885549120) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 35738356244511) (lf 15504007331) (lf 3490073))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 876635) (lf 16980484325)) (node (node (lf 29138736029701) (lf 92369177608216) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 9003002018649834406084) (lf 16980549861)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (lf 9076653869361651826838) (lf 9298167940976811344076) (lf 140204578824383)) (node (node (lf 123708011454609) (lf 14362894422) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117039) (lf 9003074085041039229092) (lf 3309873))) (node (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (lf 128104984289445) (lf 7315628109) (lf 17114718439)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 12953460905) (lf 9076798002144061571222) (lf 7986667575)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 11585104751532957909034) (lf 8265145767599913156766) (lf 8658067553)) (node (node (lf 1351717) (lf 15301640264) (lf 1351717) (lf 1351717)) (lf 70922862583841) (lf 128108608413863) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 125358553464916) (lf 125906229469349) (lf 125906229469349)) (lf 1859779) (lf 15638257893)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 12396576851988690042896) (lf 129757943038128)) (node (node (lf 118209782145171) (lf 94569274638376) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 16846151899) (lf 8255266875)) (node (node (lf 14966579355) (lf 12482895930) (lf 14966579355) (lf 14966579355)) (lf 16980123805) (lf 1013431976714698912) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774371) (lf 138553901154406) (lf 127004935774371) (lf 127004935774371)) (lf 40136939708425) (lf 68726792478821)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14430134419) (lf 2007219)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 11437512780695877238806) (lf 121510733455517) (lf 1711436586065690716)) (node (node (lf 106113677910169) (lf 123158187999296) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 57731139264581) (lf 3277083))) (node (node (node (lf 79790579942186610048679940) (lf 3359079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10920688686960707141640) (lf 1794253) (lf 16980484269)) (node (node (lf 10182981044251920580612) (lf 102264782405656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11215908654132681342992) (lf 9003002017000365523092) (lf 16443547829)) (node (node (lf 102814874558611) (lf 100067638165556) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 1826911) (lf 140203773386943)) (node (node (lf 8265006124671490523280) (lf 15302418532) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866551) (lf 9003074085041038983332) (lf 3473717))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 8560081976655523119240) (lf 14832738501) (lf 140203773485231)) (node (node (lf 117110136283269) (lf 12080873524) (lf 117110136283269) (lf 117110136283269)) (lf 1466419) (lf 123709622509781) (lf 16577781975)) (node (node (lf 14832345229) (lf 105565330604086) (lf 14832345229) (lf 14832345229)) (lf 12819325099) (lf 53332690051105) (lf 3162371)) (node (node (lf 29140078370853) (lf 14227767375) (lf 29140078370853) (lf 29140078370853)) (lf 1441222253865205792) (lf 9076870068535266394278) (lf 3408193)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 123159664394326) (lf 125905692565637) (lf 125905692565637)) (lf 97926681079912863791333380) (lf 128108541542568)) (node (node (lf 9731940489) (lf 12080701492) (lf 9731940489) (lf 9731940489)) (lf 11879686309) (lf 14027432081) (lf 974899)) (node (node (lf 7896026205551489900678) (lf 105564391079976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16979959965) (lf 6913040483) (lf 3326223))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 127005338427555) (lf 12101532530700077023300) (lf 68726792429613)) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 119309428072601) (lf 105564659515436) (lf 119309428072601) (lf 119309428072601)) (lf 105015777091735) (lf 123709890928797) (lf 16980484317)) (node (node (lf 106113677893785) (lf 139650862661696) (lf 106113677893785) (lf 106113677893785)) (lf 96114251522628260181950494) (lf 13134568226422340206660) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 1794243) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 10201137176) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 12618104422856248672278) (lf 1040503)) (node (node (lf 837756402579759250) (lf 13087703092) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 123710025195735) (lf 1148555359906676926)) (node (node (lf 11208532131) (lf 16913031292) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 57731273252903) (lf 3408183))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 14832738445) (lf 16040960209)) (node (node (lf 1237015) (lf 1278019) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 123159866687700) (lf 8590901352)) (node (node (lf 2214846487) (lf 12214460470) (lf 2214846487) (lf 2214846487)) (lf 16980123835) (lf 12987084341976450596896) (lf 3285391)) (node (node (lf 29140078338053) (lf 15033172047) (lf 29140078338053) (lf 29140078338053)) (lf 106115691389105) (lf 9076870067985174806694) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 15436734566) (lf 99517413499043) (lf 99517413499043)) (lf 565315) (lf 7047274569)) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 778319) (lf 15906709713)) (node (node (lf 87421443301523) (lf 14228357204) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 6241869851) (lf 1048680)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (lf 16980074669) (lf 123710025179345) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 1026932878448541828) (lf 15906726059)) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 6107603027) (lf 811059)) (node (node (lf 1261025489527685140) (lf 13892911144) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148056213) (lf 68725987057749) (lf 16846250171)) (node (node (lf 53330676293657) (lf 12885450816) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 15772459235) (lf 3375385))) (node (node (node (lf 1368199) (lf 3342691) (lf 1368199) (lf 1368199)) (lf 8486322024707362447494) (lf 745551) (lf 16980484331)) (node (node (lf 29138736029715) (lf 17046683655) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 121510330785989) (lf 1859763)) (node (node (lf 7969822186296669536392) (lf 116559775957036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651925158) (lf 121510330736797) (lf 115457138711704186634616894)) (node (node (lf 106113677861009) (lf 14227767363) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372719) (lf 128108474179749) (lf 3457321))) (node (node (node (lf 86321394720901) (lf 3359091) (lf 86321394720901) (lf 86321394720901)) (lf 101716168335497) (lf 5436448837) (lf 16040943847)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 119311441649815) (lf 8523800631)) (node (node (lf 10537361557) (lf 117659824472116) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 140202833862815) (lf 8658083937)) (node (node (lf 12013854883) (lf 14227767368) (lf 12013854883) (lf 12013854883)) (lf 9371806279240076607646) (lf 108203214782563297027211302) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 17047347326) (lf 95119098552453) (lf 95119098552453)) (lf 1614019) (lf 7047258153)) (node (node (lf 927837191354318982) (lf 1277959) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 1827023) (lf 1071986469257216176)) (node (node (lf 118208171548823) (lf 15436316774) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 16846135515) (lf 8389615707)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 16980123829) (lf 123709622460577) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217821735768159698950) (lf 16846250155)) (node (node (lf 1204243) (lf 1105999) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14698586323) (lf 2056437)) (node (node (lf 88520954929301) (lf 125355600674856) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 139103322218715) (lf 70926889492573)) (node (node (lf 88521357631641) (lf 13893107776) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956091) (lf 15772442787) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128487) (lf 12175328519692063703106) (lf 15906676941)) (node (node (lf 46730922074117) (lf 94568200896536) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605737) (lf 8117540287063797563540) (lf 16980549845)) (node (node (lf 1270064574955216914) (lf 126455380754476) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 9076653868811560468630) (lf 9298167940976811344028) (lf 140204578693311)) (node (node (lf 7084274890716363292816) (lf 15033172035) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117023) (lf 8707908163813707907236) (lf 3375413))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168319113) (lf 14027432133) (lf 16040911023)) (node (node (lf 99516339626117) (lf 139648178307096) (lf 99516339626117) (lf 99516339626117)) (lf 11879653521) (lf 9076770979996205891734) (lf 17114783975)) (node (node (lf 14832378013) (lf 138550545711156) (lf 14832378013) (lf 14832378013)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 8658067521)) (node (node (lf 29139809902627) (lf 15435874376) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047604256) (lf 127008828350631) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 125905424130181) (lf 126458065109076) (lf 125905424130181) (lf 125905424130181)) (lf 1613893) (lf 128108608659625)) (node (node (lf 5435957257) (lf 11543085063) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 12396644407632502292496) (lf 1007735)) (node (node (lf 118209782210711) (lf 98967321215016) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 14967070875) (lf 8255135803)) (node (node (lf 12819095703) (lf 13893058618) (lf 12819095703) (lf 12819095703)) (lf 12148121757) (lf 1013431976446263456) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 139653412798566) (lf 100617059377319) (lf 100617059377319)) (lf 57729259986953) (lf 59930565189677)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14698569875) (lf 2056439)) (node (node (lf 119307280507017) (lf 98967589650476) (lf 119307280507017) (lf 119307280507017)) (lf 11437512784544503480342) (lf 139103053766813) (lf 1711438235534458972)) (node (node (lf 123705863954585) (lf 125357211287616) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148527) (lf 59930430971973) (lf 3178785))) (node (node (node (lf 79791760605864921497911300) (lf 3408231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940892388331929636) (lf 1925325) (lf 15906480301)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 9003002018649834291348) (lf 16443416757)) (node (node (lf 120407060603027) (lf 102266661453876) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 69825364418591) (lf 1148555360443678942)) (node (node (lf 2885984291) (lf 15435874371) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 1892455) (lf 3506485))) (node (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 8560118005452542083208) (lf 15906480325) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 12215091254) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691421747) (lf 119311441764505) (lf 16577781943)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227823600260169882) (lf 70925010313297) (lf 3195139)) (node (node (lf 55528357437477) (lf 14228774996) (lf 55528357437477) (lf 55528357437477)) (lf 12953575609) (lf 8781695141208057757862) (lf 3440961)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 125358687682646) (lf 125906229436549) (lf 125906229436549)) (lf 125908377247941) (lf 7315742763)) (node (node (lf 14026940557) (lf 12214255623) (lf 14026940557) (lf 14026940557)) (lf 11611185293) (lf 15101206673) (lf 1007715)) (node (node (lf 7896026205551422750854) (lf 11274838056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387137825643986964) (lf 1810525) (lf 16980598971)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (lf 864793395117523100) (lf 6778806307) (lf 3178773))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 12101532526851584983048) (lf 59930162339885)) (node (node (lf 14161207443) (lf 15435874311) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 1531274456545771540) (lf 2056419)) (node (node (lf 119309428007049) (lf 13087637548) (lf 119309428007049) (lf 119309428007049)) (lf 105015642841255) (lf 139103322218701) (lf 1139548161054703836)) (node (node (lf 123705863938201) (lf 589891) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405495) (lf 13134568226422340206628) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 1925315) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 10201194520) (lf 117108525670547) (lf 117108525670547)) (lf 12953460911) (lf 12618104419007622332438) (lf 974951)) (node (node (lf 981871590655615122) (lf 12080185396) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 140202833862875) (lf 1148553160883421374)) (node (node (lf 11476967587) (lf 17046683715) (lf 11476967587) (lf 11476967587)) (lf 7084410014100092207262) (lf 108203214782563847118798918) (lf 3424567))) (node (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 15906480269) (lf 16040960177)) (node (node (lf 30238247673875) (lf 1597596) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 119311374647448) (lf 8590901352)) (node (node (lf 4228128799) (lf 13893025846) (lf 4228128799) (lf 4228128799)) (lf 12550840493) (lf 12987084341976316379168) (lf 3326211)) (node (node (lf 55528894341157) (lf 15034081376) (lf 55528894341157) (lf 55528894341157)) (lf 106115691389089) (lf 1908841) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ee29b854b08c5 0x9e222fc45f0031 0x23a51ec6190476 0x118a51fc1c30366) (w 0x2402520c7210e46 0x17fc3814a4381ce 0x1f42523c68d148b 0x1dbc37f4a4990f6)) (q (w 0xf3c24f808e9497 0x1dbc3b689ab13d6 0x1bfa526c8ad13ca 0x1e043bf4a4f8c02) (w 0xbbc349477f800a 0x1c443984a51893e 0x29563c287d294a7 0x1d5c52bc6db0e01))) (q (q (w 0x9ec0ee824894b3 0x11842a84a5b84f2 0x297652286928aa3 0xf340478a4d05e2) (w 0x29643b789ab079e 0x1b6c3ae88ad13ca 0x1b6c3814a4d8eae 0x1cfa52fc75714b3)) (q (w 0x1dcc3824a618a76 0x109429d84a08e0b 0x1a2c10b846f05de 0x17342e5873f0d1a) (w 0x18244f689230c9a 0x27c452f85ff0c02 0x1ae437789ef149a 0x27944e087570d5a)))) (q (q (q (w 0x14bc29f8462949b 0x298e43d882294bf 0x193439f8a3b1201 0x27044f28a4d0cd2) (w 0x19b44f7860113da 0x15142314a65949a 0x1e2c3fd4a678a66 0x29a617b831a8ff7)) (q (w 0x1c0a535c4b309e5 0x19b44f786df14ca 0x21944274a65949a 0x1de2537c7d514db) (w 0x1dee00287798ef6 0x1ec3bb88750f29 0x78c2d84a71800a 0x9ec052869494e7))) (q (q (w 0x1f6a53ac61b05de 0xcc43f98a77910e 0x2156443885494f3 0x1c0a53dc4b70d95) (w 0x29fe3008a7d8dbe 0x27b4526866d13de 0x1bfa532ca650d9a 0x2a0e3b78a818dbe)) (q (w 0x1652542c3cb1356 0x85453a4a87893e 0x2a2e43d88789513 0xfcc3998a8d8fea) (w 0x2a4654683f2951f 0xc6a547c1a7151d 0x1e244144a9385f2 0x2a5e52a887c952b))))) (q (q (q (q (w 0x27bc3798a850eb5 0x29944f88a4d0cda 0xbbc02f8278950b 0x2a6e32885cc9533) (w 0x86e328821b0b99 0xbb4047805f14b5 0xa541f84a5b879e 0x296a14ac36d0e62)) (q (w 0x1bac3814a5b86c2 0x25ec526866d13de 0x18cc39a4a85950a 0x6e40e6808e953b) (w 0x2a860ff8318953f 0x23a551c1f50631 0x1e043ce4aa5838e 0x21cc3c6478180f6))) (q (q (w 0x15e03d80570f26 0x10123c6c04b0255 0x1aaa553c2ed036a 0xf2c52d486790ce) (w 0x2a9c55284049553 0x2a9617683611552 0x279455286091245 0x2a962ff89ef115a)) (q (w 0x23a553c60913dd 0x12c42684aab8392 0x1dbc3804aad81b6 0x27bc558c6df155f) (w 0x2a944d58a6513e2 0x2934338866d150a 0x299654a87d6949b 0x16e42db8319097a)))) (q (q (q (w 0x2a1639987370d46 0x209418c85bb0979 0x2a1443e87850fa6 0x1f4443d87a8950b) (w 0x1652559c129154b 0x12b42744ab58cfa 0x2ae63c587d8956f 0x118a55dc76d0e01)) (q (w 0x147255ec5410a62 0x21c43ef4abf8326 0x2b0e25684ec9583 0x62562c5a50be9) (w 0x2ec08c4ac7861e 0x185c2fa4ac98322 0x221c4424acb8b4a 0x1f8e3c587e2959b))) (q (q (w 0x13ba42cc87110b1 0x21ec4204acf895a 0x21e62bd887915a3 0x1fe4421c8451085) (w 0xed453c83f08ff3 0x2b4e54683f494f3 0x134256ac53b09a1 0x65c08d4ad78a7a)) (q (w 0x204a56cc3470696 0x1ec227879510ea 0x1f6c44387a695b7 0x16be2d786ca95bb) (w 0x2b7e176864d0d19 0x2862570c2ed0d25 0x1a32571c6d10dae 0x229400c4ae585da)))))) (q (q (q (q (q (w 0x21c44264ae79322 0x2ba625880c2909b 0x2bae45989f7011d 0x25324e4c9c90031) (w 0x29243fa4aed841a 0xb8c176893c95df 0x208e568882295e3 0x13b2568c8750f61)) (q (w 0x12942604af38de2 0x2bde25784d095eb 0x9ec13c81dd0449 0x212e43d884a95f3) (w 0x1f5257dc2db011d 0x8dc13c4afd8f0e 0xf1c1a24aff85b6 0x2c0e0c6808e9603))) (q (q (w 0x1af41a64b05856a 0x2c0658083c7160f 0x21944134b09846e 0xf0c0474b0b909e) (w 0x2c3653785c08787 0x1bcc3ac4b0f863a 0x1702589c3cb1623 0xd2a58ac59d0c02)) (q (w 0x9d258bc233061a 0x219443f42318462 0x2c6e2f887609633 0x6258ec7110e65) (w 0x18f43984b1f8466 0x1c941bb4b218e16 0xfbe1d483ee9647 0x1d62592c6cd0e7d)))) (q (q (q (w 0x1c6439f4b278cda 0x2cae338808e9653 0x1cfa596c23b04ed 0xd22597c47708ea) (w 0x9ea598c6f307ba 0x1a52599c20d05c6 0x173259ac2e30caa 0x16942e54b378c9a)) (q (w 0x2cee37186fe9673 0x130259ecaef07e9 0x8dc0474b3f94ca 0x2d0e1df83489683) (w 0x2d1613c81dd04f5 0x2d1e1e683cf011d 0x118a5a4c6e10e01 0x2d3638d8b4b8e3a))) (q (q (w 0x1bfa5a7c3d50691 0xf041e14b518bfe 0xf0e3b987008783 0x152436784ad09a1) (w 0xc345634b5381ce 0x158c378875a958f 0x2d5e32689b696ab 0x2d661eb83d9011d)) (q (w 0xd225adc6e30e01 0x8541944b5d8de6 0x2d862b3875a96bf 0x17325b1c813089d) (w 0x1be41a44b658b52 0x2da61ca88ca96cf 0xcca5b5c1c50809 0x20925b6c6e70776))))) (q (q (q (q (w 0x2dc643e8b6f90e2 0x2dce0de81bf1369 0xc625bac6130e0d 0x2de62e08b7794de) (w 0x1c0430686dd1465 0x1c4c1b64b7b8e0e 0x2dfe0d7808e96fb 0x25e21f80970879)) (q (w 0x7525c0c4a509b9 0x2d2a0e9c1d300fe 0x5720eac6470ca6 0x21c443e4b4b8326) (w 0x2e1654b87309707 0x16fa5c3c70b0e61 0xbe418c4b898b3a 0xbc416f808e9717))) (q (q (w 0x24443b788fa971b 0x1d5c3af87190796 0x1b6c2b1866d0e0e 0x1b7c48786dd1226) (w 0x1b8c47b86e11212 0x1c645934b8f8e06 0x24445c8c3cb164f 0x1c1c3b9876d11f6)) (q (w 0x243c47b8b8f1216 0x1b7436f86e31226 0x1d625c7c7030db6 0x23da5c9c66d0796) (w 0x1b8c489890f1722 0x2e4636d86dd0dbe 0x1934486860d1201 0x22441e78b8d0d1a)))) (q (q (q (w 0x24325cac5ff120a 0x182430088f115be 0x2e543ac86ef121e 0x181c4804adf8bfe) (w 0x2b7e56f866d121e 0x244c5cac7670e01 0x2e445c78adf172f 0x2b7c38c8b9695bf)) (q (w 0x1afc3ac4adf9722 0x17d25cbc5f31723 0x23dc5ccc66d0476 0x1b6c36e86e31226) (w 0x243c55d8b9b8b4a 0x183430388f1121a 0x2b7c48889010c26 0x1c0256fcb8f0bfe))) (q (q (w 0x23c4486890f1736 0x17fc309860d0c0e 0x3ac2694b9b971e 0x1dcc5cd8900973b) (w 0x172a56fcadf11f6 0x23a5cdc6450b4e 0x72434a8b9f85ba 0xed61da83f09743)) (q (w 0x1d5a5d1c1cb0b31 0x4340474ba58abe 0x199c2d585f2974f 0x2eae36e87009753) (w 0x2caa5d6c6470d15 0x2eb2595c1b9039a 0x193439f4bad8cd2 0x2ec638c8baf8d9a))))))) (q (q (q (q (q (q (w 0x2e341e785670ebd 0x2ece33686ef0d26 0x24445dac7630e01 0x1a54489864d0dba) (w 0x241444882ed1766 0x23c456f890b0bfe 0x243c306890d0c26 0x2ede5c789010c0e)) (q (w 0x1c025dcc10f09d9 0x2ef636e8bbb8ed2 0x29045dfc5630ead 0x1a2c2f9864f0862) (w 0x2ef4489866d0dde 0x23fc4488bb711f6 0x2b7c48585ff120a 0x243c306890d0b4a))) (q (q (w 0x2ede5c789010c0e 0x17cc3ab85630861 0x2f0633686ef1482 0x297c231871d0e7d) (w 0x1b34326868d0cce 0x23ec3b182ed1222 0x184c4788bbd0e02 0x12645e089130dba)) (q (w 0x183448685a5176e 0x242c4808607121e 0x24145c785ff15be 0x174256fc89111fe) (w 0x2e3e36982170846 0x1c6c38e841f08c5 0x12bc26a4bb7899a 0x2ede3608bb69787)))) (q (q (q (w 0x2f1610e82090031 0x3543ba88730f3d 0x29c04740d5800a 0x21843f74775831e) (w 0x1e7e03d83bd0f32 0x71c17583610809 0x2e4288815e978f 0x1446443882a8173)) (q (w 0x2f0a5e4c0d10641 0xbdc53c4bc38a66 0x2f2e115825694f3 0x2f362df869f0e61) (w 0x1c0a5e7c61704e5 0x8ac1984bd18dc6 0x4441a546eb8dd6 0x2f563b6870697a7))) (q (q (w 0x1092555c1b71555 0x17342e884770052 0x2f5e5c7821704ee 0x16625ecc2f91545) (w 0x28e452f8aab09f2 0x27843b9876f145a 0x28b25edca0f1192 0x16fa5eec4f90eda)) (q (w 0x21f442787350d3e 0x1f4c3ea87850f0e 0x169c52f873e8f0b 0x1eb252fc6cd0d7e) (w 0x6440b147ad908a 0x113c3be881697bf 0x205e20f85d28efb 0x9c25f0c233068d))))) (q (q (q (q (w 0x283c0ea4be38266 0x17e20eac71913c2 0x28cc51b85cd04ba 0x184c3068607126a) (w 0x12644f984310d2a 0x1c042ff8773145a 0x1afc35b86af0e06 0x75450788c913c2)) (q (w 0x2d344898395137a 0x136438c89e1141e 0x181c38141d58dc2 0x244a5f3c6df17cb) (w 0x2ddc2de4be98e32 0x28cc4a9841b03fe 0x2d3431986590cba 0x269417c89e1141e))) (q (q (w 0x2f6a32ec71f0e32 0x344477868b0cde 0x1e2441487070982 0x105c2378b8b0fae) (w 0x1abc2e685cb03da 0x1c7c4d2871b0d7e 0x28944f08a0f169a 0x2e2a5edc71903aa)) (q (w 0xe744a94beb961a 0x28cc20d8beb03fe 0x1c7c4d2865d17b6 0x344260465d8e32) (w 0xd6c41488ef17b7 0x4543eb834b0f12 0x7b420b80191716 0x172c11d8205042e)))) (q (q (q (w 0x28cc49a86590b9a 0x1abc32e860d0c26 0x232436186bf0d6e 0x283c5a6871f134a) (w 0x1c640ea8a2513c2 0x7e430c89348cbb 0x1854519841b17d6 0xe544de865d0bfe)) (q (w 0x1a6434d86e3131a 0x1c644f9871f134a 0x1e2630b85cc8cbb 0x28fc04785650b29) (w 0x1a2c34a866f05de 0x28b449a86530932 0x1c0c3b985ff0c26 0x28ec5a688c90e02))) (q (q (w 0x1c644f0871b141e 0x2fae1ca89bc9477 0x754512865d1476 0x1c644f98be912e2) (w 0x7545f38a3683ab 0x28da0eac71913e6 0x14c096465d8dbe 0x2fa608883489477)) (q (w 0x2bd25f6c41b0985 0x2ec5ef4bef8836 0x2fc60d3812697bf 0x13ba2bac575024d) (w 0x16742de4bf38222 0x205640a844e97eb 0x244a5fbc6e31319 0x4541a54bf98736)))))) (q (q (q (q (q (w 0x2ff6072891297f7 0x1a6c2e08b0b0981 0x17325ffc7030d32 0x21c43e24c018c2a) (w 0x300e37087028f8b 0x1c0a602c23b068d 0x21cc3c94c078c02 0x125440dc07b1036)) (q (w 0x302e3c387c69813 0x75638c8bf903a9 0x30362cc846f0999 0x303e36086af09f6) (w 0x3032608cb7b13e5 0x244a606c6c10d5e 0x2fac4894c13872a 0x172a60bc1a7182b))) (q (q (w 0x17fc3068a330ca6 0x283c5a686bf0d5e 0x244a60cc71913c2 0x107c5194c1b81e6) (w 0x283c5a6860d1832 0x1c640ea8a1b13c2 0x30766018a249833 0x307e4f98c1909ea)) (q (w 0x67c60b8a2d181a 0x283c5a6871b14ce 0x1c640ea8a1b13c2 0x308637086fc982f) (w 0x1dcc4f98a251832 0xe5426889bd09ee 0x28b436086af01ce 0x67c60b88ef181e)))) (q (q (q (w 0x75450d871b14ce 0x1c644f08a0f169a 0x308e27b8c1c982f 0x305e38c8c171225) (w 0x1b8427d87051459 0x27cc60c84f7144a 0x278453380ed09a2 0x1abc3608a0f0e36)) (q (w 0x26f438c81d51436 0x13ba612c719071e 0x2e842b886190866 0x1644268812f036e) (w 0x28b424c84fb181e 0x1b0435b86af0ee6 0x299c5a688c90e3a 0x1c6c4f081d51436))) (q (q (w 0x30643838719141e 0x2e8639c871913e6 0x1a4427785e9146d 0xb642b88b150d2a) (w 0x2aac0db8417073e 0x1334268816d025e 0x126427d8c0f0b22 0x2dd43b98739145a)) (q (w 0x2e2c3ea8787109e 0x1b0435b86af03f2 0x1c7c4d288c90e3a 0x75450d8a67169a) (w 0xfa4507871b13c2 0x25c44f98ba1126a 0xe7a097c719184a 0x174c07380db178a))))) (q (q (q (q (w 0x1abc32c841f09aa 0x232438f86c10d7e 0x75450d8a67169a 0x1c64507871b13c2) (w 0x4bc51945e9984a 0x4be38c83e90bd2 0x289420b84f70999 0x1c0c34c86e10b82)) (q (w 0xc643ea8787109e 0x13322f4c6c10d5e 0x2e8636086af1846 0x17a2607c59d0bbd) (w 0x30944b882f903fe 0x299c60c871f134a 0xe4c4a989f30e36 0x75450d812f137a))) (q (q (w 0x4be38c89e1141e 0x4bc519841f1741 0x299c5a689f31832 0x1c6c4f081d51436) (w 0x28da097c719141e 0x17fc38186df0c2a 0x1abc32c841f0b96 0x75450d8b4d0d7e)) (q (w 0x17a638c8a0f13c2 0x1c6438387731829 0x305630689f29743 0x1c642f48a331742) (w 0x2e8652488088bd3 0x1eba611c79500f5 0x1c645fc478b8f16 0x75460f8a1a8f5f)))) (q (q (q (w 0x309638c85e9145a 0x7fc4a986191669 0x14c34c89350b82 0x1ea4427812d0e06) (w 0x1f443ea87830f0e 0x23bc60b8c190636 0x25c438f89a505f2 0x13bc219841713e6)) (q (w 0x11bc2c8818f0ae2 0x3dc05b86b70e3a 0x5b43d784cd0842 0x299c2f48a2d181a) (w 0x4bc3578b4d0e36 0x309450789e10d82 0x23240ea8a1b018a 0x307c268412f8e32))) (q (q (w 0x299c36086af025e 0x1c6c4f081d51436 0x1c642f48a2d141e 0x13d42ff8c1c825f) (w 0x196420f8bb70b96 0x17a4516812f1466 0x299c5a686bf0d5e 0x1c6c4f081d51436)) (q (w 0x1eaa097c719141e 0x2c6442745e990e2 0x23a3c3c5bd0f07 0xcca16bc2e505ae) (w 0x2b62172c1030dda 0x7e451947ab8466 0x213e5b884be8f5f 0x2bf43e34a678e6a)))))))) (q (q (q (q (q (q (q (w 0x2bf635484be8f8f 0xd2a58cc41b17e9 0xbdc18c4b35844e 0x2dc635084be969b) (w 0x16fa5dbc527097d 0x1a9c39a8bf58f06 0x1acc26b4c178d46 0x34409644cf899e)) (q (w 0xca436484d289af 0xe9c1a74c198dae 0xd2415f8b02983b 0x14cc28e4b038696) (w 0x309617b8334983f 0x309e0968aa50635 0x309a614cac70691 0x20642274c2b81a2))) (q (q (w 0xc6c53284be985b 0x9409c8060985f 0x12cc2b741398142 0x2c22618c4ef09e2) (w 0x194c39f4b0986ae 0x1b2a619c6b70d5a 0x17ca61ac6ef0b5a 0x1e3a61bc6ef0cda)) (q (w 0x1db437e478f90de 0x30ee17c831e9873 0x17c0a0834104f1 0xf6c04782ef0376) (w 0x19bc2fa4c3d87ba 0x30fe35686b10472 0x310636682170b99 0x19e2621c62d0515)))) (q (q (q (w 0x2aea622c5a50b4e 0x2e0c3994c478d3a 0x2e0e18d86970fa6 0x31263b68c470e02) (w 0x19b45e084990d15 0x26ac30389b90b4a 0x18cc31e89bd136e 0x1c0c39a87630bfe)) (q (w 0x12fc34d86a10e02 0x21c4422887d1052 0x26bc4d487d30fae 0x34462489b5114e) (w 0xbbc0474c4b8a3e 0x160c2b386710d2a 0x1bcc1ea875b0eb2 0x1c043b189bd0e4a))) (q (q (w 0x26dc48e86330c36 0x7d44c78a6712ea 0x1a8c35482f703fe 0xc6c1908a930d3a) (w 0x26bc45389b51896 0x312e28f80d11892 0xf0439286f316c1 0x246c49a8919011e)) (q (w 0xbc416f8491112a 0x2d8634a868b05da 0x264639289911481 0x1ab437985cd130d) (w 0x22940474c4d8d72 0x19c41e283cf189f 0x264462687570eb6 0x31461768404989b))))) (q (q (q (q (w 0x24d41e08c5386ae 0x313446489a5131a 0x127c2c684990b06 0x1d8c2ff8b610916) (w 0x299c31987010e06 0xbdc0f681ff03ea 0x2a4c34e86a30d52 0x2d8628f831b0642)) (q (w 0x22dc626cb8d0d29 0x123c2c185630ace 0x315e2d28c3698ab 0x10c44f486071442) (w 0x287c4e688b713f6 0x19b43ab4c598bfe 0x10442198a4118b7 0x162c27684e9008a))) (q (q (w 0x3176378848b0932 0x24bc4f6860b145d 0x1d6c35f86af0b96 0x1bc42ff808f079e) (w 0x11402484f28c17 0xb7c248866d0c16 0x1a5434582ed05e2 0x17fc62c86f118ba)) (q (w 0x182e2ff841718aa 0x3f434a858b09d9 0x28dc09482ed0dea 0x184c303843b126a) (w 0x128c26187a913e6 0x21ec34d87030bfe 0x12fc2528a250fa2 0x3443eb88451052)))) (q (q (q (w 0x15946264c558a3e 0x23245128c550b06 0x18cc31e860b141e 0x1c0c39a87630bfe) (w 0x1a6c35084a50e02 0x20a426184bf0946 0x1f5c438884510fa 0x34428f8b610fa6)) (q (w 0x2d863b18baa8c17 0x2e0e380869d1705 0x313634e869b185d 0x15345c684710d29) (w 0x28a262ac5690ad6 0xbb4336892d0c12 0x31662ff86950d16 0x19b45148be713d5))) (q (q (w 0x31642388a410eae 0x287431986f118aa 0x17fc35084a50e6a 0x21f44148703097e) (w 0x1f4c3eb8871108a 0x22ec4e884b90e5a 0x147c5b08a2d13fe 0xdec0cc81d098ab)) (q (w 0x1d6c53a8349080a 0x18cc37982ed06ae 0x289c49683bf0e4a 0x7d44ce8a67130a) (w 0x1aa417b81ed03fe 0xc8454982f50d46 0x2d845168c550636 0x182c28f8c4d1892)))))) (q (q (q (q (q (w 0x74609080d11896 0xd342fc81110861 0x182e30b823b0b4a 0x4343ad850b0ad9) (w 0xd1c1a686c30222 0x5cc0a04a678de6 0x10141858265074a 0x23c08681b50692)) (q (w 0x1bcc5e38a67046e 0x153a53ac3610796 0x31422a7c55308aa 0x1cb425c854f037a) (w 0xa5c5a6455386c2 0x21f43e7836d0e6a 0x1f6c43888870fd2 0x50407e83330fbe))) (q (q (w 0x23c388805f02e6 0xf141e683cf133a 0x1b8c17b8553074e 0xc5c1b08a75130a) (w 0x27fc45d82910a3e 0x1cb425c854f037a 0x19b430a8ac48aa7 0x18f43778a270fd3)) (q (w 0x1bac39a82271452 0x21c43ed887d0662 0x1b8c3e787d3110e 0x261417f871117b2) (w 0xe9c1e283cb133a 0x28a437787e8958b 0xcc437582270fd3 0x15ac27e81449897)))) (q (q (q (w 0x28a262ac75f0332 0x1a143368c591796 0x18243814bcb858e 0x31543778a2918bb) (w 0x2e3425c86e31796 0x2f2e4ff88bb080a 0x89c0a0804b04a9 0x2f2c4c28a67021a)) (q (w 0x21f439a8633171a 0x1f4c43d88710f86 0x26743888bd90fa2 0x1014163837b02e6) (w 0x153c0de89ff1176 0x2b140fa872d0972 0x299e28f8553125a 0x1fa25e5c4710941))) (q (q (w 0x1c0a115c2270456 0x142c2a6847118b2 0x5ac0ce47e98972 0x12e42a781bd0fd2) (w 0xbdc115833501fa 0x2f2c34847e98dc6 0x9625e5c08f0ce2 0x11c40568c590096)) (q (w 0x206422785030a9a 0x24403d879d0fe2 0x5d44ce83b71796 0x18e43f48b8d06f6) (w 0x273c45c86330c82 0x6f44ff88bb13fa 0x2b1439684b90a9e 0x1f4443d87c30a3e))))) (q (q (q (q (w 0x312c1158335030e 0x1f3c44387db0dc6 0x261417b81f5169a 0x154c4968a6706b2) (w 0x1c441bd899c8457 0x8ac51346418e6a 0x12e42a786410c7a 0x21c443e851f0e5a)) (q (w 0xd644c28b4d0fa6 0x154c49681f514ce 0x8ae0e889b511ce 0x21f455d86970e65) (w 0x2a8c2a9c7d310e2 0xc62320c76d188e 0x154e3b68c470aa6 0x2d1408582170031))) (q (q (w 0xbac02f814104f6 0x8e433b85f48f3b 0x114c22e854c8fa3 0x1fa625284de8fb7) (w 0x173a40cc6e31575 0x12f22eac5d50d62 0x154a4ffc7330d42 0x2b164db8a6783fe)) (q (w 0x280c53a8819130d 0xc5c533892f117a 0x1cb428f86410522 0x29d453388e894eb) (w 0x147c11581d1158a 0x2904285875c94cf 0xf34338864f0a9a 0x2384176808f1796)))) (q (q (q (w 0x6c40de88cd111a 0x15363ed854f0382 0xd5c53ac81911a5 0xf2c53a4ac5880a) (w 0x29d646682ed158a 0x2b16248848b0d25 0x1e742d28431186d 0xf2c1e6808f14b6)) (q (w 0x2b141b08405079e 0x5023cec2ed0c36 0x1e7452dc0450086 0x24623cec36102e6) (w 0x311e1e58bcb9032 0x10145e5c3591795 0x2f2e3208bca9897 0x5140ce856b09f9))) (q (q (w 0x5cc40c8919021a 0x312c5c68bcb02d6 0x1e744938895188e 0x19042a7854d14ea) (w 0x1cb425c87db0a3e 0x2b1c07181408a9b 0x4341a6834904ca 0xbbc16e808f07ba)) (q (w 0x2aea53ac6f306b6 0x182c4dc8bcb8dbe 0x182e1ad88a7135e 0x35c02f8b450031) (w 0xf7461e808f01c6 0x229c4d7860b07b6 0x182e379835b0c36 0xbbc16e8b7f14e9))))))) (q (q (q (q (q (q (w 0x182e45389af0c16 0x2474305881912e9 0x1f6c533854d11ae 0x1cb42a7822b0c82) (w 0x8ae0e8851f0972 0x26ac5e086071371 0x229c4d789a90b4e 0x18344d5454d8bfe)) (q (w 0x1c0c2a689b70c17 0x8ac2a0853108c6 0x153637189af1352 0x23ea2a8c4570aa1) (w 0x296a2a6c9750a9a 0xf3c1d2808f02e6 0xd8420283c5079a 0x118c29888ca8fb7))) (q (q (w 0x2d1c3ae8a5b8cd2 0x1f6c46d888d1482 0x127c2c684990b06 0xbb439683170916) (w 0x29042a083a48b1b 0x1adc3ae4a678e4a 0x11ec52d475d8ebe 0x1b8c52286950d26)) (q (w 0xbb446d88e111a6 0x2b23afc2910b1a 0x1e7432f4a5b80be 0x124422d89c50d22) (w 0x15040ba8a5b0fb6 0xd8420283c5074a 0xbb42c6875f0396 0xa4439683170a9a)))) (q (q (q (w 0x5222c6c22b03a2 0x159c04780450086 0x1d6a3afc597091e 0x12640478a4107b6) (w 0x13742aa8597093e 0x12fc41088871056 0x44408689b3094a 0x52c0a480c501fa)) (q (w 0x229c4d789a90de6 0xf6c1ee808e8f3b 0xd1c0848b1e8fb7 0x17456387db0692) (w 0x20ae1ad86f300be 0x1b0c047810d0691 0x1f6c3ae875b0ce2 0xd0413849c58de6))) (q (q (w 0x1c4015802d0282 0x1d5c33484630a62 0x296c23e8a410eb6 0x162c2c089c505de) (w 0xd6c379851f0f3a 0x26a44d788a71056 0x16140e489c48f3b 0x26bc1ad82910f3a)) (q (w 0x1b241a5479d914e 0x158c088823b09da 0x1b7c4d989b909f2 0xd6c379879d0dc2) (w 0x72c1e58c508f3b 0x2bea3cec35b0f3a 0x159c202882b85d6 0x299c3ad49c58b0a))))) (q (q (q (q (w 0xf2c1ab89c514eb 0x236c46b888d11c2 0xc5c2c686f30f3a 0x8ac0e882910e5a) (w 0x118c2a088ca8b1b 0x142c53387590cd2 0x236c148872d062e 0x23841e58a7511c2)) (q (w 0x1cb418b88db11ae 0x1bcc11581d10522 0xddc005828a8f3b 0x154405c80fb0616) (w 0x5240b980b7074a 0xadc3af80a30296 0x1d642c185810ace 0x72c20286f30eb6))) (q (q (w 0x2e3205cc3cb06b2 0x1cb418b8a671152 0x123c3ae42b78522 0xd2408682b70922) (w 0xf2c20280b90d86 0x1cb418b81cb06b2 0x2e637982910972 0x26e415bcbe71355)) (q (w 0x26dc2e583778c2a 0x21c443e87350c7a 0x11d423d8bd90fa6 0x1c243928a41131e) (w 0x26a428f86bf0d5e 0x15462c6891d135e 0x19a4231854111f5 0x1d6428589af1352)))) (q (q (q (w 0x2e42a886f30eb6 0x26e22a8c22b0f3a 0x17fc304868b0cda 0x19b453e89b88ebf) (w 0x23841bb868a91c3 0x18f44db849f0ebe 0x21c443e87350c66 0x263c3888bd90fa6)) (q (w 0x147c2a883d50fb6 0x2e448e88a7135e 0x2e62c6822b0f3a 0xdde38186131355) (w 0x22b22a6c0b90a99 0x1d722a8c8950c26 0x2e343afcb470ace 0x17fc34982f10aa2))) (q (q (w 0x249c30989e48f3b 0x2d1c3ae479d8f3a 0x122c24f85830aa2 0x2a9c491479d8f3a) (w 0x184c5f3893091c3 0x1e7433688e191c2 0x271630988dc8f3b 0x29d64908abd11e1)) (q (w 0x2f9c38186e31311 0x2a9c5e8897a954f 0x2bee3608756954f 0x1a4258fc2f71545) (w 0x2dfe2c18567171a 0x2f02553c79d154d 0x10442468bb30932 0x16942fa8c37008e)))))) (q (q (q (q (q (w 0x30f633686ef0c2a 0x311e02380490bf5 0x312e0ff81f5125d 0x18f460b87850631) (w 0x30f46258bd1130e 0x16343ce851f154e 0x2e6115854d0172 0x23a115c6130e05)) (q (w 0x19722a6c3c9078e 0x2b1c1a5458d8dba 0x1e1601880fa8cbb 0x1e760de81cb0a9d) (w 0x1a5423d862308c5 0x4240a04aa78d26 0xd640888144982f 0x28944c680c517ba))) (q (q (w 0x72c37086e3189a 0x8ac3b1876d145a 0x5d424f8a5a97bb 0xf1c1e483a5011e) (w 0x312e17681cb077e 0x21c4346887d1539 0xccc1f387df0586 0x1c440a280fd032e)) (q (w 0x5cc55389a50b16 0x283c28f853106f6 0x72c20283a713c2 0xb403847df931a) (w 0x127c52d827b08fa 0x1f7c1d283c100be 0xd8417684051896 0x1cb450788c90396)))) (q (q (q (w 0x263437182f7148a 0xd8417684051896 0x27cc0e58bdd126a 0x28b450788c911de) (w 0x1cb418b876d0ec6 0x19723efc2910a3e 0x8ec51e811100ba 0x1b6c370858d144a)) (q (w 0x2d0232ec8c913c2 0x2a761a48347021a 0x28dc553c6070df9 0x153454e86f71683) (w 0x283c02f805d158e 0xbb432e88c913c2 0x2f7451e8b4097bb 0xd6449a82ed0cba))) (q (q (w 0x27cc5ad898d16ea 0x19765b087df11de 0x19743efcb611379 0x1a5205cc0b903a2) (w 0x16942e741d18ca2 0x42c27645cf8422 0x1a9425d85c08cbb 0xc743e382568977)) (q (w 0x35c08381449683 0x2f763078702820f 0x19243484c4b8dc6 0x19b43494c558cd2) (w 0x1d1e385874698b3 0x260a62fc6570d21 0x1c04630c6e10dc6 0x2fde36e8bf698c7))))) (q (q (q (q (w 0x252a5cbc66d172d 0x1e62632c9391032 0x1c2c399479990c2 0x13ac35d84f090c3) (w 0x13c6339875889d7 0x319e040807f07cd 0x31a632882110ba9 0x1eda635c6f51595)) (q (w 0x26d23dbc79310e6 0x248a636c9751032 0x1edc03d4c6f8c1a 0x12e41c8854e8f6f) (w 0x31c6336868c8a9f 0x153a639c6510ba9 0x9e22a7cc6d0e5a 0x153c6324c6d844e))) (q (q (w 0x2d6c4ba454f8172 0x31d6319869098cb 0x17fc4c485ab1781 0x2d843838be7131a) (w 0x25ec4bf88a112f2 0x25fc4bc8541157a 0x2f062a78b5b11ee 0x291a63bc0d11705)) (q (w 0x247263cc6690c92 0x2af463c8af10456 0x23ec37189af1352 0x2e44ba89ab137a) (w 0x2f065e087630a9e 0x1b2a63cc49f18a9 0xe4456f4c7b83ce 0x2d844a94bc19782)))) (q (q (q (w 0x31fe306870298fb 0x25043228c81929a 0xbc424f86909907 0x2dfc3ae8b47190b) (w 0x2d844a986691906 0x24e43718899127a 0x2f044a2893f157a 0x2f04479854f0172)) (q (w 0x105c639454f8172 0x17fc54284bd136e 0x154c383869b03da 0x21c441282f91576) (w 0x154e3b68b1d10fa 0x26d428f8385131e 0x2a160688c48904b 0x2dfe238847b0d21))) (q (q (w 0x23a2412c3911049 0x1f6a5e0c8cd03f2 0x7b41504c7398f2 0x1f641b6831904fa) (w 0xbe444387fd0fca 0x1ccc4c788771106 0x1d8c385838502ea 0x147c3248c73137a)) (q (w 0x26bc4d48abd114e 0x31e6412854f074e 0x2904641c6690eb1 0x1d8c643c9bd0de6) (w 0x26f2644c9af1352 0x18b43178b611622 0x1f6418c81ed0542 0xbe458e88830ffa))))))))) (q (q (q (q (q (q (q (q (w 0x32241c28175131e 0x15042a7851f0c92 0x20944d789a9157a 0x1f6c3ef42a198f2) (w 0xba445389af0a9e 0x2d8464342a18542 0x26a455e82a10a82 0xa862a78825135e)) (q (w 0xd123ecc997189d 0x23c1858045008e 0x44427548258fb2 0xa861c882a09623) (w 0x1a42427c84f0e65 0x3ec0a04c4f8ce2 0x3c02280070086 0x31e6361834681f7))) (q (q (w 0x11c46486f3069d 0x2bf418d4c87808a 0x143c285875a95fb 0x1be408b83489917) (w 0xa861508ade991b 0x1f2c0a780030509 0x1ec3ca88750f62 0x188415581850a12)) (q (w 0x2df41b787450e8e 0x21dc44387e5110a 0x1d8c36e82f9163a 0x254c49d80910e16) (w 0xe9c1e583bf0a9a 0x251444c8943112e 0x99456383448007 0x23c086814100ba)))) (q (q (q (w 0x6161ac82eb05b6 0x672142cb751281 0x2e3408681450b02 0x61414289148557) (w 0x251439684b90f3a 0x252a0c2c93f1132 0x5cc0c2876d0556 0x1e741ac840502d6)) (q (w 0x251444c84b90e5a 0x2af20c2c51f0006 0x252c3798a671906 0xc5c5b08c4912a6) (w 0x251449f851f0e5a 0xaae2ff8706850b 0x61446780d10509 0x1c2001c51f0006))) (q (q (w 0x296c0a5847d0056 0xc479402b80be 0x2e42a782a1127a 0x204c43a885e8007) (w 0xf8205cc44f0cc6 0x1eca0c2c3e30112 0xa160a780050ef2 0x26dc33686510d19)) (q (w 0x17fc5f3860d1372 0x1d8c4de89ab0e06 0xa864ba86e318ca 0x2bc41f0c3771239) (w 0x25d437182910542 0xba416c808e8543 0x153e443886687c7 0x1de62b184ff0b31))))) (q (q (q (q (w 0x154a3cac38511f5 0x317c23145538a4e 0x31cc543855f0eaa 0x20403f849f07ca) (w 0x1ec65d589bc8f3b 0x26a4001879d0fb6 0x26d415088a7135e 0x1f2e3ca898f0aa6)) (q (w 0x1b04409cb1b069d 0x158c57984eb0d92 0x26cc4dc811109f2 0x1b7437086df137a) (w 0x217432148678db6 0x113e227881110e6 0x1f2c321c8670e01 0x263c2a989b50542))) (q (q (w 0x2dcc47d47cb8f2a 0x1e544c787cb0aa6 0x1e763ce87da8f97 0x2904231855f0eb5) (w 0x26d44d789a91912 0x1d8c4de86f30eda 0x4dc09f8c289023 0x1ac056413f80b2)) (q (w 0x159c338808f027e 0x195c2ca85990d22 0x26a43ce88110932 0x1db44da88a7135e) (w 0x1ae3b189bd0de6 0x19c4408849918bd 0x1ac0e48aab0fb6 0x1db43b189b5137a)))) (q (q (q (w 0x26bc00187950f96 0x26f2035c2a1114e 0x1c044da86dd0f3a 0xc1c2898f0aa6) (w 0xa8445389af1352 0x1f2e08a8348827f 0x172c5e283670d6a 0x26dc2ea85cf0b4a)) (q (w 0x2f6c31984170b6e 0x26e443e88290e62 0x1b7c43888451366 0x17fc36d869b0dc2) (w 0x1c1c38087d30fae 0xe144c787111526 0x26a418b88fb027e 0x235c06882a1114e))) (q (q (w 0xf543ce413f80d6 0x12643bc85948f3b 0x26d44de879d1022 0x12e409f876d0ec6) (w 0x229c4d789a90006 0x1ec2035c06b0542 0x26f209fc2a107aa 0x26d436e81c30fb6)) (q (w 0x4fc4c785530e02 0x1ac15088a7135e 0x1afc2fa413f91f6 0x90433b87610ef3) (w 0x26f44d989b90ac6 0x1b8436f85ff147e 0x1c1c4da86db0dba 0x1e544c785530e02)))))) (q (q (q (q (q (w 0x229c4d788fb027e 0x23ea09fc06b0542 0x229c4d787db0386 0x19c451f88fa8f2b) (w 0x204432b84990d22 0x1d8c4da89bd0f2a 0x26bc035813f0eda 0xf8a035c2a1114e)) (q (w 0x229c4d787df07ba 0x7aa09fc06b0542 0xa742ea47958b52 0x18cc20b85b7136e) (w 0x21f441487310982 0x1f5c34d8871108a 0xc6c38085ff0fa6 0x190c46b80d10e0e))) (q (q (w 0x1ac1508553136a 0x263c38882f9027e 0x2c1209fc8fb070a 0xd9c5814553814e) (w 0x1a142ca8aab0316 0x159c3ad875d0d86 0xb641f186f30fb6 0x26d457889bd05d2)) (q (w 0x1ac09f876d0ec6 0xc5c4d788a70542 0x1f92035c2910006 0xdbc3e7813f910e) (w 0xb6630786fe8543 0x1d82321c7fd0fd9 0x183c59d479d8aaa 0x1ae1c8806a8f63)))) (q (q (q (w 0x123e9c05b04e1 0x1c943b040058eee 0x1e6403d47778de6 0x129408184dc8f33) (w 0x1ae0358ade8fbf 0x10123f2c5630b25 0x2dc439947ed8796 0x268430389929023)) (q (w 0x21760228ac89053 0x310a09cc0430271 0x10442194867857a 0x19e624886788867) (w 0x15b2218c4110861 0x123c2b8456d891e 0x16c620a85b08ae3 0x109a438c41514e5))) (q (q (w 0x123c2b74427881e 0x92602382488adf 0x912121c0470485 0x11c1234245808e) (w 0x476022811c848f 0x47a08cc0450231 0x11408d411f808a 0x128624584a08237)) (q (w 0x182032c04300c9 0x10c03140618086 0x1096207842480c7 0x1dd2442c6cf1785) (w 0xf543bb4775891e 0x221e2488c448eef 0x86a44bc619187d 0xf4082421b8daa))))) (q (q (q (q (w 0x125e2418496820b 0x10ba216c0410859 0xec02a442f8082 0x156e243855a80ab) (w 0x198a2acc4870ab1 0x101c20e46638912 0x12562418494883b 0x168a332c4890cc9)) (q (w 0xfc117440d881a 0x8be1ab8afe807f 0x2e222d1c2ff16d9 0x12bc60f493b8c02) (w 0x173e30b85ce9287 0x29d23e8c6ef0fa1 0x6bc0834a41924e 0x297e20a8a5e820f))) (q (q (w 0x15a533c5391819 0x122405c40578076 0x29ce3738a788173 0x2a7253ac00d17ad) (w 0x1e5c03d4a7986b6 0x1e4e3c9807a8f2f 0x103203dc79b00f5 0x21a4355440d908e)) (q (w 0x211e43686aa8f37 0x202a355c86b0d55 0x219442d480b90ca 0x2036422880c90b7) (w 0x1f9a418c8451061 0x21ec3cd47e790f6 0x1f263fe87c88f37 0x123c9c8730f25)))) (q (q (q (w 0x21d45b1400590ea 0x200e43788028ffb 0x1ef23d1c86f0f45 0x20f441d47bd90de) (w 0x1ee41e807a9077 0x1f023c8c7f10f21 0x105400c47c18fe2 0x103e2078018882b)) (q (w 0x62229c4530031 0x104400c44138826 0x117622e80188823 0x623f8c9c30031) (w 0x24fc00c483d9382 0x21964908018908b 0x62434c9e10031 0x23fc00c486b93aa))) (q (q (w 0x21be4ec801890db 0x62439c9cd0031 0x26a400c487592ba 0x23fe4bc801890f7) (w 0x6246dc8db0031 0x274400c492193ba 0x5600a84628033 0x118a006c00d08c5)) (q (w 0x22a42314017802e 0x10b6204842c88c7 0x10b2204c409085d 0x1214204442d890a) (w 0x10be24684328813 0x1042218c48d0861 0x22bc3f844118092 0x118e45884628867))))))) (q (q (q (q (q (q (w 0x20f23f8c71d1285 0x2264422483d915a 0x219644a8864908b 0x21aa434c8c910d1) (w 0x2244436486b917a 0x21be460886e90db 0x2722439c8b710e5 0x227443a48919166)) (q (w 0x21ee453887a90eb 0x236a44cc8a111fd 0x231449048a9911a 0x6645d80189163) (w 0x2aa23efc6ed0fbd 0x103c26a48b3879a 0x23fe00a889091b7 0x17de2fb86b90bf5))) (q (q (w 0xcca2fdc2f70661 0x1b2426a492185ee 0x1b04269493f8d6a 0x1b4c2e949438d5e) (w 0x25e602d80ac92bb 0x1b742c6823f10d1 0x11ec23b84d49353 0xbec17e877a9383)) (q (w 0xc2c1ea8b2285f7 0x1b4c2d386ca9387 0x13b437a842e9393 0x29243ee49cd89d6) (w 0xbdc490831b13a3 0x19cc2d5863093ab 0x50c133814493b3 0x278624f869493bb)))) (q (q (q (w 0x29c254ec49f0b31 0x2aa64e789fd1172 0x2af635786c109a1 0x2b0e36d8ac318c1) (w 0x2b1e0c880bb023d 0x2b26513860f1259 0x1092373c6e70661 0x2bc62e885cd08ee)) (q (w 0x21b247fc01711fd 0x2b9a57fc017002a 0xfc2582c017002a 0x5c4224b1b859e) (w 0x5c2094b23802a 0x13b402484b3096a 0x34418d4b6389d6 0x54006887a96db))) (q (q (w 0x3443a4b73802e 0x12fa5c4c017002a 0x544354bc38952 0x2c8e0068b22978b) (w 0x2c125ebc9450ca6 0x15d425f4b05801a 0x14443d68a950fbe 0x40c25287cf0fae)) (q (w 0x303620d85c08aeb 0x1e9a60fc2bf0489 0x5444c47a78a22 0x30a64bf8017001a) (w 0x4a261fc0b70235 0x7dc2df4c4381fa 0x2e264b18b88988b 0x1704624c84b1011))))) (q (q (q (q (w 0x18142df4c73887e 0x2bbc1f94c898b3a 0x2cf659e8a92991f 0x324601e803b0251) (w 0x2c8a649c4990d29 0x1c6c38e85cb08de 0x193434a873f0d7e 0x3457f4c95928a)) (q (w 0x2dce4d78b7295ff 0x2a5418e86a917b5 0x170442988511572 0x23fe00688fe992f) (w 0x3400b801510c9 0x12ec2a74c99924e 0x1d0a0f8c1f10b3e 0x6b22cfc489090e))) (q (q (w 0x34454947438f6e 0x129c28284be9937 0x327e1298b3c993b 0x328617c81a71856) (w 0xb3616683ab07e1 0x402681050251 0x1e643ff87a5083a 0xfca000cc910f26)) (q (w 0x1562026c1a1075a 0x2b440a747ff993a 0x1e8605a81050f42 0x2bd425f84690a55) (w 0x20cc41c8559094a 0x156664e87930f32 0x1e4e3be88350a55 0x11a625f84690981)))) (q (q (q (w 0x12fe24184870af9 0x20ce20984150d95 0xe661cc839b11e5 0x23ea41cc60f0e0d) (w 0x4aa64ec38f0736 0x2c6a651c03d0076 0x11a43c943af875e 0x32961cd88f88f27)) (q (w 0x2432653c6e312a9 0x32544a64ca98c9a 0x253264ac2c7059e 0x2d544fc4cab8c9a) (w 0x32b61d389fd141a 0xe6c383860f1951 0x32be0ea86d10e7e 0x32c6307861313d9))) (q (q (w 0x19344b54cb38e0e 0x2c6c6568000996b 0x2cf40d081a5059a 0x32ac2ff8c951942) (w 0x29243fa87d70f5a 0x75439f86551936 0x32561ca8ade8003 0x2f6c234800116ae)) (q (w 0x1a6c37086e3152a 0x32d464d87010fae 0x183c65781d50e7e 0x1b344f640018c26) (w 0x1c1c30786130002 0x1cfc1cd8ca88003 0x32d45924ca18da2 0x1c1c3078ca112d6)))))) (q (q (q (q (q (w 0x60ea800101a2 0x194c00b800d1789 0x3f459a4b259406 0x12642ca4b3584b2) (w 0x32863298b72978b 0x2c92654c2d104b5 0x2eac0004b258c9a 0x2ebc41c899e8003)) (q (w 0x32ac5d5812e9957 0xe6c46540018002 0x183c5d788e89957 0x1bfa656c1d50e0e) (w 0x27146568caf8dba 0x27dc47f40018002 0x27de0d383f291ff 0x279a656c39b120d))) (q (q (w 0x465bc7070c26 0x3400a88b08003 0xcca65cca0b002e 0x1b545184cbb8772) (w 0x2a1c3ed875c997b 0x16a42e94cbf8ac6 0x33062b185948ba7 0x27c2661c66d1469)) (q (w 0x331e3838cc58c26 0xe6c47840018002 0x332e25986ca9993 0x24b2666c3cb16a9) (w 0x1d6465f83a713ee 0x24ac48c89310cda 0x1b8c36f893503aa 0x1fd436d86dd0dc2)))) (q (q (q (w 0x225464d8a490e02 0x2e4c49849f7924e 0x1b7c49a81d51232 0x1c0436d86dd0dc6) (w 0x332448b89f7123a 0x246c49488cd1266 0x1b8c4bd40018002 0x102c20384bc93ef)) (q (w 0x332618488989727 0x333e24184870af1 0x242c06e80ef0031 0xe341c588f299a3) (w 0x2d761e58b5c99a7 0x335648583971295 0xb4e16981a507e9 0x1ee03d87cd05a9))) (q (q (w 0x17d20f7c1ef0009 0xb5637b85ad047e 0x32fa3e6c56318b5 0x23f456d4cd78cda) (w 0x1c843ab488f911e 0x1a942f148fd8cd2 0xbfc0808cba99b3 0x336e0bd836e9977)) (q (w 0x224220ec8010839 0x241a400c0ef01ba 0x336c1f94cdd871a 0x119c24a4cdf875a) (w 0x69c293857f097a 0x33862d2821a892b 0x69c24a8ca31035 0x261a169c2d3009a))))) (q (q (q (q (w 0x2b245198a1f19ae 0x1b7450188bd145e 0x12f224ac6e30dc2 0x1c0240dc87d16de) (w 0x12543804cd793ee 0x338e36e89f2892b 0xb341694ce58e02 0x2dbc441878b0ff6)) (q (w 0x22044218ccf10fa 0x26ac29387110e66 0x1c0434d8adf071a 0x184c304849505a7) (w 0x32fc4f44ccf8c1e 0x19b461b8c47091a 0x27dc4f588e10b4a 0x27de2ff86db0dc2))) (q (q (w 0x333c67286130e02 0x4383861305a6 0x311e1c68ade85a7 0x1c1c30982d311b9) (w 0xb4e383861313ce 0x27de38089f719c5 0x257c542c5271509 0x333c4fb8494999f)) (q (w 0x237430786090c26 0x416989e70c26 0x184c4c987070c26 0xedc3cb40018e0e) (w 0x149c54742d38772 0x125641887e08773 0x129c291881b0e65 0x16f435284bc9037)))) (q (q (q (w 0x1d724fbc41b0c22 0xb041214a8f89ca 0x311631e8c44999f 0x30b40f881fb0efd) (w 0x1aa434d84a90976 0x206c25e863b0c6a 0x106c3088bed13ee 0x21f44268b6f10ee)) (q (w 0xc620f8c5270e66 0x19b454741fb952e 0x21fc39844bb98ae 0x18ee622863d14da) (w 0x1d6240dc6610bbd 0x2b4c39b484d8cea 0x27de3798c8290ff 0x317a569c563156d))) (q (q (w 0x103a174c2e9093a 0xd2a5f6c30d061e 0x2e9a62fc30306aa 0x15341a383490482) (w 0x11d455e4ba786b2 0x157c2c94c839286 0x79c1214ce58a5a 0x33a605e811e99cf)) (q (w 0x33ae29c84990b31 0x1344676c033084d 0x325a678c4cd19df 0x2cfc18e4c9783f2) (w 0x325c35386a5167f 0xc2c5a14c9783f2 0x2e7e1778b9e9687 0x1f7a145c1e50515)))))))) (q (q (q (q (q (q (q (w 0x2cfa24ac2e5092a 0x2f6a00ec01d003e 0x2924531831d0046 0x33400e812d0f52) (w 0x7e15c828a803b 0x8e1f98aef1935 0x103a145c1a71855 0x186c59b4b3f8846)) (q (w 0x30ae0978bae966f 0x2cfa679c5a50bf1 0xca460c8309060e 0x82410e845e967f) (w 0x206e40d87569833 0x33d618383530f55 0x137626e87a7024d 0x1f3a67bc0310ba1))) (q (q (w 0x34464b4cf98a9e 0x16f458584bc992f 0x33ee06889d49617 0x4a267eca631059) (w 0x178a56ec33515ba 0x216c2e0843f049a 0x20b4417884b1016 0x1092126c6030b3a)) (q (w 0x7e4644480b806a 0x134c0148146905f 0x16ac3654c8981d6 0x340635285de99ff) (w 0x201a681c4ad0999 0x129426d4d0590aa 0x208e41184bc9a0f 0x3232405c80b0b95)))) (q (q (q (w 0x13bc61886c90336 0x1fe42be4c3189d6 0x19b45c885fc8afb 0x8fc1a747f98dde) (w 0x9da5c8c30d0dee 0x9da684c029006a 0x1cca685c0250062 0x106c64b487990f2)) (q (w 0x343606682fa992f 0x209a40dc5551035 0x298c25e482790b6 0x205242bc85710b7) (w 0x1ccc398846d0a42 0x344635d84d29a1f 0x16f62de8c490879 0x1606480cf0009))) (q (q (w 0x90a56bc0f315ad 0x149c2bd4c49857e 0x4640cb875a8af7 0x13a427586c1096a) (w 0x7b42e84d138ac6 0x87423784249a2b 0x19442e585cd0d2a 0x2acc5b64d1785ce)) (q (w 0x346608182f701a2 0xfd21dac7650769 0x1cc23b2c1a70ee2 0x1a3231cc70d0c72) (w 0x323c18d4d1b85c6 0x1d72091c123024a 0x1d7a092c4051656 0x1a0e1788b8d0d06))))) (q (q (q (q (w 0x1d7e2eb882914f9 0x12643708a451765 0x1d642b189911336 0x19b44cb88a50eba) (w 0x17fc5e848298dde 0x2d1c4b9849f1766 0x1d7c4d088290796 0x1db44ce8997114a)) (q (w 0x1d8c4d2876f131e 0x2a7c2c48c4e8ebf 0x1d72092c405024a 0x2a7c33886910b12) (w 0x127c2b3808e8b13 0x300a414c6910eba 0x182437f48a58bfe 0x66c3ac49918dbe))) (q (q (w 0x2cae33686ef0eae 0x23a62bc61518ad 0x1b3459b41b18362 0x8ec309891a966f) (w 0x323e2ff85f51326 0x347633385ab0be9 0x33820d8c1c10361 0x1b342e54ce18c2a)) (q (w 0x1854690c5a51a3f 0x2c9e3778b269a47 0x30761f980fd1839 0x2982692c6f109d1) (w 0x1ef43cb4a618d9e 0x105c58683208f7b 0x2c3626884cd018a 0x349e0a5818b028d)))) (q (q (q (w 0x34a61ad810d0291 0x292418d869d0e01 0xd6c5964d2b8fea 0x19dc1e68758965b) (w 0x34be3348b129a5b 0x34b25d3c6f7174d 0x2fd45904d2d8dde 0x1be427b8ace9a63)) (q (w 0x4341a64d338222 0xbac16d854d011e 0x18d4398434d86c2 0xc5441946358e1a) (w 0x34d600a800d08c6 0x34de00a800d01ed 0x46269ac0171a69 0x1bc427984e909f2))) (q (q (w 0x104c20888730ac6 0x34e62318015002e 0x104402286f114d5 0x13ca535c45d10e6) (w 0x123c24886f115f6 0x1bc46654afb891a 0xa8418c4ccb8e46 0xd1269dc2f90e22)) (q (w 0x208c2bc4345960e 0x2ebc28f8c2e9047 0x24164828afe960f 0x85c10284110bf1) (w 0xc3c5fd4aff8b4a 0x9cc051827697f7 0x325e3088c969a7b 0xc342084d3f944e)))))) (q (q (q (q (q (w 0x2a5443e88109a83 0x1cca408c7d714aa 0x940a44d438a4e 0x8fc1a54025828a) (w 0x1c8c3ad4d45861a 0x13d456a4d478abe 0x6460c8811a95ab 0x1b6071806d02ed)) (q (w 0xdb40eb82a314e1 0x1d5a0d4c1a907d6 0x1d62151c491091e 0x29c61e683eb8ce2) (w 0x3526021804704f1 0x134426680e1081d 0x1aa4408831e9a97 0x80c1098868863f))) (q (q (w 0x20462da854e8d53 0x6426a6c21704f5 0xc7c42740bb8176 0xc7e11d834a8323) (w 0x135266cccd909bd 0x353e5c780f10d8a 0x1eaa5f0c30d17c1 0x9c13c47ab861a)) (q (w 0xf6c1a34d5184e6 0x3741944d53846e 0x11c1a54d558612 0x11d42134d57808a) (w 0x326acc4d309a2 0x169c6adc5470a6a 0x353e5c784231a9e 0x27fe5318a8b13fd)))) (q (q (q (w 0x357610182130825 0x12c46ae86c90651 0x3586298851c9abf 0x19b421884e50ead) (w 0xc3c08d4d63986e 0x359e41888509acb 0x1aae26f88310d55 0x1a4c23980a90941)) (q (w 0x65c1a34d698d1a 0x18d46874d6b8696 0x12d408a84f28c6b 0x35be20b85d09adb) (w 0x1eaa6b8c42709a9 0x8d42fa47ab8026 0x16c13d4d738b5a 0x2dc20a4d7585d6))) (q (q (w 0x35de26684d10066 0xc2c11b83d1068d 0x34f4030827687a3 0x1534646808e9af3) (w 0x204030822e9af7 0x10c602484309afb 0x9ca56ccd5715b1 0x8dc16d8d7d004e)) (q (w 0x185c6794d7d845e 0x1f4e10787d299e7 0x35fe11d86f719e5 0x360635c86ad0b99) (w 0x144442a8d0109bd 0x167430185be9a03 0x1dc42938c769b07 0x5c00a88689b0b))))) (q (q (q (q (w 0x14e400b4d87941e 0x1e0c39a4d898a5a 0x362e05080628f07 0x3a46c6c2130651) (w 0x9ec15982489b1f 0x12c06281469b23 0x137c21f84c101fa 0x2144288880d152a)) (q (w 0x180c20d85c11092 0x170621584a50b3a 0x106c2f188270981 0x178e2ce84a50856) (w 0x244a3e3c7c70631 0x1f8c4234827837e 0x346c3484785ca 0xb0c3184d87941e))) (q (q (w 0x364e35b86b90576 0x2c12217c049085d 0x25145914b05932e 0x276639089d89647) (w 0x348a400c0f31001 0x1be46b64d238c9a 0x2fee37c8bfa9adb 0x2f5a4d4c9a917ed)) (q (w 0x16946004bd78caa 0x2fce37c8bf29803 0x354a5dfc6f1177d 0x1b3c56a4d538de6) (w 0x2c663018b1895ab 0xf0a170c2e10fa5 0x1bbc5cb47d38dc2 0x35f61ab8d7c972f)))) (q (q (q (w 0x1eaa6a7c6d31a9d 0x185c57f47ab8022 0x2c0e6ab8b0295ff 0x2cfa447c903111d) (w 0x185425d49038da6 0x2cfe0098cf48977 0x352a647c6f7191d 0x1b146bb4cf58dae)) (q (w 0x34063748d009a97 0x1c0a1dcc7710771 0x1ba42e04d778dda 0x358e3778d628b83) (w 0x17da2acc4870ab1 0x17da6cac48d0922 0x2c126cbc0470092 0x2c1639287210e46))) (q (q (w 0x2cfa56ac4ad15a9 0x1ac46a54b3f8022 0x366602f81409a97 0x7fc4a94d9b86c2) (w 0x1b3c299873e9b3b 0x199c3184d9f825e 0x32e2143c2870c92 0x35626d0c6570c92)) (q (w 0x6aa6adc4d11ab6 0x13e42c941ab8f6e 0xd641a447b78ac6 0x193c3228cb89b47) (w 0x2c4c69682429b4b 0x17dc2f986bf0b5a 0x11743954d2d8dde 0xf92395c83308be))))))) (q (q (q (q (q (q (w 0x35ac1a381eb0576 0xc6468686349b4f 0x18d65248a8b0642 0x1e963cc87a50209) (w 0x34363b78c2b1315 0x30a232ec4b50cb9 0x2a5c39a4da98c8e 0x30a254bc7111876)) (q (w 0x173261dc5470a6a 0x19144ae4dab8c8a 0x36be5ba897a9b5b 0xc1c6644db19232) (w 0x36ce336875c9993 0x36d63078c610e05 0x1c026dbc6690eb9 0x1d8c5ba4db98dbe))) (q (q (w 0x36f63b386fe9b77 0x24ea62cc61518b1 0x10bc279493b94da 0x1a4c239868c9b7f) (w 0x370e3928a709b83 0x18e40f9877b1a1d 0x24fe211893e9a1f 0x261a6e2c6c314e1)) (q (w 0x1db441c4dc79072 0x2f0e0648bc29b93 0x12c406f8c3b09a9 0x14cc2a28c289b97) (w 0x1b9e1dd86e69b9b 0x205a6e7c6970e61 0x2cea40bc2090cb6 0x158c2184dd18ed2)))) (q (q (q (w 0x2a9655281269ba7 0x3756494860f1429 0x2f326ebc0031361 0x1f5452a8a6d10fa) (w 0xcdc34e832e979b 0xcde20d8bfe865f 0x2ffe4b5860f122d 0x2e2a541c6011505)) (q (w 0x20be0fc882f14de 0x2b12537c7630dfd 0x2e1a6ecc61b05da 0x27921dac3b5151a) (w 0x1b7c37f89e58c0e 0x1b7c5274a8d8ede 0x377630c8d949bb7 0x24126efc7690dfd))) (q (q (w 0x116422d84510712 0x2dde5bb85be9bc3 0x116c22883951209 0x37445074de388b2) (w 0x124419583df0eba 0x26bc046808b091e 0x377c4d74dd18c02 0xa8a6f2c6010dbe)) (q (w 0x379450742a38de6 0x1ce46e8897f0546 0x1ce66f18ddd140e 0xc6449dc93b0fa9) (w 0x2c946f087389ba3 0x281a39cc45908b6 0x26bc6ee8a8d951a 0x114432f8a0b1bb2))))) (q (q (q (q (w 0x241239cc73908b6 0x116422d84510736 0x25fc1638a729bc7 0x281c30c823b158a) (w 0x89c36e8769149e 0xa8c6f083de949f 0x1244507812f0eba 0x22e046808b091e)) (q (w 0x22c6f18a4f12c5 0x116c22885b30cbe 0x2794503408b87d2 0xed4525897f0476) (w 0x2a321dac76f0dba 0x12341da8a0f18ae 0x369430d8ac5058e 0x116c0458a03164a))) (q (q (w 0x22e39c863308b2 0x258c0ff82f91ba1 0x281c6f08997071e 0x1a4c501865f0c32) (w 0x22c4d782ed1bb2 0x116c24584510922 0x25fa045c9450c66 0x281a1daca070476)) (q (w 0x1b7436f8a0f18ae 0x22c4934451891a 0x1b7c37183b48117 0x122c34985ff0e06) (w 0x1d721dac2e30922 0xed449344598796 0x1dbc59d43b58116 0x377453f8a0688b7)))) (q (q (q (w 0x19445018927076a 0x1144380408b8116 0x317450343b58ec6 0x12341da8a0f18ae) (w 0x22c3268a0b08a2 0x280c3078cae876b 0x27ea228c08b076a 0x90c1a084f31842)) (q (w 0x1afc36285ad0ec2 0x281c61b8d950dde 0x12442288a0f1bb6 0x92c246808d091e) (w 0x22c1da8a030c1e 0x282c32a82f288a3 0x26bc228876f0d26 0x234041848b0922))) (q (q (w 0x1c0a041c08b0496 0x34b4507808d8dba 0x183c125848d0922 0x29f450342f39406) (w 0x20c501860f05e6 0x344a041c08b076a 0xd042fe408b8de2 0x1d741518afb0d7e)) (q (w 0x283c503897f13f6 0x1b7436f86e30dc2 0x123424784910db6 0x20c151c5ff0e06) (w 0xbce17f86e68107 0x2fa21dac5ff1b79 0x124434544518df2 0x20e15180830916)))))) (q (q (q (q (q (w 0xca2151c1090695 0x90a245c30306aa 0x10ac26d41e583ca 0x123e0818cfa891b) (w 0x124606380cd0efd 0x2f6a26dc3a907e1 0x105c68a46e78836 0x249e5ed831d0e73)) (q (w 0x152429985451209 0x151c29a8cb8928b 0x4124b1ca191222 0xcc5f641058f46) (w 0x1f1c12d47a389a2 0xb1c12a47c78d3a 0x1754346822703da 0x185432286671a3a))) (q (q (w 0x28bc64b89ee84ab 0x284464b8a1e92ff 0x2a545db499793d2 0xc744f889eb0fae) (w 0x1a6c34e80d1192e 0x2cd409449af83f2 0x1f5c3ea87ad1816 0x279634e86db063a)) (q (w 0x249a4fdca6516d9 0x203c4048ab914c6 0x249e068869b0d3a 0x7b42218ba10631) (w 0x1a742e585cd082e 0x31420b8b0e9407 0x16ac3938286940f 0x133450384d0850f)))) (q (q (q (w 0x1b2a503c6990d3a 0x26403d4a0b8a2a 0x1ee094812d02fa 0x169457f8a751af1) (w 0x13445978cec825b 0xcc2684a0f899a 0x29943734a4f899a 0x4b630b812c94e7)) (q (w 0x2f3a546c0d117e1 0x29cc5b64ac595fe 0x28fe0418a3e95f7 0x22ca047c083011d) (w 0x20c1e048b38106 0x2cd60418bb28783 0x2aaa54fc083153d 0x20c52f4aab8106))) (q (q (w 0x2e360418b8c94bf 0xf8a581c0831605 0x20c41243e38106 0x29e60418a78904b) (w 0x2d625a3c083168d 0x20c3ed4b598106 0x154e04185528fb7 0x5a2a6c0830a99)) (q (w 0x20c5b140178106 0xb5e04182d696c7 0x3200ac0830029 0x20c65f400d8106) (w 0x2e7e0418b9e9743 0x6c25d3c083174d 0x20c41441b18106 0x1a0e04186829053))))) (q (q (q (w 0x16225d9c0831861 0x20c09245898106 0x2ede0418d4e824b 0x34d25e7c0831af5) (w 0x20c69c4be98106 0x30860418d3697e3 0x36221a6c0830699 0x20c4154c318106)) (q (w 0x20e0418d5a9057 0x2a6e10885a51535 0xc6c50d80c51579 0x220c2878ab916da) (w 0x196c3128dcf1b0e 0x1a7410885cd0c66 0xfca312c6bf0dba 0x32622bec1a70afa))) (q (w 0x124c2be4caf8e46 0x1c8465c457d8d26 0x61c1538056997f 0x344e33685f499db) (w 0x34560fa82cf0f8d 0x696c77107e5 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357348393),(1,995364242830393397),(2,118780098020886115820675078),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,25692699171557228517990405),(15,128654404575399),(17,316938342129080146442427039769),(18,7969822190145161576581),(21,300845505733192607123278528083850012336273),(31,10847144907794660253730),(38,11806492703664504037401),(42,9740061028098951421956),(43,193140408490553001469529890820),(48,83572548509828),(49,92368641532036),(50,92369178460297),(53,779191460716609589),(54,66498483964537087903080581),(61,46524562038892276449043896300011061254),(65,604185469744401222200643002516),(69,77077323008161509486805144),(70,1040488),(71,95668115996806),(75,12101532526851584983057),(92,33551602663466231138893870),(93,117658147291287),(106,207993875130454222513822023684),(125,64079857652130375701569671),(130,14647102133782165250066),(131,7969822189595674222739),(140,819742003801809042),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(145,316932297389261071507968417801),(146,631420754960805335683195863174),(150,4990076947061397710151019712938130),(151,16980598910),(156,10805747849),(159,3383611),(194,1144019871287689398),(200,316950433490340239419535294484),(212,1924905699427054138844654218362020541764606029068599607300),(213,237708063293524588112805756934),(216,869290396399935622),(232,1044961021591421101),(233,1008911880453062808),(234,139105066270805),(242,819750801170038951),(247,973040820109872077192202076164),(248,174245343525658697456788782995672133869574),(253,209460522270756),(269,1044961022799421613),(277,7919444009),(279,8560158545546373832840),(280,70124191579785292424700040),(289,819750800968704162),(290,1035923583082487970),(291,1035927981531660455),(292,1035927981531652258),(294,849262534061933683024857694249),(298,732934860865861594499172868104),(322,222849155601905810708910620676),(323,129208119943341),(325,29319587364910404303265800),(330,517282373208651427079360287327721414344749),(336,11400637310795862392858),(337,74355727132375418844422291),(341,1908864),(347,12885745728),(358,11806492703664504168489),(361,119686534117683002794442758),(362,1071984270166646947),(363,869292046472691846),(364,70376663851049),(368,6789181034780523896965),(370,11437373172956055093273),(372,130855642439825),(377,1396185707433091110),(381,14647012061241271173124),(399,74357461130824696754151574),(407,1396149973036613654),(411,3837377677628094578708),(418,855785096552431766),(422,609124836751509062139663032454),(443,105561035636777),(460,16980025388),(471,96718788507646094385455145),(474,128101628428385),(476,37783433305407044301864985),(480,869299743993495686),(481,7919640641),(488,9076640358562769789097),(496,105564391522368),(497,97318390186118),(501,1148555360443285679),(503,11806208973589176516640),(516,179227241136199),(518,15053020601789300105250),(519,887298196832829572),(520,109412279795844),(521,950348591616016516),(522,1022406185653944452),(526,15052993565896005427204),(530,116561924366468),(531,125358017388676),(534,179226167279687),(535,1884359),(536,1753287),(537,89070240825423),(551,269902968788186869195566759980),(552,7932955736791659724953),(553,923326993851793540),(556,1148548761762930871),(557,68726456590391),(558,986377388634980484),(559,1058434982672908420),(561,128657491853447),(564,1531270608053706772),(581,9002835366218879410324),(582,103367511472574634396368969),(583,35666521794940442994188313),(584,123615100264523036400721926),(586,28412966877252667945926681),(587,1513262256791060496),(592,123159329734800),(605,9408879935014439674046),(607,1585337444088799264),(615,990910679573102740),(619,10330559516384881221640),(621,11806492703664504234032),(622,292182262238213470250569220116),(629,999917878962077846),(632,9408965512754416640190),(648,3383639),(678,869299743725060230),(679,15237560108916392214578),(680,11275395177),(681,105015240040582),(684,56494705077362980072706904352104775686),(685,12913288357932669026334),(694,1008928926708973726),(695,1144037465621479582),(696,1144036915530088606),(698,93393098625440303915671572),(701,106390195055573523063545888),(702,4827787943044784843774397596024857),(708,631420754960805335682658869382),(710,17047535735),(719,14093889002893577470031),(721,1396185707433091094),(727,75566940623006104307515555),(728,1053968771944571042),(734,267426484283635819374929559620),(736,4381456082568430915963916080717860),(743,8707903660212067082409),(745,9003074083389556687011),(746,1062977070777794724),(753,2393581855892634958362446972370964),(756,3449113),(763,1071984270166769830),(765,11437512784544503603238),(773,105560163524672),(786,23204137568304641791608103978063123286343201234969),(794,4649879619237160583707653790321707821538942982),(796,1711438235534450733),(797,316950433490394291414176735273),(800,4612122918172334858281),(801,3547451),(814,9076798002144061104275),(817,1648378493627318318),(818,1648386740300103726),(828,1144045712696983726),(833,9408888940013060235398),(852,9371761233896812986494),(853,302093036513265115335368261654),(883,102762421292397422382063641),(885,11437445230550093021225),(898,64878166155329),(917,42208100642531449852036821725117202564),(924,9003056068993059692581),(929,237708063957665923211175526406),(931,115457138711705835902058558),(942,140203706269886),(943,102263239450682),(946,11806479210458210762777),(954,1004400035360940166),(955,1148548761762881719),(956,9261373541367982907558),(957,14647012050793696116740),(958,14794766178158820032578),(959,15089733908562725355524),(960,15089787958356128956422),(961,1607853794636169308),(962,7822230225905956069522),(963,14056905430107817787460),(964,73753182900152593737392292),(965,3547417),(966,1261083214357930006),(967,3252489),(968,3350793),(969,462804624196584107091685435892277950562324),(970,8449410519962276364451),(971,14610172612439680614406),(972,14794640053176776130566),(973,15385134061506068627506),(974,9408965512754617630815),(975,2555776747748960717202868393869318),(976,3320801272524500590615),(977,4949452702198146668793696557097094),(978,1744480360882367976155257424183302),(979,2810137),(981,74356833941526190025367704),(982,3514649),(983,9371972879432282349605),(984,70375522623529),(987,9408852908468738457753),(990,10883930309550351187974),(992,3350823),(994,3449129),(995,35969380295019720815706120),(996,3547433),(997,74356870862036485904154771),(998,9408965512754148155607),(1000,9408884439714182324393),(1001,6510272577),(1004,837765198806908986),(1005,1148522920622030982),(1007,12617996332616766644249),(1009,3547447),(1010,9408852908468806017184),(1011,3416379),(1012,12618104419007823659030),(1014,9408708773487305949344),(1016,1139532766214004890),(1020,1148544911861596326),(1021,3547457),(1022,14499618272979467206722),(1023,866660789736636187310775582740),(1024,815240603533221972),(1025,3252551),(1029,604186074354943536047022768293),(1030,3514697),(1032,1022575349041126888143673925682),(1033,42374213577181429352155366463240552598),(1034,14610298737421724516418),(1035,73752924623208766164541603),(1036,8389402679),(1037,59488125444868289422899942028556886086),(1041,316941969976585268889523978308),(1042,57430765657768410838335546),(1043,1144038011216011390),(1044,631421359829687627806932320390),(1045,869292046204256390),(1047,3984960646212179370025),(1048,3514711),(1049,619044377583409274917980520580),(1052,8590762025),(1053,3318111),(1054,89070240825416),(1057,3514721),(1058,774708206148550700),(1059,2474746155116667824822939088732185),(1061,3416421),(1062,9408965512754416304303),(1063,38690238463176298757505044),(1066,3383655),(1067,1616842849465811012),(1068,3449191),(1069,1878051627853299780),(1070,100065961246871),(1072,1711438235668815964),(1074,756693807639068712),(1075,131403183644834),(1076,1144003375592931454),(1077,1026909785281298532),(1078,89070912028804),(1079,1035916984536039526),(1080,1053968771944571045),(1081,963859390498111574),(1082,810737003167514676),(1084,38690238463179048140636192),(1085,864780198695960640),(1087,38690238400125902631862304),(1090,1139531116543770772),(1091,1144045712361414830),(1095,47152018080079915230937104),(1096,954852191243370580),(1099,134705677983913),(1100,819744202422255670),(1106,1908823),(1108,729666712316706840),(1112,1134996176338190460),(1113,631419546219453162339865665670),(1133,4949452701291341407418559786696836),(1136,15436415081),(1150,140204243247326),(1151,1053962173800874068),(1153,567041827846105093127747567750),(1154,128657491853468),(1168,11437512784544503603222),(1171,6673516944466717999365989985591321),(1181,1391671665398423588),(1183,8449599694786998206597),(1185,1130522268021588116),(1186,139103926198485),(1198,8707894651364685938852),(1201,1135035763789889620),(1212,62870636635070970534658181),(1215,69521646802552683894218777),(1224,8590778409),(1227,68916667879307814205988889),(1236,1144006124372000887),(1239,623989484036510077620981145625),(1248,9003078578194030895252),(1249,1148520721598988442),(1250,83569930477592),(1252,75566940582470409327886514),(1254,8191327264458147020934),(1256,2548021),(1258,4353710854812477866004),(1260,1148547663124029610),(1262,65288230010875998232559764),(1264,1062977070509195409),(1266,250478231754777859673010491143871401197576),(1275,1148555359705088183),(1277,1535774205734699033),(1279,15385161086951720919108),(1281,332154807046797668252384123417787997003784),(1283,40545916536407217510406637988860043300),(1285,74357940935343790536409266),(1287,626473226745166383068453970130),(1309,10330505466592283009044),(1310,8523224525002375504008),(1311,1013405584475791494),(1312,1053966022695256104),(1313,117108257235016),(1314,1908854),(1315,130857722839158),(1316,3416373),(1317,68727396433985),(1318,1148555358832369736),(1319,9003002018649834406021),(1320,1071984269763879057),(1321,1711438235534458939),(1322,3449141),(1323,2023552),(1324,2023528),(1325,62870636635070971071570060),(1326,130855843790966),(1327,1139540463466602721),(1328,1139548160517742805),(1329,3416405),(1330,2793781),(1331,9261278953679904940192),(1332,169328482099220),(1333,77077212341178725563400278),(1334,3481957),(1335,69827377938536),(1336,1148555360443310255),(1337,93393246190384046278090777),(1338,604184865318429923084078465157),(1339,3383607),(1340,609123930057148854766536884358),(1341,75566940623001157109170323),(1342,852071),(1343,843877),(1344,8590786663),(1345,68726389776449),(1346,563003285439946777),(1347,1013431976714305681),(1348,8707894628272794050705),(1349,3416445),(1350,84628386424216047893815318),(1351,9408911453614627152062),(1352,1715941831134920736),(1353,169328750534676),(1354,3514709),(1355,37782916774040687840886804),(1356,8560118005452541993105),(1357,9003056070092773499049),(1358,1013430876934242449),(1359,1013416030708703366),(1360,1387164214124494893),(1361,1387137825644060713),(1362,1391629878721429524),(1363,70376663867465),(1364,554626153516774707917492453380),(1365,1013405584475758726),(1366,9003002018649833939091),(1367,8389574721),(1368,8389451841),(1369,1391626030229389320),(1370,8818611144054810575008),(1371,9076798002144061595846),(1372,3547445),(1373,8389574753),(1374,1130524467246309524),(1375,75566055071195379099230367),(1376,3449143),(1377,8191327263356756344951),(1378,609136323243927384943985213586),(1379,117659959255191),(1380,1026943871617933408),(1381,9076870067985375895718),(1382,3383679),(1383,9076770979996407218326),(1384,3219739),(1385,77078097811945552831226054),(1386,1139534415213011092),(1387,73752777004220180550033565),(1388,609131183648982553635815882898),(1389,2150158270771006118235229424582662),(1390,292170473846215003929512673288),(1391,156),(1392,1071984268623225001),(1393,134702322122836),(1394,1071986469257093289),(1395,837758600931737658),(1396,7859114700806403817619),(1397,954858789118541908),(1398,8412530542063915925548),(1399,2629941),(1400,73753035317191154599231620),(1401,9408839395470833500310),(1402,1531271707766587412),(1403,9003002020299303198868),(1404,4706083584322330994628697533776004),(1405,30528513261097222461079577),(1406,12545173129390964776980),(1407,74357461333478982599090322),(1408,7121271975400382447766),(1409,74355727132375418508853392),(1410,140204578537530),(1411,626473226191119970233211043860),(1412,869295345141883030),(1413,267426484283635825972804730948),(1414,40545916536407217510339082344980717604),(1415,257522057164172478927826354196),(1416,8191327264457341984921),(1417,1148555359906439351),(1418,1603338098971279396),(1419,9076626847213192241302),(1420,13134568225872584286281),(1421,11806492703664705478697),(1422,1711438235534327867),(1423,1387138925357015081),(1424,14020102026598940450861),(1425,1053962173263740972),(1426,1139541013557887076),(1427,140204712976574),(1428,1148557009576886492),(1429,140204511649951),(1430,70126220757662197494259848),(1431,1139548161054449861),(1432,9408668240540568117398),(1433,8560118012050081652872),(1434,77077581330138034060402822),(1435,1139536614974103716),(1436,9003074085041173471428),(1437,8590786615),(1438,38688024570139234126790676),(1439,74356833937021490886369432),(1440,257507548283359593711190442004),(1441,9076667381809868628118),(1442,8560118009301034098824),(1443,1148524020670529670),(1444,1048663),(1445,860289793879400594),(1446,169328482099236),(1447,77078097640791172657332374),(1448,15637414006),(1449,9335025397028340605081),(1450,1148555359034204350),(1451,1139541010738348096),(1452,1148522920890466438),(1453,1048631),(1454,9408708773487305965718),(1455,73752924434039987816964244),(1456,1040509),(1457,609137229680181815514833797252),(1458,9003074085041038721187),(1459,7932955736791659724950),(1460,139101174169624),(1461,8301904132363334844573),(1462,1387155418031472665),(1463,3449173),(1464,1531291499445788692),(1465,1053962173263904832),(1466,8590532649),(1467,32644834507279761295163428),(1468,31435797993673398306619428),(1469,139653278597193),(1470,11585127269531094761514),(1471,130856716443824),(1472,12618104422856248696854),(1473,576529477954609172),(1474,1391682661991268460),(1475,1711438235668815980),(1476,1053962173263806516),(1477,169328750534692),(1478,106114751643782),(1479,8560320698775009304709),(1480,1040435979809480854),(1481,186923151433795),(1482,8523792481),(1483,1148545463832068286),(1484,77078097843478997297979561),(1485,1099007517265797316),(1486,73752444949314404688797829),(1487,97318121750662),(1488,631421359423836753931550326918),(1489,8302025743848535761049),(1490,9408965512754617917659),(1491,69822587350213885338714246),(1492,1108014716520554694),(1493,1048703),(1494,1148557008972873936),(1495,139105000005852),(1496,140204712960220),(1497,5152341173534668555019712390946966),(1498,8523849846),(1499,8560320691625230835845),(1500,74357129233564152391524505),(1501,8523792449),(1502,1040449),(1503,1148555359906701527),(1504,8412471985915394564120),(1505,1531274456545304595),(1506,1013431976714674336),(1507,869299193029795985),(1508,1387155418031357977),(1509,8389451873),(1510,93394242494722307420626980),(1511,532372554352735999789439778950),(1512,852023),(1513,74356870835014338048475289),(1514,8389460065),(1515,1139541013557887020),(1516,1387141124380270633),(1517,12544168821175362166809),(1518,7919673385),(1519,119859250946199),(1520,9076653869361651851427),(1521,455615133428830169469295992983),(1522,7919689801),(1523,843849),(1524,5071211541165355067697820354396340),(1525,1144053404110143552),(1526,887309743919513732),(1527,12544240881519320178708),(1528,5172593872879682568648620455788630),(1529,7969961829224420925593),(1530,14056905430107817787428),(1531,17047142519),(1532,139654956753022),(1533,968375087236694163),(1534,1144013821423296638),(1535,1026919682362122292),(1536,1099008066954502308),(1537,852055),(1538,74357461157846844609806505),(1539,7919689829),(1540,200569863221943473470368251910),(1541,3481897),(1542,107598235323386772274618404),(1543,108203214782563847118823494),(1544,139653278597246),(1545,139654956851326),(1546,139646433304677),(1547,55617339931263982684496008),(1548,8671001134076987064454),(1549,1144031415488389246),(1550,6490980194982786978685807373844503),(1551,1035932928931324066),(1552,70730204146705234585125013),(1553,14462598659850004201478),(1554,11437512780696078565398),(1555,1955580069388444925960),(1556,1053962173263822902),(1557,139103590645886),(1558,15053020595190753755202),(1559,3394583760614417907732),(1560,1053966022695624867),(1561,139104798605517),(1562,77078245471474781429055651),(1563,1148545463832297670),(1564,68727396434017),(1565,8634071639123922493494),(1566,1148544913942257857),(1567,963857191877664917),(1568,76473265998789109007851653),(1569,1261090910469521416),(1570,107599010100150317097525289),(1571,1581237),(1572,860287595661549730),(1573,6778445865),(1574,535978938896654356),(1575,1148547661311639727),(1576,869299194036560032),(1577,869299193969451168),(1578,1148547111555825837),(1579,140203236565190),(1580,1148544913942118576),(1581,1148555360443621598),(1582,7919689769),(1583,9076622342513851834518),(1584,14362787959),(1585,14362787968),(1586,105565331128384),(1587,1144019321196298385),(1588,1044961020786090153),(1589,8781690636508180324518),(1590,8560118009301033877543),(1591,92366023991336),(1592,1148547662922703024),(1593,257522057164195006273020002312),(1594,130855843790957),(1595,4722929483406306091033),(1596,9261373514976482222246),(1597,75566940623001156505100451),(1598,139649520476204),(1599,7919673417),(1600,1026915280959905836),(1601,1130522268021661844),(1602,1071986468787331217),(1603,855784546460819582),(1604,604180029024783596613562187909),(1605,1148553159742546110),(1606,7932955736791659724959),(1607,71939609680748272356761658),(1608,153933305774087),(1609,1062977070509433008),(1610,2072769),(1611,3726625148993387438105),(1612,1053962173263708200),(1613,1387155418434150425),(1614,16980025408),(1615,2596408416322885267374721183416329),(1616,9335119983066211680320),(1617,153933775577095),(1618,139100704645178),(1619,100067638698036),(1620,89464347776934416151093256),(1621,139100368863256),(1622,139102449475668),(1623,9408970009754893353000),(1624,15301681193),(1625,15301869609),(1626,1139541009933041716),(1627,116556823167017),(1628,1135035763589218428),(1629,11437512782895235981337),(1630,1135041808419487844),(1631,9408974522701309378684),(1632,9408852908468738850976),(1633,1148556459484610662),(1634,138546787459113),(1635,138547056050217),(1636,819754649997312054),(1637,9408938480160462266546),(1638,9408965501208202059959),(1639,1076460377775333538),(1640,1008905833206161504),(1641,12953493548),(1642,123157449801772),(1643,12214861896),(1644,7261949424761318277198634274832406),(1645,94905178124557991190732831),(1646,116561186037844),(1647,792376530542399082087926087711),(1648,127008962420909),(1649,17046626376),(1650,9408852907919050186912),(1651,819753550150434983),(1652,963870387829194903),(1653,1013428677710028960),(1654,1582206231492877007833734664232964),(1655,604183656060523895077528502469),(1656,73752887702700670785831116),(1657,9076838541686392299686),(1658,544758907139085341769740632196),(1659,73753035317191153525366917),(1660,11400637341584805478450),(1661,35666447904377508301316118),(1662,2810197),(1663,75566940623006105717063858),(1664,124825649627337670324174870),(1665,9003002018649968648388),(1666,2941257),(1667,12618104422856248696902),(1668,8560176560494236450949),(1669,8560118005452541960325),(1670,69219120560056011592310838),(1671,34712091304463106422210394911302389626805799665668),(1672,9113790569483148492948),(1673,9408947490659057287334),(1674,35969380349065665391697928),(1675,73753035317191154599469229),(1676,3210116305033915211784),(1677,1071986469256929449),(1678,1108014716520554662),(1679,9335115478367811158212),(1680,9335115478367945400516),(1681,139103724937412),(1682,9408839395470833500358),(1683,7969822189595405746312),(1684,65288746528717261757423752),(1685,176480206626836),(1686,11806479210458210877472),(1687,1148555359705112759),(1688,2596462903820309128962048675651620),(1689,968391031162069145),(1693,4611965274043434958874),(1694,8560118005452542083217),(1695,564568361302189532844076113945),(1696,896316943174353028),(1697,14020102025499227463765),(1698,9076838516946373992598),(1699,1148553160010981566),(1700,1044936280432255111),(1701,68614657803417266240544902),(1702,70126146975193350909526149),(1704,8560118009301034123397),(1705,9408668240540568248489),(1706,9002839869818506813587),(1707,1107986675685277831),(1708,73752887684684622807072900),(1710,7785341243557791547526),(1711,604179122256514814108337602694),(1712,75566165760667020611002522),(1713,77078245417431586974670982),(1714,7896030720696392024215),(1715,2924887),(1716,1071984269696827553),(1717,9076626847213796245663),(1718,999917328065290387),(1719,9003056068993060470853),(1720,604183656060510382628975837316),(1721,9076870068535265927331),(1722,70124818809616195195641989),(1723,6980034615),(1724,70124486700667224745771140),(1726,8560158545546373832856),(1727,1040457421293019305),(1728,1112518865903722660),(1729,13134568225872584187940),(1730,4612122914324849532953),(1731,1144042962843959422),(1733,92369782382724),(1734,73751264213560905203613829),(1735,73751264213560905203654789),(1736,4706088536082561891598145462485128),(1737,1112518866104737967),(1739,130857454854279),(1740,55616823422429918951276689),(1741,58336906516562834594365585),(1742,9371720677856370925605),(1743,1139540462795399294),(1744,1135037412856406140),(1745,74356059205296692592320662),(1746,1135037413594972284),(1747,345767763136843860664083333211401401696419),(1748,9335119974269179052086),(1749,9003069581441411858596),(1750,8671001163217266835620),(1751,100064148504617),(1752,100066833465398),(1753,140203236507838),(1754,117659958812713),(1755,140203504943294),(1756,1048679),(1757,69827377569833),(1758,69826908061793),(1759,9076834034239615418518),(1760,130857454641328),(1761,1148553157863235759),(1762,1148553157863170223),(1763,1026920779188977705),(1764,68726255525929),(1765,604185469190908810950821961782),(1766,9335106465120168362038),(1767,1711438235534549100),(1769,140202833862855),(1770,1026937274548166740),(1771,8154415749262129758261),(1773,8590778469),(1775,69826908061761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147269ac1dd0485 0xe9c1f94d3782ae 0x28b42a189129a73 0x284c3738a269a9f) (w 0x1a6c34e8a1313f6 0x28cc64b8a1a93f7 0x11c1a24d5b926a 0x3442938c4c9af7)) (q (w 0x35ee0228d7a9b13 0x36264dd8d891361 0x36565188c971431 0x27c26adcd5b13e5) (w 0x284a6cac9331b2a 0x10bc2744d3f9a7e 0x3766338808e9ba3 0x1f6c3ad87590ad6))) (q (q (w 0x11402484ee9bbb 0x378641c8a3289df 0x1dcc6f1cb7513e5 0x1b744de8de5945a) (w 0x27942d287ae9bcf 0x3140978bed0d96 0x14ec56a8d03149e 0x2fdc46486db0d9e)) (q (w 0x289427a84ad0b1a 0x2dd23d7c6dd0dc2 0x1ebc51c89e58ede 0x27cc0298613137a) (w 0x2c1a3d7c6dd1bce 0x2c1e34d869d03aa 0x1c1a6f4c0d10dba 0x37b651c8deb8ede)))) (q (q (q (w 0x1ebc50d8d5b1bd2 0x26f449a89f30c26 0x48418b83670dba 0x37a641c8a1e8f5f) (w 0x243a6f7c7730e0d 0x10c462b4df18a92 0x152414e839e9be7 0x2ebc2e683730d1a)) (q (w 0x18543268b270cda 0x1b6c6f984ad0d96 0x16943678719062e 0xdce2118d22853b) (w 0x32826fac7731965 0x152447d4ca18c8e 0x1d5c2b48ca11652 0x1b6c6fa89b30cda))) (q (q (w 0xa7437086cf0e32 0x34544a54ca18f5e 0x2b24029890b073a 0xa7465089b513d6) (w 0x1dcc5ba429d8f5e 0x27bc4dc8a291943 0x219214ec29d0dbe 0x1b2c186830f06e6)) (q (w 0x24c436786db0b4a 0x12b437189190dbe 0x1c1a1b9c6e11256 0x37e64978df78c1a) (w 0x24b4491877306e6 0x1ebc38c829d123a 0x2fb46248760853b 0x1354268842309ca))))) (q (q (q (q (w 0x79c02484ad0da6 0x1fec69c876083cf 0x1ccc43c88830aaa 0x1b6c36581e70a3e) (w 0x1b4c3b881a70d2e 0x3c426a41e7895a 0xc34187883d0846 0xdce369897b1202)) (q (w 0x1a743838c9f184d 0x327e00b883c9893 0x1354211841f002a 0x1c844c98c49018a) (w 0xdcc3658ccb0e4a 0x1b4c37186db16ea 0xdce25681a70ee6 0x1d9418c82510e0d))) (q (q (w 0x1ccc44187fb1572 0x331c3b986970d3a 0x16946f983730a3e 0x2dd44f742518ee6) (w 0x1b7c3b9825106e7 0x1db45ba89aa84a3 0x1ebc1288c499376 0x34e65ba89ea84a3)) (q (w 0x28ac4da8dfb8ede 0x28ba128c29d04a2 0x2b246f54dfd9072 0x94414e8df51456) (w 0x26dc6e489b49bff 0xa741288dff1376 0x21945f687ca84a3 0x18cc6008b39006a)))) (q (q (q (w 0x21f41f98dcf074e 0x24c43b786db0fee 0x2464370892b0dbe 0x19146574dff8dc6) (w 0x31460081e71382 0x295418c831b03da 0x19b416a85f51bfe 0x1b6c2ff855118ae)) (q (w 0x48418b83670d3a 0x1b8c48c81a70f5e 0x1b4c370892b095a 0x1b7c498891d0b4a) (w 0x79e48e876f0e0e 0x24bc657cdf71245 0x24b43b781e71bff 0xa74128891d1266))) (q (q (w 0xa9c0c3878083cf 0x48e34e812307ea 0x34ac128c25307e9 0x1dcc068828b0e0e) (w 0x1dcc34e8cb7034e 0x38061ea8b26853b 0x107214ec1e70539 0x2a345ed81230876)) (q (w 0xfd43d68a95012a 0x1c1c69587d70a4a 0x16cc5b68c4d0516 0x34444989250ee6) (w 0x1a7434d81a7003a 0x25430680568247 0xeb41458707054e 0x380448d8023167a)))))) (q (q (q (q (q (w 0x744998123125e 0x24c448c80d11b0a 0x69c14e89251252 0x1ebc34d869d0ee6) (w 0x8e37186df03ce 0x2a545ed84171a45 0x1a6c34e8b6d0fae 0xa7636f89b90247)) (q (w 0xa744db8c971355 0x8c4d8891d1b12 0x48c514402383ce 0x34fc4f5429d8dbe) (w 0xa76509892d053a 0x28aa20ec61313d5 0x26d414e85259bf6 0x8e0f38023125a))) (q (q (w 0x1a2c21484930881 0x79e336861518ae 0xa762188c571441 0x164c05b816d01ed) (w 0x14ec56a8af3149e 0x3de2b184ad09ea 0x3dc0b6c66d142d 0x158c38c86cd0eae)) (q (w 0x1d741a085f495ab 0x169430a866d15e6 0x262c51a84ad09ea 0xa742b18ad51432) (w 0x3de36780f695ab 0x2cf62b1875702da 0x298432a8d151291 0x27a44cb861300a6)))) (q (q (q (w 0x1b6c38c8b3d0dc2 0x2cf636f8121062e 0x1abc3908963140d 0x19b430981f9177e) (w 0x27c451884ad09ea 0x2cf450c8a351446 0x48418b86db15aa 0x1b8436f80230f5e)) (q (w 0x2f3418c4ad58dc6 0x2f365ba89e8967b 0xd044bd4d3f8dc2 0x18543ae85f516ea) (w 0x2bcc217866d0b4a 0x1b6c25684f5156e 0x23fa700c5630dc6 0x1c8c3ed894705d2))) (q (q (w 0x2efc3ae8d150e42 0x19b430980530092 0x285c4c089e718ae 0x1dbc37186df1c02) (w 0x1dbc65942e98ac6 0x1dbc69f82e91a2b 0xba601187af15aa 0x79a4cbc29d132d)) (q (w 0x1c8c493c9271b4a 0x184c0298bbf0d5e 0x27c430a85a50cda 0x34436e8b07146a) (w 0x1b7c37084b9132e 0x1d5c336897e95ab 0x158c56a8d950e32 0x1b7c3d786db132e))))) (q (q (q (q (w 0x8c17484b90dc2 0x1a741288c2692ff 0x25ec3368ba084a3 0x67c4cb88e10aa2) (w 0x1c1c28f861304a2 0x25fc3b78b831a56 0x1ebc17484b901a2 0x1b8c37086df0046)) (q (w 0x126c29c859084a3 0x1c8c3ed8b7305d3 0x19b45df875d0e42 0x1b6c25684f509de) (w 0x1b8c4ba86df1372 0x25fe37089b30ac6 0x1b6c4cbc71918b5 0x26cc2b186df1372))) (q (q (w 0xc2c5a74ad58dc2 0x2e840cf8c26969f 0x26dc62b866d0092 0xc4d58053192e) (w 0x26c40688ad51376 0x26e44d9897512fe 0x8c3d7869d04a2 0x94637186e10dbe)) (q (w 0x1c8c3ed82e91931 0x19b45df875d0e42 0x1b6c25684f509de 0x1b8c48c86df1262) (w 0x1b84128892b0ac6 0x24ca174c0230f5e 0x1b7c49886db132e 0x1ebc370892b0ac6)))) (q (q (q (w 0x2efa4bfc2510046 0x2b5635789978cda 0x16dc319892f1672 0x21f45ed8dcf082e) (w 0x17fc3eb8a55152a 0x25fc3b7870716da 0x24c449582e91252 0x1b7c3708251123a)) (q (w 0x1a6c34e87af0046 0x17d45898ce68047 0x169433686150d96 0x1b74609425194e2) (w 0x1ebe3b68de285d3 0x28b401182e91472 0x12b412842e98dba 0x25fe3398b1284a3))) (q (q (w 0x15145c1c6591651 0x344374ba18da6 0x2c9a62dc015002e 0x8c47b8ce78796) (w 0xe5437186df121e 0x19b45894e018046 0x38044c58a351c07 0xba437186df0046)) (q (w 0x1b6c128829c9c03 0x1b4c37086df0046 0x5400b840e84a3 0x3816211841f08c6) (w 0x944703c8e117a9 0x2612128ce0105d2 0x944704ca291c06 0xba437186df0046))))))) (q (q (q (q (q (q (w 0x382e7018c6084a3 0x1b8c6e38e030045 0x38043b6825105d2 0x380436f876d1bfa) (w 0x1b7c0118e0904a2 0x2602128c2e90dc6 0x8c1288a171c06 0x94617486e30dbe)) (q (w 0x254407e8ab317b1 0x14c45888171722 0x27c406280f101be 0x32e44b183cb09aa) (w 0x205e702898b1346 0xb54559c00d0441 0x172c336864f0ca2 0x1c1c6e3c5ff0ba2))) (q (q (w 0x381435786bf062e 0x36bc3b687210e46 0x2a5a6fec6e30eda 0x7b431980c50a3e) (w 0x17442e589431a06 0x26741e586150976 0x205c6fe8a1d130a 0x1afc37186e10046)) (q (w 0x1c9438c86c10d5e 0x94439087231c0a 0x381c51444bb85d2 0x1c6436f84bb146a) (w 0x254225dc2e904a2 0x1f0c1c88a4917b2 0x13942fe822704b2 0x281c33680530eba)))) (q (q (q (w 0xf2c0fc860f13e2 0x288c4d189631462 0x1b8401186db1316 0x1b0435786bf0dc6) (w 0x94439087250e32 0x37a23e1c4bb05d2 0x1db465948178dc2 0x31141c8894a9287)) (q (w 0x7e418c87d514da 0x1f0c4a18a271592 0x12ec01186990d3a 0x28a46e48a2e8f87) (w 0x1b7c25d87c3146a 0x12ee17482510e32 0x1ee12c82a500f5 0x32da12cc4bb15bd))) (q (q (w 0x9645098a190eda 0x94617482510e32 0x8c36e83951471 0xba6701898a84b3) (w 0x1b7425dcb071469 0xba23e1c0d10dbe 0x1b8c01187c3072a 0x249a174c25904a2)) (q (w 0x27c430980530c2a 0x1abc38c8723146a 0x94436f82e90d7e 0xe5451a425984b2) (w 0x12e41ca8d9485d3 0x966011825104b2 0x1f0e36e87af1459 0x2dd44f78e0312f5))))) (q (q (q (q (w 0x382437186df0eda 0x249e3e186e30dbe 0xb543278ab30ba1 0x18541c881e7082e) (w 0x203454a8bdb0cda 0x184c0298a930fae 0x28a44c289eb133a 0x1c943908723150a)) (q (w 0x1a6c49386bf0d5e 0x34437186df062e 0x8c12882590f86 0x26bc5428a2683cf) (w 0x94412c872d03ce 0x3400b801883cf 0x79c56f4251802a 0x1b2c3d18d0283cf))) (q (q (w 0x96629d84ad09ea 0x1e8e36e8c131471 0x3400a801710e5 0x262c6668a228f87) (w 0x1b3429f8b82924f 0x351c33987c29287 0x318451083cb1626 0x26be37086df0db6)) (q (w 0x332c28e80c102b9 0x19cc614852f0966 0xf3c1e289890b4a 0x158c5aa87570796) (w 0x1b341ca8943135e 0x249c37186df0db6 0xd3a060c6e30dc2 0x23c59c81170bd6)))) (q (q (q (w 0x11ce24d847308de 0x11cc66085411221 0x158c3ae8677153e 0x288c4628cb90796) (w 0x1c84391898b146a 0x30436186af0e32 0x1b7c37086e30f46 0x13d450340c18db6)) (q (w 0x17ae29d86cf095a 0x7e43078a251ab6 0x1b7451c8a330dc2 0x1e8e01181e70182) (w 0x1b7c493ce0b1441 0x25ea4a1c7190dc2 0xf2c4c38981192e 0x1c644a180f716aa))) (q (q (w 0x250e3718121062e 0x3654503c4f514cd 0x1c8433b8cb9153e 0x158c5aa8d470eba) (w 0x28d451188c50796 0x1b8437189431316 0x1b6c06087a30dbe 0x134a060c1e70046)) (q (w 0x1854434842319ee 0x13d4365830f061a 0x2fdc36d86d3095a 0x1b84512858d0b4a) (w 0x90404747a38dba 0x18543228a029287 0x361c4f9861300a6 0x16642c984930aba)))))) (q (q (q (q (q (w 0x1b84512858d0b4a 0x105c12a4a678dba 0x1f5454a8c0b17b6 0x1a7436d8b6d0fae) (w 0x956029858d0d36 0x23c19c867d0589 0x2a1c1478b6b1406 0xc345c686150722)) (q (w 0x165436581530926 0x15741bd84b30a3a 0x184c02982551b0e 0x2fdc46486db13e6) (w 0x1b84512858d0b4a 0x3043d18a1b0006 0x79c0e286dd07d2 0x105c59c428f8046))) (q (q (w 0x2a5430a864f17b6 0x1a741478b6d0fae 0x1e8c50d858d0d36 0x361a147c6dd03ce) (w 0x1a542ae86670c9e 0xbc424f8a870d26 0xb16464854d0c2a 0xd3c54381531285)) (q (w 0x361c07e855d0a3a 0x27cc02982550252 0x16345fb88c90db6 0x34448986e1144a) (w 0x95636e87a31436 0x12042ea802d0441 0xe4432784991722 0x14c09480fd0c2a)))) (q (q (q (w 0x2f6c20b825513e6 0x1acc3eb87ad152a 0xb141478b6d0d6a 0x3440018913038a) (w 0x1a6c34e87a31436 0x79c01183e9062e 0x28942c68bf70182 0x299a12ac6dd0dc2)) (q (w 0x1abc0e2853d140e 0x1b743708a2509ea 0x1d0a147c6dd1226 0xb24168812902fa) (w 0x7d43eb87c70f5a 0xe444a98b6d184e 0x244c4f9861300a6 0x9541478a1b01a2))) (q (q (w 0x1b7434e88c7141a 0x79c2b9802307d2 0x5dc1bd816282fb 0x272429c8be884ab) (w 0x2a7c05e87e519ca 0xf3c1e283cd0232 0x13bc3698b550796 0xa3e27a856315e6)) (q (w 0x13ca162c4b30a39 0x249a164c0531886 0xb4637086df16aa 0xa3e4c084ad051d) (w 0x8c0f382d102f9 0x2a7c543808e85a3 0xf3463088a10ac6 0x5f416883cb079e))))) (q (q (q (q (w 0xb46371802303ce 0x1b844d785391421 0x2d541e5828e8673 0x1b6c16880030672) (w 0x3041f48121062e 0x1b8c01181e702fa 0xb4636f829c851f 0x340a19cc6e102fa)) (q (w 0x1652240c4f51c0a 0x19dc6438473153e 0x1d7450b898111fe 0xb22239c4810ac6) (w 0x1f5c21789ef0f5a 0xb262b189a11526 0x1b6c23980d10cda 0x1b0c37186df0dba))) (q (q (w 0x1c8439286c10d5e 0x158c3ae828f0e46 0x8c0f3817d0672 0x381461084d288e7) (w 0x1f1e29c853d09ea 0x1f1c47f8541120d 0xc5c19c84730006 0x79c01183e90242)) (q (w 0x1c8436086af0182 0xce60be828f0e46 0x126c4c080030b29 0x30a40478a9f140e) (w 0xf3c1e68c611142 0x1c8c19c874f0796 0x5f4371828f0e42 0x3040f3802307d2)))) (q (q (q (w 0x133c20b8b7882fb 0xa3e34c869d018a 0x3114029807b04b5 0x1eb46058a6d13e6) (w 0xa3c18e87d70faa 0x283446386990d3a 0x13d436e860f03f2 0x1b743708a2507d2)) (q (w 0x1b740be8d5a80f7 0x1ec29e8912851f 0x8c36e8a33051e 0x1ee0be80c103ce) (w 0x2a7a147c72112fd 0x13d45038dd10cee 0x31d219cc6c10ac6 0x321c59a85bf0d06))) (q (q (w 0x1b0c336849914da 0x1a7418e8e0b0faa 0x1f0c30781f90d32 0x1b7c5108c61051e) (w 0x11ce37086db1a8e 0x270434182411051 0x19b45cb87f9190e 0x382c36186af0d82)) (q (w 0x1f0c23980c50862 0x31845108a1f051e 0x1b7c36d8d470dba 0xce4610449b8dc2) (w 0x1f942778abd038a 0x12b427a875d0e42 0xc5c24d856316aa 0xce636d8d470242)))))))) (q (q (q (q (q (q (q (w 0x287c50880d108e5 0x36ca239c6e10dba 0xce423986838ac6 0x79c011807b02fa) (w 0x1b0436d82c91053 0xce42398b550e4a 0x79c0be807b0dbe 0x20a450b42c98046)) (q (w 0x1b7c19c82c901a2 0x8c0f3807b02fa 0xce65438b468593 0x31844508563153e) (w 0xb241e583cd0dc6 0xb2601181e700f6 0x11ce370849b1421 0x3400a8411156d))) (q (q (w 0x126e29c84f51862 0x2d543ae872102da 0x1b6c6a384730ac6 0x5b61f480030dbe) (w 0x126c39086730ead 0x26042b1852d08e7 0x5b41e58c611312 0xb2436f86e30006)) (q (w 0x79c060817d00f6 0x1ee01183e90db6 0x1b7c4988b271265 0x8c37189190796) (w 0x30603d86dd126a 0x15ac64c8b8d1b81 0xa3c3ae80490e46 0x19b462b86151c06)))) (q (q (q (w 0x24ac37189190796 0x24d436f89310dc2 0x37fc03d80230dba 0x1ec49680c10eda) (w 0x24ac48c83cb0d06 0x1b7c37086e31262 0x1b74011807b126a 0x1ee1878d408047)) (q (w 0xaf470287290519 0x104457f81eb0ba2 0x18ac27381150c4a 0x1b2c0978a390bea) (w 0x33cc30b8b8f00f6 0x1b4c5fb80230476 0x12b436d858d0b4a 0x30636e86e1144a))) (q (q (w 0x31c4a98d0f0631 0x2a6c5248a8b019a 0xe9c1f987f51a56 0x4bc51c80c1069e) (w 0x1b4c5c7807b0d96 0x231c34b869d095a 0x1b845128a0d13be 0x33cc4de81a70ee6)) (q (w 0x8c5fb823b0c2e 0x1b742c685a50db6 0x5f625a86ca82db 0x2cdc6208bed15fe) (w 0x4bc366864d1a46 0x5b450d8d851472 0x232436d86170b4a 0x8c2c68bf70476))))) (q (q (q (q (w 0x1b744de86e1144a 0x28b44de87731822 0x1b74609816d8dba 0x2dec369812c83cf) (w 0x28b40f38a390eda 0x28944f98bfb0242 0x8ec36d83570dc2 0x2fdc0b680230b1a)) (q (w 0x183419b41e78dba 0x9cc56281ed1466 0x286c068861905da 0xd5c5fd89f303ce) (w 0x1b8411d8a2502da 0x1b7436d8bf70b1a 0x3074093416d8046 0x1f5c52a87ad0fee))) (q (q (w 0x79e34e86db0636 0x1c8c15ece050ba1 0xcde11b808e8593 0x2b6c3d0861f06e1) (w 0xa9c23685210f3e 0xfcc3988733030e 0x1fdc43e81270eca 0x2954028813f0f5a)) (q (w 0xc6c61387cf0fae 0x69c36e86970d3a 0x1ec67940518ee2 0xc2c1a741878476) (w 0x1514128452187aa 0x1e8603d86ca8c4b 0x8ec414c4310bed 0x249e30c866d18c2)))) (q (q (q (w 0x1954006822504e9 0x1a4c3468dc1014a 0x37743ab82ef0ad2 0x27c43b98df69287) (w 0x250c5158a3112ff 0x34742fa86bf0b4a 0xc5c36d823b05aa 0x249c30c866d1b2e)) (q (w 0x15f24d7c02302da 0x2cac1d38555173e 0x1dcc38c8b270eae 0x365c4d789851316) (w 0x1b8c36d86190cda 0x37c22bec02302da 0x37dc51749af8dbe 0x1dcc4f789af1856))) (q (q (w 0x1b742be8a351452 0x61c365457d8dbe 0x26be30b85a5171e 0x34746cb82d51285) (w 0x1b3c4d786190cda 0x26ec256823b0e32 0x15f44dc89b312ea 0x5b401183170db6)) (q (w 0x15f637186e10dbe 0x20a630c866d1051 0x5b44e0c9270045 0x187c236844e9407) (w 0x1cc43998507052e 0x2a2c1b7836d0632 0x1fcc3fa813f1492 0xd3c4cf83a707e6)))))) (q (q (q (q (q (w 0x243404184e70a42 0x1a7436d8a0113a6 0x1cc2227c4ad0d2e 0x1fd454586350b72) (w 0x139c1a783a707e6 0x26fc4f189010106 0x1a5c36d860d1156 0x1c1c0d384ad0ede)) (q (w 0x69c0f380c5089e 0x37dc51340838ede 0x1694041844f93d6 0x34742fb86b10d8e) (w 0x1dbc36d823b0bea 0x8c30c8a030afa 0xa22041c16d0cda 0x272432289d90626))) (q (q (w 0x1c8c69b45b98e42 0x372c2688e0509ca 0x8d444c85b91876 0x2a6c5db87d10bea) (w 0x186425685a518ae 0x1dbc6fb461f8cda 0x261c369861e8c6b 0x25ec02880c50c6a)) (q (w 0x227c4bb897d11ee 0x1b6c5018083130a 0x1b8c370816d0046 0x1c844e440838afa) (w 0x147c26a8e050c3f 0x35b42aa856910f2 0x12b434b86db061e 0x18bc70249d38da6)))) (q (q (q (w 0x7ac2e886cb1996 0x8cc18685a9040a 0x186c5db89d310de 0x31431a8a2f0da6) (w 0x12b421789ef00a2 0x28144878a21034e 0x262445f8a2913ae 0x8c36d876f0106)) (q (w 0x1b8c37086df02da 0x169468940518afa 0x18be11d80838c2e 0x26ac3178df7136d) (w 0x26d44dc89750eda 0x1b7c371857d00a2 0x1460b680230db6 0xd5c1a386c31c15))) (q (q (w 0x1b6c630823b0796 0x15f6028816d0046 0x8ec2fc8d5100f5 0x1b0c70149d38d8e) (w 0xf2c1ab83471407 0x5b40288a078476 0x2fa2533c6db0046 0xe5447b4a858ad2)) (q (w 0x1445338a979316 0x1b6c5034a678dc6 0x2a143ab4b358046 0x2a143918c28950b) (w 0x31c46e0837b0c8a 0x185c36982ed0cda 0x2a1637183170db6 0x2e0e4c38df712f5))))) (q (q (q (q (w 0x1db459a88f7150a 0x1440b6802314ce 0x26122bec6e30afa 0x1b8c2be8a07940e) (w 0x1440b680230db6 0x1b7c3708a208afb 0x2a161ca890e94cf 0x186c6a48d7d0361)) (q (w 0x48448782ed0fda 0x1b8c4c4835702da 0x15f436f802300a2 0x2f6636f8a848363) (w 0x253c550863d1709 0x28d4487876d0722 0x28a40d88a2f17b2 0x1a74028857d0dbe))) (q (q (w 0x2c9c0b640518d2e 0x6260c4879e8363 0xfcc21d809519d9 0x1c1c1fa801d097e) (w 0x1dcc0d3828b151a 0x210c3d680230496 0x2a545ed8a550fee 0x1a6c34e8b6d0fae)) (q (w 0x1444ba8981012b 0x16944a1428b8dc6 0x19b468e82d50bea 0x1dcc03e87070bfe) (w 0x1b6c4d88a1115d6 0x8ec3708051062e 0xf6c1ee87190046 0x6c60b6828b0362)))) (q (q (q (w 0x105c3738d23136d 0x2a544d5869b17b6 0x6c45b680950fae 0x20c50a41b18d3a) (w 0x25450c89e70c6a 0x1b6c11d81b11b12 0xa2c028816d0046 0x285c04a89b88363)) (q (w 0x25636f80510362 0x17d44f585a513f5 0x261411d86190cda 0x8c36d80951452) (w 0x1b8c36f805102da 0x25459a816c812b 0x31342938a968363 0x1440d8898101a2))) (q (q (w 0x1b6c50380950dc6 0x254371816d0046 0x3c003886e82db 0x149c5428a348363) (w 0x285c51480d1189a 0x14436f809502da 0x2561ea8b5480a3 0x13d425689af141d)) (q (w 0x8c36d853b0d9e 0x1b743708a2500a2 0x1b9c6158a3282db 0x1f5c28f8a9513e6) (w 0x286c0688b6d189a 0x1b7434d869d02da 0x17f20b6c6dd025e 0x2702145c6730b56))))))) (q (q (q (q (q (q (w 0x1b6c0b687190f9a 0x1f1c240416d80a2 0x17d431589cd0aba 0x16943d186d30182) (w 0x12b44f98b7b0c2e 0x48418b86db09ea 0x2324011823b00a2 0x30636e86e1144a)) (q (w 0x4a40d081051029 0x10ec0f380af0c72 0x27cc35a8aff12a6 0x16942e585d50b9e) (w 0x105c31985b71466 0x2a5443e8bdb1b9e 0x14a429185ff0f5a 0x31dc38387d714aa))) (q (q (w 0x30450d80d116da 0x26f451c86e10ede 0x1a7436d89df141a 0x8ec19586dd0d36) (w 0x2efa060c16d0046 0x19b42fb41058ef2 0x14b424d41e78c32 0xb542d58d4b0903)) (q (w 0x13d425684ef0bea 0x8c11d86db0c32 0x12b4579866d00a2 0x144414856309ea) (w 0x126e06080230476 0x287a25fc4310bf9 0x2f6c6e785b70106 0x1f5c52a8a9510fa)))) (q (q (q (w 0x28443b78b6d0e0e 0x1a6c34e86db1446 0x4122bec6e10046 0x1442be81058c32) (w 0x8ec33686db0046 0x20c4db457d8046 0x1f5c54a89ab0dce 0x126c2be89b116da)) (q (w 0x1b6c11d816d0182 0x306011869b0d3a 0x332c64187211851 0x226405e80b70d96) (w 0x5b625686d3171e 0x17bc0b68df7130d 0x25ec56182350bda 0x158c36d84f5156e))) (q (q (w 0x41224dc6e318c2 0x1dbc24d81058cda 0x31844ba80f71316 0x14401186db0dc6) (w 0x3045fb83170242 0x15f638c87568937 0x126c37181231301 0x2b542e541238182)) (q (w 0x48c4c58dcf0c66 0x8c30b85a51a1a 0x318436e8bf700a2 0x344626851f12ea) (w 0x2f6c20b8a5510fa 0x1a745b687d7152a 0x30424d86e31302 0x1b9c4bd41238d36))))) (q (q (q (q (w 0x1f5c54a8123130e 0x126c371898116da 0x30634d869d0182 0x3dc50b80d1160d) (w 0x16345338121062e 0x30436f80510dba 0x13d42178ab68247 0x21bc2178d6c8937)) (q (w 0x18cc2ea8217040a 0x21f45ed8dcf082e 0x1f5c52a85ff152a 0x126c50b8b6d0e0e) (w 0x1b6c0918a350ede 0x158c011869b0d3a 0x26e4028858d14ce 0x30436f86e31312))) (q (q (w 0x158c36d849a8247 0x304028858d14ce 0x2a5437389ee8937 0x126c50b8b6d0fae) (w 0x30436f8123145e 0x1d6a060c69b0d3a 0x8ec1e5835718f2 0x71429e87e48247)) (q (w 0x159c6b2449b89ea 0xd5c0918345068e 0x1fb22dbc23b0796 0x354c5e78a9f05d6) (w 0x34f435a8bce8b9f 0x185c0968aff1afa 0x17b61ab823b17f6 0x27cc34d869d15f5)))) (q (q (q (w 0x289446485ed1466 0x1b6c2c681210dc2 0x1b7401180c117ee 0x18405285968bdb) (w 0x45c4158a3d1aa2 0x2a7c1ab823b139a 0x361a2f7c6191afa 0x2a7c2f78ceb0aba)) (q (w 0x12b430c8d1d1afa 0x8ec2f68a1b09ea 0x23245fb858d144a 0x8c36e81210db6) (w 0x17b637080c100a2 0x16de36d85b718c1 0x158c091849b11ed 0x17b402881210b6e))) (q (q (w 0x1b8c36d80230182 0x1b9c61e89868bdf 0x26045b687d7152a 0x158c091897b0bde) (w 0x1a6c34e86db0b6e 0x17b437180230242 0x173a091c0c100a2 0x1d6c5f086c30362)) (q (w 0x26242b183cb06ae 0x1b8c2f6812314ce 0x8c02880c10dbe 0x184460640238db6) (w 0x1c6c38e8e0480a3 0x1b3429d82591a06 0x14634c80508183 0x154c091c03104e1)))))) (q (q (q (q (q (w 0x6c602e8025028e 0x50212cc61714e9 0xd2c4e98d0b0aa6 0x1741ad823b068a) (w 0x1a6c20d84bc8b6f 0xc6439c84bc8b9f 0x220c43e8ab916de 0x279c4f885270e66)) (q (w 0x1a6c34b869d13d6 0x17be2b687608bdb 0x23a0d1c1a30351 0xd1c1a48241021a) (w 0x52a0d4cd570fb6 0x1a745bc462b80b2 0x1ce620d86e78d32 0x32c0f7477983f2))) (q (q (w 0x1a7418d83190042 0x85c033803683df 0x355c3ed8a788f47 0x23c3ed8c8c8f8f) (w 0x250e11f85f88f9b 0x1a324e0c7231c09 0x281e34589fb8156 0x19b430a864d1bba)) (q (w 0x10bc2754a0f8e32 0x2a3608884f90ac6 0x1b041a4874f09d9 0x1dc46a14a978d86) (w 0x14c465c4ad58d2e 0x2c1e0068bf095f7 0x3400a801710d5 0x234c37688e4966b)))) (q (q (q (w 0x2dee0dd808e96f3 0x52c087805f011d 0x544544b85828a 0x2fc611c808e97b3) (w 0x1a3459780ab0941 0x2ae30a8d230d16 0x302e39185690ead 0x17ca606c6191a35)) (q (w 0x2d0a608c75709ca 0x6d40474b438222 0x3140a04c13838e 0x2a5422184c10096) (w 0x1042260c69b101a 0x8744ae4c1d81b6 0x7ec58e4c218846 0x15a43b041fb8d3a))) (q (q (w 0x38142694b1d8e46 0x2fd65fa87309863 0x28c61dc56b011d 0x13c261ec4050eb6) (w 0x322c70244f18e42 0x310636984d309a2 0x2cc263ac23b0699 0x2e343618c77821a)) (q (w 0x15ac3ae4c799c06 0x2e72641c405171a 0x8ec1a24b9d8846 0x1ec1a54c8b86b6) (w 0x33ca665cbb31983 0xc344344cc19982 0x5f2666cbfb0696 0x300401a886917da))))) (q (q (q (q (w 0x193469186cd025e 0x378a0bec5a51192 0x26f43b98ceb8dba 0x16dc6604ced8dba) (w 0x1092660c35b0476 0x4bc0be8b2f0016 0x23240608d230d9a 0x184c6f680c18b4a)) (q (w 0x24d46768a2d19c6 0x232436d86151982 0x1b845128bf70222 0x1b744de802311de) (w 0x26f43b98de09983 0x16dc6654ced8dba 0x24d41ad823b0c32 0x232436d8a2d19da))) (q (q (w 0x1b845128bf70222 0x332e36e802311de 0x17ac50d873919c5 0x183c66586e1144a) (w 0x1b746608a3303f2 0x28cc4de860f1bda 0x33322f5c6dd1982 0xd6c11d86190b6e)) (q (w 0x17e239cc1111192 0xc3411f86cb09c6 0x169430a86cd02fa 0x17ac27c8de482fb) (w 0x1b6c4de8739126a 0x289401188ef17ee 0x244a271c6dd0dc2 0x1ec1a589a901ae)))) (q (q (q (w 0x44436d83591766 0x23bc3708a2517ee 0xd2a2f5c6dd0046 0x34cc06d807b1352) (w 0x28945fb81110db6 0x28e25d9c6dd0dc2 0x2940608ba30006 0x5241f486db00c6)) (q (w 0x17ac1258bb31436 0x4441ac8025028a 0x23bc3708a2509c6 0x3065fb86dd0046) (w 0x1f54536805113e5 0x30451981f9063a 0x2ecc50d80c50d3a 0x28940888025028a))) (q (q (w 0x2fdc27183590dc2 0x30636e802311de 0x24d4645805f0a99 0x44446481490182) (w 0x138c1ac86e1144a 0x2fdc36e802311de 0x5f60ea817c8183 0x28e218ec61317a9)) (q (w 0x13e4516831d02fa 0x30427b8a1b13e6 0x1b845128bf70db6 0x5f636e802311de) (w 0x13042e785770e0d 0x106c0288851152a 0x184c0be8a3303f2 0x2fdc27183590222))))))))) (q (q (q (q (q (q (q (q (w 0x28b44f984f71436 0x1b8451280c109f2 0x30636e802311de 0x17c6cd812310d1) (w 0x2fec1a5854d061a 0x24d411d8c751916 0x1b6c27183590182 0x28945fb81111192)) (q (w 0x1b7401188ef0dc2 0x3044138de68183 0x48e36e802311de 0xd6460982411601) (w 0x444060812302fb 0x23bc46486e1144a 0x30636e8bf70046 0x289406087391269))) (q (q (w 0x8c36d8bf711de 0x2372060c6e10dba 0x239c3b9812396ea 0x7bc61144c18046) (w 0x1a5c34e8cdf059a 0x1d741a08a9683df 0x19b430a8bbf0bea 0x1b6c2d284c10ac6)) (q (w 0xc5c1b388d70182 0x234c37088e50496 0x235a166c0230dc6 0xc62260c0230982) (w 0x2372271c69d1572 0x2f04271885300a2 0x8c16688e90496 0x2efc3578b0c80a3)))) (q (q (q (w 0x1dbc399866d0a3e 0x238c07b84ad11da 0x138c44184c100a2 0xb344748bc10c1e) (w 0x1a6434b88d711ca 0x3043708023062e 0x1b8416840518496 0x1b4c5ce40f78182)) (q (w 0x31045c88c1c859b 0x1ec36587210e9e 0x16940888d3309da 0xb4625682cd0da6) (w 0x19b4260c64d0155 0x3041688dae89c7 0x26143b986e30db6 0x30437186db05a2))) (q (q (w 0x1b34271457780a2 0x1dcc65b44e38e32 0x15de07b85771426 0x26cc4ba82d11361) (w 0x1b8c37086db0aee 0x283a2bbc0510182 0x138c06045eb8aa2 0x17fc30985ec89c7)) (q (w 0x1dcc25c85a50e0e 0x50c052868e8bdb 0x67c04783e30ca2 0x21e412080c51282) (w 0x149c2fa8c4d0c82 0x17fc30989f10cda 0x169406086970db6 0x13b42aa856b0e0e))))) (q (q (q (q (w 0x1dcc2f686b309de 0x30427181110db6 0x3dc02884e30a4a 0x1b8c6d745258aee) (w 0x14944c287730aef 0x2f544dd45258dc6 0x2d5c33680aa8e73 0x3042d987190d9a)) (q (w 0x26ac30987390a4a 0x2872055c525136a 0x287c30786e11bde 0x1e82292c0ab0dc2) (w 0x134c12880eb0b56 0x2c3420b85690a8a 0x34cc36786e709da 0x289c50981f9095a))) (q (q (w 0x1b6c0888df51592 0x30438c824b0d32 0x26045a98ade8f43 0x2ac02886e30f42) (w 0x39c56f45258a4a 0x1ccc28f84cf0f43 0x1b9c52a841710fa 0x284c3b781f90632)) (q (w 0x37d45648a2b144e 0x149412586970d3a 0x27aa292c0ab00a2 0x289c0fc86e70836) (w 0x209e1258df51592 0x209a507c60f1bdd 0x30d2292c5250156 0x3ac06d841100f6)))) (q (q (q (w 0x12b469986cf09a6 0x106c4d548278e32 0x1b9c20b88271362 0x1b844d980510182) (w 0x7e430786e312ea 0x1ce40558525136e 0x14944da89b70c1e 0x7e45bb40ab8156)) (q (w 0x18cc07b8a1f0c1e 0x1b8434c869d14c2 0x149605580c10e32 0x7e4373841b13d1) (w 0x284407b8a1f0c1e 0x2d8a292c6e10a4a 0x2aac3db853f001a 0x2bcc27584b30092))) (q (q (w 0x14fc61447398ac6 0x44455587b70a5e 0x19cc33b8739008a 0x1c6429285630eae) (w 0x14406086e30db6 0x3dc6f445258156 0x288c3b78d3e81ef 0x1b044cb47398dc2)) (q (w 0x158c088882795e6 0x1ce6060873914c3 0x2a5e3908723002d 0x1ce44c5876f1b5d) (w 0x1b8c02885250156 0x26cc53089748a4b 0x1b8402880ab0a4a 0x3da028c0c10dc6)))))) (q (q (q (q (q (w 0x1b844d98a1d0ee6 0x3de30987788157 0x27a407b829d143d 0x239405584fb1422) (w 0x30437086df0046 0x138c65940ab80a2 0x284c07b89ea853b 0x8c4738a2709ee)) (q (w 0x14943b9829c8a4b 0xa76055805109c6 0x7ba091c0230245 0x4fc3fd8ab90122) (w 0x21dc4418c8f0fb6 0x139456a87770ec2 0x26fc4f189f10cda 0x184c2a88c371156))) (q (q (w 0x92c06086db0bfe 0x1abc38380ab00a2 0x13dc65b85a50bda 0x14414e81230156) (w 0x48e3718daf1a72 0x7be3b787731455 0xa740f781231965 0x315c07b89b68247)) (q (w 0x1c64336875709ca 0x13dc4d880c10db6 0x14401188d71356 0x26ea14ec1230156) (w 0x26d44d5829d063a 0x1c644cb41238246 0xa744f288ec853b 0x48c27c88d711ba)))) (q (q (q (w 0x30401180510156 0x3400b8bd880a3 0x48e70188d28157 0xa760608ce700a1) (w 0x1b3426044e38aee 0x191c13e89d88983 0x2c3409f8dcd06da 0x1f3c27b84ad0d9e)) (q (w 0x7e407b83191302 0x25ec4b984c1130e 0x19b459383a7078a 0x1bec0918e0b053a) (w 0x1a5c34e871909c6 0x30437180230d32 0x27145ea40f780a2 0x3dc01188e711da))) (q (q (w 0x9f627b82d083f3 0xb460288e0b0181 0x92c18b8dc717a9 0x1c8c39086af0d7e) (w 0x1b448444e38182 0x205a036c6e10006 0x1b4508842109c6 0x2f7c0e3823f08a6)) (q (w 0x2e9c1a387c30212 0x1c9439087231b46 0x287451182d10d86 0x3dc1f486e10db6) (w 0xf2c0fc83591af6 0x368a036c0c100a2 0x1b408882d19406 0x14406086db0796))))) (q (q (q (q (w 0x23b2036c57703f2 0x288a0fcc8e70eda 0x2112210ca1d0eda 0x2d041d281f501c6) (w 0x5042b580c505ae 0x101461e875b058e 0x1b0c18782270482 0x368c5c8834502fa)) (q (w 0xd646bd81111686 0xc5c34e86db0796 0x7e437d80510182 0x3dc03684210046) (w 0x1db44c5417d8dc2 0x3dc036817d130a 0x14bc614406d8dc6 0x165c2c9867308e2))) (q (q (w 0x158c27c81cb0afa 0x1b6c14e8c6111a6 0x30403686e30046 0x31e420240f780a2) (w 0x5f61ac8d7b0396 0xc4c08ce508e5 0x158c27c81cb0fca 0x1b6c63088d31316)) (q (w 0x1b41f486e30046 0x3de07b80510182 0xf2c0be868311c9 0x8c028806d01ee) (w 0x23a2028c0c10dc2 0x2372036c8dd1bee 0x20c03640f78c1a 0x233411d80c10db6)))) (q (q (q (w 0x24aa036c02300a2 0x14406086e1124e 0x1b6c2f5870682fb 0x5f40288dff0182) (w 0x8ec12c8186853b 0x10420c3c6b50d8e 0x44427b8d331912 0xb5e2ff8d1284b3)) (q (w 0x1b9c17081ff1295 0x289c003841b0fb6 0x30450989eb0032 0xb5c38342e18476) (w 0x8ec16bc34b0d8e 0x5f4088829d06b6 0x1b603680c10db6 0x239c091877311ad))) (q (q (w 0x26cc3b98a1c8247 0x24743b9892c82fb 0x1c30c85b6853b 0x964170877310f6) (w 0x1ad4364830d030e 0x8ec645834b17f6 0x5f4088829d06b6 0x1bec02886e10db6)) (q (w 0x1b40918e03030f 0x30438c86e30046 0x302c6d4868c80db 0x18645958b9f1b82) (w 0x48e45087190cda 0xa765e38c3b0eb5 0x1b463081231231 0x14406086e30db6))))))) (q (q (q (q (q (q (w 0x8ec41480c080db 0x48e37080511256 0x1ad435785551025 0x105c21c85d10af2) (w 0xc6425e8bd503da 0x220455c8b6f1086 0x2b54293888310fa 0x9f430a8c571252)) (q (w 0x1a6c34e86db0b4a 0x8c46689230222 0x152170c0510182 0x37e2210c43f012e) (w 0xb86028892305c2 0x32c1f881a307e5 0x7ec09f87fb01a6 0x149c43b8883189a))) (q (q (w 0x32e34b869d15aa 0x32c494827d1bfd 0xb841d383d51236 0x8c46680c10db6) (w 0x144449891f124a 0x24741e582d081a7 0x24cc496811101a6 0x30401186db119a)) (q (w 0x34e091806d00a2 0x20e06086db0105 0x23740d1c60d17a9 0x239c476808311d2) (w 0x34c11d806d0046 0x4441ad82d68107 0x48c06086db0106 0x24b2041c0d30476)))) (q (q (q (w 0xf2c64589330eda 0x20c0fc81870222 0x14406080230246 0x16e4618408380da) (w 0x1b4c44c8a9b01b6 0x1f4427b84ad059a 0x2b2c11a85a50c2e 0x1abc3ce40d38cda)) (q (w 0x105c21c85d10af2 0x210c18c84bd03da 0x21f44408ab916de 0x260456a85271106) (w 0x2f543368b1d01a6 0x1a6c34e85a50c2e 0x24644bd898b0eda 0x318401188d300a2))) (q (q (w 0x1b44c286db0182 0x61e371808312ea 0x26144bd81a31315 0x9f6371808300da) (w 0x5b406985691585 0x169463086e309ee 0x19b456582350c2e 0x55406140d38db6)) (q (w 0x226435a86b30216 0x7b420b87a30ba2 0x2d6418c84bd00be 0x25cc55c8b6f018a) (w 0x220c43e884f11ee 0x260456a85270196 0x19b4565823501a6 0x169430b8187074e))))) (q (q (q (q (w 0x1a744ba827d130e 0x25dc44f869b0d2e 0x262c3b688a112fa 0x234c028891900da) (w 0x1b6c0608c610046 0x1b63718083130a 0x370460586451851 0x185c33682ed18e2)) (q (w 0x246463080c10db6 0x1b437180510106 0x30440188b8481a7 0x19241e6827b15f2) (w 0x128405287210b56 0x1a4c6058c29080a 0x18646388dc11ad2 0xd84069866d05da))) (q (q (w 0x234c48c88a100da 0xc5c36d808318c2 0x14406086e30046 0x158c27c882680db) (w 0x8c466892b0222 0x1b402880c10dc2 0x48c11d81048107 0x1b6c060806d0106)) (q (w 0xafc5dc808e8107 0x414528875d0d82 0x158c3368619132e 0x246445080d389f2) (w 0x1b40418c6111a6 0x8c36d80c100a2 0x10bc69940518dc6 0x24c43b9837280db)))) (q (q (q (w 0x20e02886df1372 0x1a7461785270975 0x1b450b86dd0d36 0x8c47586e31312) (w 0x30602886df14ce 0x504021805f1bb9 0x44438c8c2b02de 0x35bc25e412386b6)) (q (w 0xd245b786c70d6a 0x7ec1d3887d03da 0x28d429380cb15aa 0x304062890f0246) (w 0x22fc36e869b0c36 0x26843b98a0513ae 0x1634088835b169e 0x20c0368a171372))) (q (q (w 0x8c47586e31312 0x1b7c02886db14ce 0x1c1c30689ee80db 0x1b451789b90ee6) (w 0x912036c0510dbe 0xc34361834514e2 0x16341e58da306b2 0x299c088806d0db6)) (q (w 0x1b8c4c4802311d6 0xa72041c6df00a2 0x35ec36180831612 0x1b41e583591b46) (w 0x23ac088858d0db6 0x1b7c37189890046 0x2622036c05114ce 0x23ac53386e3151a)))))) (q (q (q (q (q (w 0x1b4514858d0046 0x20ca011c0510dbe 0x250a028c0e101ea 0x84c6ac406d8b5a) (w 0x2c0a041c6d70652 0xeba060c13d0376 0x32e0fa8b8b15de 0x48e06b80e31121)) (q (w 0x4f606b80e310e5 0x55606b80e31161 0x504031c02700c5 0x30020b6c07f031a) (w 0x348c3268425006a 0x7ee37b8d44830f 0x48a13ec64717ad 0x11d40c3412381ce))) (q (q (w 0x1fa445a41879a46 0x28b2020c03d0082 0x30214ec3c31776 0x2e544de40c1826a) (w 0x1bf214ec29d136a 0x38c43a42d18c1a 0x183467989b685af 0xca2170c9ab0862)) (q (w 0x3a443d416d82da 0x194c5c4437381b2 0x6ae04981aa875f 0x10fe5248a6315f9) (w 0x2e2a126c41b0499 0x307c62f447199f2 0x35ec19b834488e7 0x12ee0d78b7a866f)))) (q (q (q (w 0x138e02f81bb0281 0x23a292c41311b5 0x38c2718141035e 0x84c448455180ba) (w 0x84c43d45778406 0x2e7c13845798406 0x1b2403d8bf28b73 0x5140508b0280f7)) (q (w 0x1be408880a1828e 0x17b6072890a8bd7 0x1a0e351869f16ed 0x9ea238c2f908e1) (w 0x4240a3469f8bfe 0xdd40f546a381b2 0x8cc5f085a91b4e 0x1bee2e08a328dcf))) (q (q (w 0x1ce66ac803509a5 0x21923bbc41b1629 0x20f23bcc21f0416 0x774667479d801a) (w 0x26d23d1c5f90be6 0x109a3e8cb951776 0x14cc3124813805e 0x82c10f886e8c4b)) (q (w 0x209e1898a7a902f 0x12f2414c10f09d5 0x14cc70248219042 0x224e5b0896e8a67) (w 0x2cea44fcabb1375 0x191c12848bf883a 0x246e04d857e91b7 0x2b7a493c601181d))))) (q (q (q (q (w 0x33bc681494381ca 0xca410a8082938b 0x276636b8d5e8107 0x279618480d90651) (w 0x181c4f54a038032 0x29ee3b98b5a94c3 0x2a3606c80e910d1 0x236255cc61313e5)) (q (w 0x102c20389c717b6 0x102e3b58baa880f 0x14ae23485070a55 0x12a625384a9029d) (w 0x207a0c3c187175d 0x35ac2dc476b8f22 0x1e463c98b708b73 0x37606e80ef1161))) (q (q (w 0x1e4e25a811509d9 0x24ca01ec03d0f49 0x1f423d2c98b06a6 0x82c5b2481f87d2) (w 0x271e0d28c2291b3 0x245410c820710c9 0x80c1098844840f 0x3012103c207041a)) (q (w 0x8543bc42198dee 0x23c4109886c8ef3 0x178e30185e291e3 0x2cda561c5230e65) (w 0x1232577c64d14be 0x13e4588448d894a 0x2c0635c863095fb 0xb5a586c2031161)))) (q (q (q (w 0x297c2e542d781ae 0x2c56366861b0c9a 0x1cfa58ecd911a11 0x342c6bc4b418a7e) (w 0x3be077872a9687 0x1cae08981510185 0xdb401fc1d9007d 0x37606e891096a7)) (q (w 0x2d5e00a800d193d 0x271a5b1c2f716d9 0x18cc34549c78342 0x29a45328bee96cb) (w 0x2dc637c8bd294cb 0x1e4201dc03b0355 0x45c04741ab8d42 0xbf418d46a1808a))) (q (q (w 0x1e4602f827085fb 0x7925bbc3031991 0x11e440941e58572 0x204e3268da488f3) (w 0x1b25bdc6551b41 0x1bbc145406d8dee 0x13c637784f08517 0x14825a7c6f3169d)) (q (w 0x1bc460545218de6 0x189629d86249723 0x1e4a46cc6d511b1 0x39416b47938df2) (w 0x17ee01185fa85af 0x366a490c0231241 0x185454d4b9d838e 0x2e8e1af8d8e9537)))))))) (q (q (q (q (q (q (w 0x1232351c3550d45 0xc3c395448d8dd2 0x2ece0118cfa8e57 0x178a5d5c7671755) (w 0x1bb424745e38dd2 0x4163788104891f 0x6a24e9c6bd13a5 0x1bdc63a41a98dee)) (q (w 0x1f1e1ad87c69773 0x1c022a8c0070aa1 0x8c3814bbb8046 0x275601189d49783) (w 0x142000c24b0001 0x1c2db40518dae 0x34e37880d28b6f 0x9625e9c6f31bb9))) (q (q (w 0x1bdc4d74259895a 0x6c600381b0935f 0x1c0a5ebc6e9154d 0x8c23846058c0a) (w 0x20e36b808288e3 0x5b22dccd570b71 0xc34373416d832e 0x1bb637688468dcf)) (q (w 0x16da3e3c6f30f8d 0x1b4c4d745b78dee 0x181636f8604908f 0xbca373c2050dcd) (w 0x26be17f871316a6 0x2d4e36686d112d5 0x2f6600680171065 0xc7a5b3c35316cd)))) (q (q (q (w 0x86218fc3530dee 0x2d401e4bf386a6 0x8ec1a74c058302 0x1f044314c0b8dee) (w 0xabc31089af0cc6 0x2b341798b7d0e8a 0x188617f8a77027e 0x377a4d7c2131619)) (q (w 0x18044f64b0d8dba 0x2f9c4f84c0f8c0e 0x3a410f83289823 0x3d407088a8983b) (w 0x30c602e8d58983f 0x103a315c0eb0c55 0x172c0368c35806a 0x1b62d286151802))) (q (q (w 0x34c261dc5a71b55 0x37c2074c3d8c7a 0x33d2620c4cd149e 0x31042684c4d949e) (w 0x31d639486ca9883 0x30f263cc64f0b95 0x129c4274c3d83fe 0x70c58144a78a46)) (q (w 0x13cc42e851c8a47 0xc4e189841090bb 0x29ce2528a731935 0xdfe1c0837f11e5) (w 0x1146181835508a1 0x32264cd83811211 0x23d2647cbf3142d 0x18345e04c9f8712))))) (q (q (q (q (w 0x3c00388a8996f 0x3326306897a9983 0x279a665c60d13e1 0x7cc18c4ccd8c1a) (w 0x2eba17dc77b05f6 0x1732667c71d0a5e 0x324e649880b9016 0x167e2cf870b1411)) (q (w 0x242c48789971211 0x1c3c5614ce39226 0x1c34235877c8e1f 0x1ccc39b89ff1726) (w 0x11ae545870f14c6 0x11a6253846915b5 0x1c02253c5550fbd 0x1bcc4c1470d8d2e))) (q (q (w 0x2b7a387cbbf0eb2 0x6242bd477d8702 0x22043c588431946 0x18b400f41899106) (w 0x272c45a8ada8af7 0x1f7e36a8af08c5b 0x28a45f98d391259 0x24d245ac7010dbe)) (q (w 0x1c042c68bf319d6 0xa0400284689397 0x5da140c7110506 0xe9c5aa446980d2) (w 0x26724ffc76f18c6 0x1df4561c9731032 0x19b43b04adb93fe 0x21e44c485551727)))) (q (q (q (w 0x69c29386db0dbe 0x1c441d489851576 0x1dbc1d389ff15b6 0x1d642b38dd893ff) (w 0x2d544cd4adb8eb6 0x1dbc3be83a71692 0x210448d876499cb 0xef43f7846b0fea)) (q (w 0x69c3b78bbd0f3e 0x2a2c56a43bd8a4e 0x1dbc3b287010fea 0x62456a8aba88d7) (w 0x11ac15383bd00e6 0x1ce0d3876f177a 0x26546728189933a 0x27fc195877d1146))) (q (q (w 0x121468389f8854f 0x1e7e5338700877b 0x1dbc5aa87590cda 0x26c60447ef8de6) (w 0x12f42bf84670872 0x2dbc42184871946 0x21f444088790f16 0x69c293846b1106)) (q (w 0x1c1c45a869b15aa 0x1c44181876f0e02 0xeac1d687ef08cf 0xa9e1d389ff054e) (w 0xea44c683031395 0x2ef43b782a7134a 0x36fa153c77d074e 0x1fbe2b186b70d82)))))) (q (q (w 0x210651f8541150d 0x1d742ca8671147d 0x1fba45ac4990a82 0x1d7445a866d008a) (w 0x2d6c4b9491b8ac6 0x246c47b49ff8ede 0x302639087231852 0xe9c4ff83a918c6)) (w 0x27fe3b782a70efa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281455145),(1,995364242830393397),(2,118780098020886115820675078),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,25692699171557228517990405),(15,128654404575399),(17,974901),(18,7969822190145161576581),(21,300845505733192607123278528083850012336273),(29,29017097570010325697363977),(30,212949262803023434589264822288),(31,10847144907794861588519),(32,1540348728224423943),(38,11806492703664504037401),(40,619044376439724661944037318790),(42,9740061028098951421956),(43,193140408490553001469529890820),(48,83572548509828),(49,92370050875529),(50,92369178460297),(53,779191460716609589),(54,604186074318050032504494243974),(57,20771155038344247856510728450240356358),(61,7969961814379738636420),(65,534854480019640030567171694740),(69,77077323008161509486805144),(70,1040488),(71,95668115996806),(74,9408965501208202010807),(75,12101532526851584983057),(80,609131788111892360949530804372),(85,1053962173263577112),(92,33551602663466231138893870),(93,117658147291287),(96,74356944617484283339317401),(101,38690311993429270745948201),(105,77077544409622788701364358),(106,207993875130454222513822023684),(110,1135006622772535420),(119,2832537685717955683844066476875727301078302854),(123,83569930969112),(125,64079857652130375701569671),(130,9408879932815281823910),(131,7969822189595674222739),(140,819742003801809042),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(145,729669461565677652),(146,631420754960805335683195863174),(150,4990076947061397710151019712938130),(151,16980598910),(156,10805747849),(158,7895936133009253769302),(159,3383611),(170,9297888682611179692156),(182,4949380892003280824068868993654932),(190,1008923977161121878),(194,1144019871287689398),(195,9335178535359798354132),(196,304923907847574536396817822386672231456774),(200,316950433490340239419535294484),(209,68726255525961),(212,77077544224957612397109392),(213,56494705144215067146147937672564850708),(216,534847829968333896031388483717),(232,1044961021591421101),(233,1008911880453062808),(234,139105066270805),(242,100067035119783),(243,1148544911861424294),(247,138553498542145),(248,174245343525658697456788782995672133869574),(252,1135030261601280024),(253,1040432681274597526),(259,815242252061605928),(268,8523251547150365376681),(269,1044961022799421613),(277,7919444009),(279,8560158545546373832840),(280,70124191579785292424700040),(289,819750800968704162),(290,1035923583082487970),(291,1035927981531660455),(292,1035927981531652258),(294,849262534061933689622128803881),(296,1053965472738410592),(298,4462669912997070385232758757802124),(300,604179726793211598816805068946),(318,139104127500332),(320,19737292145783692163900087140180278476249174459834277407358982),(322,222849155601905810708910620676),(323,129208119943341),(325,1148547113099509926),(327,1148547113099468983),(330,517282373208651427079360287327721414344749),(334,139653010686070),(336,11400637310795862392858),(337,74355727132375418844422291),(339,75564542010265693304905753),(341,1908864),(347,12885745728),(350,604185469892033728732838142116),(354,9224371956933029716122),(356,5172635968584006336684446965211300),(358,8449581680390569140357),(360,70376663851081),(361,119686534117683002794442758),(362,1071984270166646947),(363,729669461565677620),(364,70376663851049),(368,609136322690561087681225105472),(370,11437373172956055093273),(372,1035934027704402022),(377,1396185707433091110),(381,983017480915911197966488092676),(382,169328347611155),(393,896319142197739652),(398,68725986893865),(399,8523220020303370723478),(407,1396149973036613654),(411,57430765657765662059315344),(412,631417430304242529850384187526),(418,855785096552431766),(422,609124836751509062139663032454),(441,7084364964907732607040),(443,105561035636777),(447,12550840364),(460,16980025388),(471,9335119983066211582004),(474,128101628428385),(476,37783433305407044301864985),(478,12618536781615085559887),(480,869299743993495686),(481,7919640641),(488,9076640358562769789097),(496,105564391522368),(497,97318390186118),(501,1148555360443285679),(503,11806208973589176516640),(515,1531340431739609141),(516,179227241136199),(517,8523620417),(518,15053020601789300105250),(519,887298196832829572),(520,109412279795844),(521,950348591616016516),(522,1022406185653944452),(526,123152349528105),(528,6653284013773255429744325292130308),(530,116561924366468),(531,125358017388676),(534,179226167279687),(535,1884359),(536,1753287),(537,89070240825423),(543,1878051627853062164),(551,125359359000672),(552,968378385771700377),(553,923326993851793540),(556,1148548761762930871),(557,68726456590391),(558,986377388634980484),(559,1058434982672908420),(561,128657491853447),(563,304924573638189884559710211134513236656153),(564,66498483964537087903039633),(565,4612122914324849491993),(568,4501446951832549498916),(569,4990042272649342409390900605296790),(572,15302434957),(576,74357571995958167096451285),(581,9002835366218879410324),(582,12618036868861838139465),(583,3210116308882340356121),(584,123615100264523036400721926),(586,28412966877252667945926681),(587,1513262256791060496),(589,9408852905719825440925),(592,123159329734800),(595,12618577296968697438233),(596,1270061829732941851),(605,783714856385847430),(607,9076870067985174937766),(608,9335178532061263470816),(615,990910679573102740),(619,10330559516384881221640),(621,11806492703664504234032),(622,292182262238213470250569220116),(625,55616823408919120069165201),(629,999917878962077846),(631,1108004270019068039),(632,140203505017022),(648,3383639),(656,1148520721598955670),(657,609134508194986493865710821526),(658,604181237950387018668943917188),(661,7059120378777737967917731594592276),(665,9335106469518751998149),(678,869299743725060230),(679,15237560108916392214578),(680,55617007930405251917725829),(681,105015240040582),(684,56494705077362980072706904352104775686),(685,12913288357932669026334),(694,1008928926708973726),(695,1144037465621479582),(696,1144036915530088606),(698,93393098625440303915671572),(699,7822234731705210650708),(700,7084364968756828586048),(701,131403183644839),(702,1148557009711120606),(708,631420754960805335682658869382),(710,17047535735),(719,14094447449797462769743),(721,1396185707433091094),(727,75566940623006104307515555),(728,1053968771944571042),(731,70126220757662196756037765),(732,609122116668419432823647404168),(734,267426484283635819374929559620),(736,4381456082568430915963916080717860),(743,12544321954009664102473),(745,9003074083389556687011),(746,1062977070777794724),(753,31133566489239492302782484),(756,3449113),(757,65289927187904619238072468),(758,1008905832602181728),(759,5172633493308538213648956292317342),(763,1071984270166769830),(765,1396149973036736550),(770,6913040425),(773,105560163524672),(783,77078097856988695796269234),(784,68623991745299195922349143395609796648),(786,1139539363417989216),(789,65289853400915678338359429),(790,4340698125673790103975380327317520),(791,9408947490109166903465),(794,68726255329345),(796,1711438235534450733),(797,316950433490394291414176735273),(800,4612122918172334858281),(801,3547451),(814,9076798002144061104275),(817,1648378493627318318),(818,1648386740300103726),(828,1144045712696983726),(833,4538385488073688784932),(847,6789194545579271716969),(848,968374536876777616),(849,7969817698090406273160),(852,9371761233896812986494),(853,302093036513265115335368261654),(883,628947897344353057397781373091),(885,11437445230550093021225),(886,302086991478316143573624832025),(893,345764772171009431550445834850400467492900),(898,64878166155329),(902,1048699),(903,77078245444449883787018294),(917,7748456757111532191891),(924,73752887684684622807212180),(929,237708063957665923211175526406),(931,115457138711705835902058558),(942,140203706269886),(943,102263239450682),(946,11806479210458210762777),(949,2760969),(954,1004400035360940166),(955,13134545706773861965860),(956,1031423831544315944),(957,14647012050793696116740),(958,1532085),(959,15089733908562725355524),(960,15089787958356128956422),(961,1607853794636169308),(962,7822230225905956069522),(963,14056905430107817787460),(964,73753182900152593737392292),(965,3547417),(966,1261083214357930006),(967,3252489),(968,55617081717386495296479377),(969,999917878961954963),(970,8449410519962276364451),(971,14610172612439680614406),(972,14794640053176776130566),(973,15385134061506068627506),(974,8634058123375895789640),(975,15436791936),(976,14295441557),(977,609136625549358428175966994597),(978,9297992278594801811496),(979,2810137),(981,74356833941526190025367704),(982,3514649),(983,1143983582974058537),(984,70375522623529),(987,9408852908468738457753),(990,10883930309550351187974),(992,3350823),(993,1053962173935091798),(994,3449129),(995,9408663734191557648528),(996,3547433),(997,74356870862036485904154771),(998,631414406587574302241830600838),(1000,123158188253302),(1001,6510272577),(1004,837765198806908986),(1005,1148522920622030982),(1007,70126147164364327273922692),(1009,3547447),(1010,9408852908468806017184),(1011,3416379),(1012,12618104419007823659030),(1014,9408708773487305949344),(1015,9408970007557279768726),(1016,1139532766214004890),(1020,1148544911861596326),(1021,3547457),(1022,14499618272979467206722),(1023,866660789736636187310775582740),(1024,815240603533221972),(1025,3252551),(1029,73753182904656193365115084),(1030,3514697),(1032,1022575349041126888143673925682),(1033,130307497607292),(1034,14610298737421724516418),(1035,8486533697737938059366),(1036,8389402679),(1037,59488125444868289422899942028556886086),(1039,123153826103361),(1040,1855533629716447300),(1041,316941969976585268889523978308),(1042,57430765657768410838335546),(1043,75566940623001157109244051),(1044,8191327264457341788313),(1045,869292046204256390),(1047,3984960646212179370025),(1048,3514711),(1049,619044377583409274917980520580),(1052,8590762025),(1053,3318111),(1054,89070240825416),(1056,68010268631025209777987718),(1057,3514721),(1058,774708206148550700),(1059,75566387153117803982545065),(1061,3416421),(1062,9408965512754416304303),(1063,38690238463176298757505044),(1066,3383655),(1067,1616842849465811012),(1068,3449191),(1069,1878051627853299780),(1070,41543364890752995782598201984075350168),(1072,1711438235668815964),(1074,756693807639068712),(1075,131403183644834),(1076,1144003375592931454),(1077,1026909785281298532),(1078,89070912028804),(1079,1035916984536039526),(1080,1053968771944571045),(1081,963859390498111574),(1082,810737003167514676),(1084,38690238463179048140636192),(1085,864780198695960640),(1087,38690238400125902631862304),(1090,1139531116543770772),(1091,1144045712361414830),(1095,47152018080079915230937104),(1096,954852191243370580),(1097,138550545735732),(1099,134705677983913),(1100,819744202422255670),(1103,1135012667133272128),(1106,1908823),(1108,729666712316706840),(1112,1134996176338190460),(1113,631419546219453162339865665670),(1114,77077323035177609155813510),(1119,1008876691718070313),(1132,1062977070777671843),(1133,9335119977568653639776),(1136,15436415081),(1144,6678464537692285845544),(1150,140204243247326),(1151,1053962173800874068),(1153,567041827846105093127747567750),(1154,128657491853468),(1165,77078282279385739499651229),(1168,1396149973036736534),(1171,13208400242012121243718),(1181,1391671665398423588),(1183,8449599694786998206597),(1185,12147957909),(1186,139103926198485),(1198,8707894651364685938852),(1201,1135035763789889620),(1212,62870636635070970534658181),(1215,1134975282597077057),(1224,8590778409),(1227,1148555359436939479),(1236,1144006124372000887),(1239,9297974257601974780028),(1248,9408970009756571443397),(1249,1148520721598988442),(1250,604183656060523896177241505996),(1251,118477608307068424572575750),(1252,75566940582470409327886514),(1253,76773800132535211780997246),(1254,8191327264458147020934),(1256,2548021),(1257,70126220762173494709846185),(1258,279253417023684628),(1260,64383085249239957564981382),(1262,65288230010875998232559764),(1264,1062977070509195409),(1266,9002839869818506780819),(1275,1148555359705088183),(1277,1071986469257224337),(1279,5172571576961657456047251018735641),(1281,4949462596045873596113318614958176),(1283,130857723297937),(1285,74357940935343790536409266),(1287,55531847295017),(1309,10330505466592283009044),(1310,8523224525002375504008),(1311,1013405584475791494),(1312,1053966022695256104),(1313,117108257235016),(1314,1908854),(1315,130857722839158),(1316,3416373),(1317,68727396433985),(1318,1148555358832369736),(1319,9003002018649834406021),(1320,1071984269763879057),(1321,1711438235534458939),(1322,3449141),(1323,2023552),(1324,2023528),(1325,62870636635070971071570060),(1326,130855843790966),(1327,1139540463466602721),(1328,123152349585504),(1329,3416405),(1330,30528587061584316315639828),(1331,15436791927),(1332,169328482099220),(1333,77077212341178725563400278),(1334,3481957),(1335,69827377938536),(1336,1148555360443310255),(1337,30528587061584316584075289),(1338,604184865318429923084078465157),(1339,3383607),(1340,609123930057148854766536884358),(1341,6510092343),(1342,852071),(1343,843877),(1344,8590786663),(1345,68726389776449),(1346,139103657533542),(1347,1013431976714305681),(1348,8707894628272794050705),(1349,3416445),(1350,9371761230047717007486),(1351,9408911453614627152062),(1352,1715941831134920736),(1353,169328750534676),(1354,3514709),(1355,140204578537635),(1356,8560118005452541993105),(1357,1099005318040756393),(1358,1013430876934242449),(1359,1013416030708703366),(1360,1387164214124494893),(1361,1387137825644060713),(1362,1391629878721429524),(1363,70376663867465),(1364,554626153516774707917492453380),(1365,1013405584475758726),(1366,9003002018649833939091),(1367,8389574721),(1368,8389451841),(1369,579421832369809290518511001762),(1370,8818611144054810575008),(1371,9076798002144061595846),(1372,139646433304617),(1373,8389574753),(1374,1130524467246309524),(1375,75566055071195379099230367),(1376,3449143),(1377,1008908583327211578),(1378,609136323243927384943985213586),(1379,117659959255191),(1380,1026943871617933408),(1381,9076870067985375895718),(1382,3383679),(1383,9076770979996407218326),(1384,3219739),(1385,77078097811945552831226054),(1386,14020088511400132649025),(1387,73752777004220180550033565),(1388,609131183648982553635815882898),(1389,77078245480478680806457478),(1390,292170473846215003929512673288),(1391,156),(1392,1071984268623225001),(1393,134702322122836),(1394,1071986469257093289),(1395,837758600931737658),(1396,7859114700806403817619),(1397,954858789118541908),(1398,8412530542063915925548),(1399,1139536614906994852),(1400,73753035317191154599231620),(1401,9408839395470833500310),(1402,1531271707766587412),(1403,9003002020299303198868),(1404,4706083584322330994628697533776004),(1405,76170960725379559961370748),(1406,8302034750497363517593),(1407,74357461333478982599090322),(1408,9224484556820459643050),(1409,74355727132375418508853392),(1410,140204578537530),(1411,631420150498008126055739801686),(1412,869295345141883030),(1413,267426484283635825972804730948),(1414,8523677761),(1415,257522057164172478927826354196),(1416,8191327264457341984921),(1417,1148555359906439351),(1418,1139536614907216041),(1419,9076626847213192241302),(1420,13134568225872584286281),(1421,11806492703664705478697),(1422,38552277319775392979926055206345834629),(1423,1387138925357015081),(1424,14020102026598940450861),(1425,1053962173263740972),(1426,1139541013557887076),(1427,140204712976574),(1428,1148557009576886492),(1429,140204511649951),(1430,70126220757662197494259848),(1431,1139548161054449861),(1432,9408668240540568117398),(1433,8560118012050081652872),(1434,1053967671761666148),(1435,1139536614974103716),(1436,9003074085041173471428),(1437,8590786615),(1438,316950432973885457347289432100),(1439,74356833937021490886369432),(1440,9335178535360133865677),(1441,70124486700667224745771157),(1442,8560118009301034098824),(1443,1148524020670529670),(1444,1048663),(1445,860289793879400594),(1446,169328482099236),(1447,1148520721666203798),(1448,15637414006),(1449,139104663404596),(1450,1148555359034204350),(1451,128657491853384),(1452,1148522920890466438),(1453,1048631),(1454,9408708773487305965718),(1455,73752924434039987816964244),(1456,1040509),(1457,1387155418165714969),(1458,130857454665837),(1459,64986773391292577327947926),(1460,139101174169624),(1461,8301904132363334844573),(1462,1387155418031472665),(1463,3449173),(1464,7932928714643804045465),(1465,1053962173263904832),(1466,8590532649),(1467,99517815881782),(1468,963870386016935960),(1469,130306759041148),(1470,11585127269531094761514),(1471,130856716443824),(1472,12618104422856248696854),(1473,125356540428342),(1474,4381532844222661455497714086346886),(1475,1711438235668815980),(1476,1053962173263806516),(1477,169328750534692),(1478,106114751643782),(1479,8560320698775009304709),(1480,140203706245335),(1481,9408965512754148131006),(1482,8523792481),(1483,1148545463832068286),(1484,77078097843478997297979561),(1485,1099007517265797316),(1486,7121204404911619604625),(1487,97318121750662),(1488,1148557008570065101),(1489,9002826357370692771973),(1490,9408965512754617917659),(1491,69822587350213885338714246),(1492,1108014716520554694),(1493,1040481),(1494,1148557008972873936),(1495,139105000005852),(1496,140204712960220),(1497,3136225745947647483926),(1498,8523849846),(1499,8560320691625230835845),(1500,69822587350213336656715910),(1501,1048629),(1502,1040449),(1503,1148555359906701527),(1504,852021),(1505,1531274456545304595),(1506,1013431976714674336),(1507,869299193029795985),(1508,1387155418031357977),(1509,8389451873),(1510,117656334811177),(1511,532372554352735999789439778950),(1512,852023),(1513,9408965495708496035974),(1514,8389460065),(1515,70375657103433),(1516,5071211541165355067697819817230470),(1517,12544168821175362166809),(1518,7919673385),(1519,119859250946199),(1520,9076653869361651851427),(1521,455615133428830169469295992983),(1522,7919689801),(1523,843849),(1524,5071211541165355067697820354396340),(1525,1144053404110143552),(1526,887309743919513732),(1527,12544240881519320178708),(1528,8523156962210663760006),(1529,8523251546600475345065),(1530,316950433490412307462155419684),(1531,17047142519),(1532,139654956753022),(1533,968375087236694163),(1534,1144013821423296638),(1535,1026919682362122292),(1536,1099008066954502308),(1537,852055),(1538,25994783057009696403808272),(1539,7919689829),(1540,77078282279385738492952630),(1541,8523251546600273944726),(1542,1071986469189820585),(1543,15301681255),(1544,16912449639),(1545,869290396399902854),(1546,139646433304677),(1547,55617339931263982684496008),(1548,8671001134076987064454),(1549,1144031415488389246),(1550,73752924434039987816833157),(1551,7859128216003466666008),(1552,8707894651364685750405),(1553,14462598659850004201478),(1554,11437512780696078565398),(1555,1955580069388444925960),(1556,1053962173263822902),(1557,139103590645886),(1558,15053020595190753755202),(1559,3394583760614417907732),(1560,4949472509238775234862699766775945),(1561,139104798605517),(1562,887299847174111366),(1563,1148545463832297670),(1564,68727396434017),(1565,1099007517265797284),(1566,316951038063984563171021463597),(1567,963857191877664917),(1568,604181238061297200778131513478),(1569,1261090910469521416),(1570,107599010100150317097525289),(1571,1581237),(1572,1135012665723715625),(1573,6778445865),(1574,604181238061297200779406622854),(1575,1148547661311639727),(1576,869299194036560032),(1577,869299193969451168),(1578,1148547111555825837),(1579,140203236565190),(1580,1148544913942118576),(1581,1053968771273293926),(1582,7919689769),(1583,9076622342513851834518),(1584,14362787959),(1585,14362787968),(1586,105565331128384),(1587,1144019321196298385),(1588,1044961020786090153),(1589,8781690636508180324518),(1590,8560118009301033877543),(1591,92366023991336),(1592,1148547662922703024),(1593,257522057164195006273020002312),(1594,74357940935341590908985522),(1595,9408668240540568117401),(1596,9003056068993060806852),(1597,75566940623001156505100451),(1598,139649520476204),(1599,7919673417),(1600,1026915280959905836),(1601,631421359054780261523592052870),(1602,1071986468787331217),(1603,855784546460819582),(1604,117659891580986),(1605,8523251546599669833878),(1606,7932955736791659724959),(1607,524944007385756511821154271316),(1608,153933305774087),(1609,604186074354943536047895249072),(1610,2072769),(1611,3726625148993387438105),(1612,1053962173263708200),(1613,1387155418434150425),(1614,16980025408),(1615,139100771745844),(1616,53331213426729),(1618,139100704645178),(1619,100067638698036),(1620,89464347776934416151093256),(1621,139100368863256),(1622,139102449475668),(1623,92367567495208),(1624,15301681193),(1625,15301869609),(1626,1139541009933041716),(1627,6778593333),(1628,1135035763589218428),(1629,11437512782895235981337),(1630,1135041808419487844),(1631,9408974522701309378684),(1632,89070643503128),(1633,1148556459484610662),(1634,138546787459113),(1635,138547056050217),(1636,100062605385782),(1637,138546787459173),(1638,116555279802452),(1639,139103590686939),(1640,1008905833206161504),(1641,12953493548),(1642,123157449801772),(1643,12214861896),(1644,7261949424761318277198634274832406),(1645,94905178124557991190732831),(1646,116561186037844),(1647,792376530542399082087926087711),(1648,127008962420909),(1649,9224074667672724045910),(1652,963870387829194903),(1656,73752887702700670785831116),(1657,9076838541686392299686),(1658,544758907139085341769740632196),(1662,2810197),(1663,75566940623006105717063858),(1664,124825649627337670324174870),(1665,9003002018649968648388),(1666,2941257),(1667,12618104422856248696902),(1672,9113790569483148492948),(1673,9408947490659057287334),(1674,125352714706985),(1675,73753035317191154599469229),(1676,3210116305033915211784),(1678,1108014716520554662),(1679,9335115478367811158212),(1680,9335115478367945400516),(1681,139103724937412),(1682,9408839395470833500358),(1683,7969822189595405746312),(1684,65288746528717261757423752),(1685,176480206626836),(1686,11806479210458210877472),(1687,1148555359705112759),(1689,968391031162069145),(1690,819750800968704165),(1692,123153893031977),(1693,4611965274043434958874),(1694,8560118005452542083217),(1699,1148553160010981566),(1702,70126146975193350909526149),(1703,1144053408405110880),(1704,8560118009301034123397),(1705,9408668240540568248489),(1706,9002839869818506813587),(1707,1107986675685277831),(1710,7785341243557791547526),(1712,75566165760667020611002522),(1713,77078245417431586974670982),(1715,2924887),(1717,9076626847213796245663),(1718,999917328065290387),(1720,604183656060510382628975837316),(1721,9076870068535265927331),(1722,70124818809616195195641989),(1723,6980034615),(1724,70124486700667224745771140),(1725,104465954168967),(1726,8560158545546373832856),(1727,1040457421293019305),(1728,1112518865903722660),(1729,13134568225872584187940),(1731,1144042962843959422),(1733,92369782382724),(1734,73751264213560905203613829),(1737,1112518866104737967),(1740,55616823422429918951276689),(1742,9371720677856370925605),(1743,1139540462795399294),(1750,8671001163217266835620),(1752,100066833465398),(1754,117659958812713),(1755,140203504943294),(1756,1048679),(1757,69827377569833),(1758,69826908061793),(1759,9076834034239615418518),(1760,130857454641328),(1761,1148553157863235759),(1762,1148553157863170223),(1764,68726255525929),(1767,1711438235534549100),(1769,140202833862855),(1770,1026937274548166740),(1771,8154415749262129758261),(1773,8590778469),(1777,139646567694377),(1781,8389460033),(1785,140203236565206),(1786,125350835658793),(1787,8590762057),(1789,1008875042450710569),(1791,125355600904232),(1793,1148555359436677303),(1794,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c16582891b11f1 0x23c402d82ab04f5 0x23c6125891b08a6 0x23c40068db910dd) (w 0x1adc1a98be1173e 0x45408b87210e46 0x19c433687ef0d42 0x2b7a478c5630eba)) (q (w 0x26444374ca39236 0x328c0068c99152e 0x19b43f7811511e2 0x1c8439185630eba) (w 0x1b0c5de8c870ede 0x1dbc5f9879e9947 0x2d24495479f8d86 0x37045338b5099cb))) (q (q (w 0x451f82b30482 0x1c1a673c54119ca 0x1e2c1fa812b04a6 0x1a2a129c8830ff6) (w 0x1cc431983f58556 0x24ac000819f04a6 0x339c1a780fd1692 0x4842a088b50e96)) (q (w 0x1dbc38486b70972 0x1e7c3618bbd190e 0x66518adf0932 0x328c0008b490f85) (w 0x1dbc39087230efa 0x64ff82a7074e 0x12f42bf843912f5 0x21f44408b6f1086)))) (q (q (q (w 0x149c34d8ad50e0e 0x27fe4c28abb034e 0x1dbc3be8ac30752 0x228c4ca81889587) (w 0x4561832b0efa 0xeac1d684668313 0x41d38ac30312 0x26343b789ca8003)) (q (w 0x1b0c00089a50752 0xe9c5de877d054e 0x62627f8a9c8003 0x19c45aa8adb147e) (w 0x40c55242a78eb2 0x228e0688b6308cf 0x10b2316c9f90c59 0x10b62f385e1086e))) (q (q (w 0x1a942d0801d1551 0x49c19680ff085a 0xbdc0688023184e 0x1f5c3d687cf10aa) (w 0x27f43c0880516c6 0x1dbc5ad401d9172 0x3fc5dd895481ff 0x259a196c76f0002)) (q (w 0xe9c5aa842d9692 0x246c21645a18002 0x23d439187211712 0x1dbc00083a70b42) (w 0x2fbc67e848c885b 0x1043d38c908b43 0x121c1de404189b2 0x1dbc5dd842c8bc3))))) (q (q (q (q (w 0xcb41958072885b 0x10b44b4889b12c2 0x2e4c4b640738002 0x2aec43c86df0aaa) (w 0x1bcc1d380730e22 0x149c3b881a7065a 0x1ce000842d12d2 0x1cc2f3c76f1775)) (q (w 0x65428b856c80e7 0x94c02b812a8d4b 0x12f401e80cf0872 0x1f4c34d809b109e) (w 0x1e2c55d846b0e0e 0x21f45b78bc31106 0x1ccc44088430afe 0xeb40d385270ee2))) (q (q (w 0x25844b489570756 0x1c24216832d0656 0x179c00080730e4a 0x15e2f38970807b) (w 0x65de803d0002 0xf638c87251345 0x288c4b383831335 0x26e01e8b5500e7)) (q (w 0x1c1a067c3831455 0xe0c4aa42538c0e 0x1dcc067432d9316 0x33c3b98968819f) (w 0x41968b5b019f 0x25cc53d899c865b 0xe9c000809b065a 0x26bc02d869e865b)))) (q (q (q (w 0x4544588b9f0e0e 0x2d9c5f08c8d104a 0x331c49987a507a2 0x321c379832b0002) (w 0xe0c1d38bbd0616 0x2c9c6dc896c8757 0x406783ab12de 0x32944ab40cf874e)) (q (w 0x403980cf1346 0xe9c000809b065a 0xe9c5aa8a2a80e7 0x28d204dc0011446) (w 0x33e1818bf31b72 0x33c196ccc71265 0x1dcc000898b074e 0x25bc03983a90136))) (q (q (w 0x246c488409b8002 0xcb6000832c8757 0xeb648885411455 0x262c1d380cf0659) (w 0x7ba067c0010752 0x32e41d380cf0756 0x26c00087230e42 0x1cc000896f1446)) (q (w 0x26e1cd8ade80e7 0x36e2067c01517b1 0x25a4593896d0ee6 0xe9c5de81d516aa) (w 0x2ca2196c0730136 0x24221d5c6530a7e 0x1cc19689670736 0x268c1c0891080e7)))))) (q (q (q (q (q (w 0x44c580010752 0xf463e98a2a865b 0x1d643368c071469 0x15040c4442d8dc2) (w 0x1d646a386691972 0x136425c8adb0386 0xf4421cc6f3118a 0x419683a70242)) (q (w 0x28c2196c0011222 0x11ae40989330c1e 0x17fc6e0868b173e 0x22d43a585670e06) (w 0x32e437088c50932 0xf442bfc7210e46 0x24441968001074e 0x374194432d8002))) (q (q (w 0x24cc3d28b3f042a 0xdc206ec3030656 0x1c5c284879b03b6 0x1441f83010ab6) (w 0x298c61187810ab2 0x4196896e800b 0x118c06741db80e6 0x19a41d58c28819f)) (q (w 0xcb629f8c328603 0x160c60185ff1759 0x1d7461486471652 0x327c4ab43ab8602) (w 0xf460ed809b0752 0x1426329854b1651 0x12e42a1889d054d 0x48447a81d50de6)))) (q (q (q (w 0xf444aa8bbd074e 0x25a21e8c1db0136 0x26c37083d10786 0x1c1a039c07303b6) (w 0x15a416241db9996 0xe9c5aa8a22858b 0xfb455243d18002 0x15660688bbb16c6)) (q (w 0xf4434fc1ef0e01 0x1cc2ac81030046 0x1ca1e8c0011316 0x150415345599776) (w 0x1d646a386691972 0x12e4090855903de 0xf4437988c5074e 0xa9e00089110002))) (q (q (w 0x1a54300864f1461 0xd9c11d8263146a 0x3f42ff8349069e 0x1eb424c81270e06) (w 0x262c3eb83ed03de 0x32e41d48c9b1776 0x1adc3918721007a 0xfa409082a70d86)) (q (w 0x8c18b8001074e 0x7201ec07301a2 0x19c4514808f0122 0x1d64593856b0cc2) (w 0x2d5445d86f10eb6 0xe9c5de803d03aa 0x261403983b30762 0x2ef401e81d516aa))))) (q (q (q (q (w 0x98c34a401d874e 0xd241a7836704d2 0x30ac3008a26854f 0x10fc28f83b18e06) (w 0x2b21d9c0230f52 0xe7c0e9847d07c6 0x1ad418585090e7e 0x49c02580fd054e)) (q (w 0x194c24e83b309ae 0x15ac3348a2904a2 0x1d645938bd30ad2 0xc5c1f481210eb6) (w 0x22ec378807301a2 0x2ef401e81d516aa 0x2eea00ec01d074e 0x7403981d38ee6))) (q (q (w 0x28845f389e8803b 0x7401e83a7164e 0xece1f68558803b 0x9a41b3401d803a) (w 0x261a134c349069e 0x351c18086cd180e 0x8c5de81d50eb2 0xe9c593898900e6)) (q (w 0x18045e04301807a 0xeac667898707a3 0x262418086ad065a 0x1cc1d38985164e) (w 0x1cec0674301807a 0xc2c33486f30ca6 0xeae4f08ada865b 0xe1e4e183870af5)))) (q (q (q (w 0xcb41d5856d032a 0xc2c13487590eb6 0xd9c29082630de6 0x145c1c34195969e) (w 0xc2c2908c87032a 0x65637987590eb6 0x3400a83d110dd 0x98c4f08653164a)) (q (w 0x9a456d83670466 0xc5c6438349069e 0x1e72131cb270de6 0x341c57a8653086a) (w 0x147c2888a950e7e 0x309c61787cf0fae 0x1ad4186830f16da 0x1294068802305ea))) (q (q (w 0x144424689ea84d3 0x26745148c9b0f9e 0x1d64334826904c6 0x137407e8195164e) (w 0x8c379875b0aaa 0x75426c80d1094a 0x4841f48bbd062e 0x142c1d88a2884c7)) (q (w 0x1d6c59382630abe 0x8c5de81d50de6 0x2eec3b9830104c7 0xf403983a71146) (w 0x348200ec3b3003a 0xe7a01ecb2f0cb2 0x142412840738a86 0xe2448942698cd2))))))) (q (q (q (q (q (q (w 0xea44d280011472 0xc065de801d131a 0xcb65198c150e05 0x7451c83878c9a) (w 0x28e21d5cbbd0002 0x2ef400083b197f2 0x353c39f43b3803a 0x740008a3903aa)) (q (w 0x8c1d54435977a 0x2ef41d98971086a 0xecc4b881d3003a 0x302a1d5c01d177a) (w 0x49c49a8a3701fa 0x1eb41f6860f0c02 0x326c3eb8bbb1782 0x28e41d38389134a))) (q (q (w 0x3445de8001003a 0x745de89711226 0x1b443668a330d6a 0x745de80011472) (w 0xee2000c3010756 0x19a4583401d8e1a 0x28fc54385311082 0xeae2a08bc48603)) (q (w 0xece3ab8669019e 0xee63b78b5b13fd 0x35821f6cb5b1305 0x154c34844358966) (w 0x32fa21fc3ab0932 0x1bc45aa8d471236 0xeac21a8cb889af 0x19a41ef8a3f0326)))) (q (q (q (w 0x1bc446287570586 0x297226ec4d70ac6 0x32e41d584990aa6 0x137439187210e9a) (w 0x164a26ec56309ae 0x11ac345455989fe 0x1d5438185ff14a2 0x28d2235c49f0abe)) (q (w 0x10a42cd85d9186e 0x10dc4f844298bfe 0x1c841d945d98256 0x29041558a508e1b) (w 0x14c41d987210e9a 0x1bcc3ed8a3f150e 0xd4c44a42ab87b6 0x1bcc155873b9aae))) (q (q (w 0x2dd441e42ab8606 0x1c8454b8015001a 0x210454385310766 0xf6c37987db147e) (w 0x1e045ba88ac8f03 0xc0c39d47818ede 0x1dbc000801c8e77 0x14c43868cb8803b)) (q (w 0x1f6c51f8841150e 0x1bcc2b184d707b6 0x7bc66344d7918a 0x15fc21c44d789ae) (w 0x15fe2988a868873 0x331438143b38766 0x135c51186e10e1b 0x2d6c60444d78606))))) (q (q (q (q (w 0x30a23cec76f16aa 0x28fc0c983ab086a 0x19a433888a107be 0x1dbc1f48bbf16b6) (w 0x1cc221ac79d0ac6 0x18cc0cf87a79522 0x2284614843f0756 0x1c8c390874d01fe)) (q (w 0x43ce84350e12 0x1dbc1f685630ede 0x1dbc5a483810772 0x231426e43b995be) (w 0x17621f6c98b0dc6 0x1b8c26f87030f5a 0x1f844188103094a 0xfb451182ff05ca))) (q (q (w 0x262c4d18b5b03de 0x10d61f480011222 0x9fc568814f06d5 0x6942ad8005106e) (w 0x6ac06484350342 0x10a437687150e2e 0x298c41884df0e06 0x12543ee87e10fce)) (q (w 0x288c252810305ca 0x45de83e907da 0x7bc17f86e31222 0x276c4d18b5b0ee6) (w 0x254450488c31316 0xee44888381072e 0xaac582875a800b 0x1bcc4ce8c890ac6)))) (q (q (q (w 0x3261c0801d0ede 0x22d439088f11931 0x351c39d856316aa 0x85443841a58de6) (w 0x46c05f8d550d96 0x1d6c1a486690ace 0x1e7c1a98bf30e1e 0xcac09081a51256)) (q (w 0x6963b783030de6 0x17fc30c8a670df9 0x158c3aa892b14a2 0x1dbc0d282ab0fb6) (w 0x1a4a0d2c6f30e76 0xa041b642ab814a 0xb2c34e869b138e 0xfcc1f8804d0e02))) (q (q (w 0x21f409f87fb16de 0x1dbc00088771106 0x2364668404d8e22 0x289c10a861b0652) (w 0x13439886330c7a 0x27f44e787110ede 0x24466a801d1172 0x24b41a98d530f9a)) (q (w 0xc0c06481a5143a 0x2d24379873b003a 0x19b44f7404d8ede 0x34e42b187810eba) (w 0x743b78b751322 0x2d243b78bcd0606 0x13656f876f009a 0xeac1d98531197d)))))) (q (q (q (q (q (w 0x231451f8563150e 0x30143c68a3c8193 0xdb41b78a3504fe 0x1c0434e86970dbe) (w 0x1fcc3fb813f0bd2 0x7bc504832b07e6 0x2e7c0648a2b034e 0x1f3403f80910de6)) (q (w 0x3264628d531446 0x268c1cb89511692 0x24cc00089110702 0xc0c026832b0f4a) (w 0x330c52841a5800a 0x1f6c38185ff0c02 0x23140d281ef0872 0x136406e8a310dc2))) (q (q (w 0x268c1cb89510192 0x48400089110702 0xc0c19587a50de6 0x135c002804d1266) (w 0x16002804d1222 0xfca026c3d5068d 0x179c4b440c99a56 0x2d6c011895481bb)) (q (w 0x3720d2c76f0e02 0x140d240dd803a 0x179c558896c8503 0x259c11d81048597) (w 0x1c045ba86e1122e 0xb2c2f3876f12be 0xeac47e8c5a8597 0xa0400282ca86d7)))) (q (q (q (w 0x28d2140c00501ba 0xece08282cb9822 0xecc1dcccc51265 0x29dc2fd82270e06) (w 0x2d8c24787cf1446 0x25bc01180011316 0x28d43178a308767 0x27c43798be70c1a)) (q (w 0xee638183b90e06 0xece4b783b30046 0x28ac0d381ef0191 0xa044b780d10766) (w 0x26c002c001000a 0xece0c683de8503 0x16521f6c6471649 0x10a6338867d147e))) (q (q (w 0x1b6c3778c0712d9 0x2e242af84290afa 0x227465a85090c8e 0x1447a85431652) (w 0x15a442e44358502 0x29ec4aa44398966 0x10fe140843512d2 0x2ffc5c4823b1a39)) (q (w 0x25b433684c11722 0x1c1c36f89670bfe 0x25a43b983c30fa6 0x75428484d78de6) (w 0x10d447a8bbd000a 0x322140c43f0502 0x15f2064c0d10002 0x1bc42b18435956a))))) (q (q (q (q (w 0x2fa42af8434887f 0x2ca41c485090c8e 0xbe44b944358a86 0xb0c1ef44dd85ee) (w 0x10fc0c6855b8afa 0x10fe3788b550ac6 0x6cc2af855b1a8d 0x1424323843517d2)) (q (w 0x10d62a18b290712 0x156e614848f0f85 0x157c28e81650ab1 0x191c21a86bb0ab6) (w 0xe24594843f0a12 0x75425c81210a86 0x54c1ef4435862e 0x15a428e86710eb6))) (q (q (w 0x191c5f48b910966 0x1bc41c48b290a12 0x5f42478984887f 0xfa421f83c30e02) (w 0xc5c5de81d50002 0xad4523417d8046 0x23f43ac856b07be 0xfa43788be90cd2)) (q (w 0x287221fc023062e 0x30bc21f84a50786 0x14dc1c4873d09ba 0x10d4284817d0a3e) (w 0x75400083e915be 0x3440118bbd000a 0x123c50e417d8502 0x445358462886b)))) (q (q (q (w 0x1424214800f000e 0x15f42a18b290c46 0x10a637984d90ac6 0x3400a8c7f1079) (w 0x191c1f6843f802e 0x19f427f85908ab7 0x14242ad855f0afa 0x2ca437984b90242)) (q (w 0x1c5c0d5455b8a86 0x10a42ad41ab8e2a 0x140be82810046 0x12a42958c2e8853) (w 0x9fc3cc87b5106a 0xbe40d5836d06de 0x10a62148ade8a57 0x26740d387730191))) (q (q (w 0x9440a682c48193 0x6ac284864706de 0x1cb400083c313fa 0x2ef40ea80d10046) (w 0x1f3c09f82f91652 0x326c3eb8a95080e 0xa0400283890192 0xb1609084b90852)) (q (w 0x129457a8811144d 0x1c0c0d58a1d1856 0x101c16285e10786 0x1f3c3eb8511152a) (w 0xe240648c9b05f2 0x1439684b90242 0xa040688023177a 0x27ec5d642c58852)))))))) (q (q (q (q (q (q (q (w 0x236c2ff8bd304d2 0xf0c38188bb04a2 0x15b2284c5370a96 0x9a447e875907ba) (w 0x14dc28483c304a2 0x140ea82c50a96 0x1bcc1408023177a 0x1656f842902fa)) (q (w 0x2b6a0bec6531681 0x25a2140c6f30fb6 0x2b7a162c985086a 0x65c180c08f0602) (w 0x136421784f3008a 0x2efc5aa86710ac6 0x10d60f78b5a8853 0x29ec4c54509930a))) (q (q (w 0x265c214455b803a 0x1435986af0d5a 0x14368855b0a12 0x2a1c2988b348853) (w 0x22f451f8bd30756 0x2efc3388563121a 0x28fc2bf836a8757 0x1a8455786df121e)) (q (w 0x1ab42b18997008a 0x143578bbf0ce2 0x1ab42b189971b7e 0xdae00286b30d5e) (w 0x7422745098852 0x1b54368850903de 0x2bec2ca401d800a 0x127c48881c31082)))) (q (q (q (w 0x2efc14088fd0ce2 0x76a227c8c50ac6 0x1abc356844f03de 0x7436a8a310852) (w 0x36fa00ec0050da2 0x17ea0edc6b30d5a 0x372214cb6313a2 0x37600e81a506d6)) (q (w 0x28fc0d2c543150d 0x261a1b5c96f11ea 0xeaa227c98b0d9a 0x23f422782cb0d9a) (w 0x158c35789970d5a 0xc0633883008597 0x49c671819f0349 0x268464d87d70f5a))) (q (q (w 0x1b6418083d507a2 0x3444ea82cb0b66 0x3f4022808f06d6 0x1d6c0ed8671032e) (w 0x15cc2b18997177e 0x1ab40008bbd0972 0x7426c80050d5e 0x19b41fa41a581ba)) (q (w 0x2f4c329849d12da 0x1c044aa84d70dbe 0x25a44b7877314f6 0x7400286af113a) (w 0xfaa00ec1a501ba 0x27aa165c08f16b2 0xdae38183018c1a 0xf0c51586cd144e))))) (q (q (q (q (w 0x140d2801d0046 0x123c4c3401d81ba 0x318455740dd943e 0x288a1d5c01d034b) (w 0x25ba1f5c9670da2 0x268a1facb53197a 0x11ac24a82cb05fe 0x19b459587570aaa)) (q (w 0x262c2168c07146a 0xb2e6308001118a 0x15544ab82ff0929 0x10b6000875b193e) (w 0x135e2ff8a5117fd 0xbfc4ab870316b2 0x19b42be8555092a 0x25542168c0712da))) (q (q (w 0x416586d1113a 0xfac63086af0d5a 0x141d583f50b66 0x1b4434f42cb803a) (w 0xf0c00082c5085b 0x18344f442c598c2 0x374284c703092b 0x31840008a230d9a)) (q (w 0x7416282cb0756 0x332438140dd800a 0xb2c06e848f089e 0x1416283ab0002) (w 0x27a206ec01d18c2 0x287c00e876f1bee 0x144b383eb0daa 0x1b544b642c5803a)))) (q (q (q (w 0x2abc1fa42cb945e 0xeae16286e1000a 0x301a1f5c6e1155d 0xfd61d582c50dc2) (w 0x113e51a86d112d9 0x1b44462846b0501 0x19b43ab87590dc2 0x1c0a235c6ad0d5e)) (q (w 0x11ac44e828109ae 0x1abc33685b30dc2 0x141f583f5089e 0xeae1d582c501ba) (w 0x141d5842d12d1 0xb1616286e10786 0x142450f43ab8bce 0x141d58a230d9a))) (q (q (w 0xfd61628023003a 0xb1401183b901b9 0x14fc23443b98756 0x2cd448680bb187e) (w 0xfb4334819f054e 0x4846a3875904c6 0x7435686b507d2 0xb1401183c3062e)) (q (w 0xa0424f807f07ea 0x1abc06e86cd117a 0x2f9c4f642a7800a 0xee600283b90d9a) (w 0x1d5c345855f1025 0xa0430a866d093e 0x1ab446286d9146a 0x2914345442d8d5e)))))) (q (q (q (q (q (w 0x127c3ab855f07da 0x22f451787db0cda 0xee421686cd054e 0x1435786ad0972) (w 0xb14011831701ba 0x1b3451542a78756 0xf0c00282a7144e 0xa9e1d582c50046)) (q (w 0x6521dcc2c507a2 0x14ac5c089a101fa 0x1f5c09f8511152a 0x253c0ff8bc90f9e) (w 0x28140d0890f073a 0x98c2aa809113ae 0x321c3ad8adb164e 0x45de83e90242))) (q (q (w 0x7435786ad0d6a 0xfd402083c301ba 0x1b641d5802301a2 0xc5c25c82a70b66) (w 0x61dc8005058a 0x1c0088a731079 0x1abc14087d9001e 0x150c0e18188832b)) (q (w 0x1b6400e812111f2 0x65418b84b90b66 0x41ee83db07aa 0x37416283f5054e) (w 0x6ac2384001800a 0x2bd438185b50b76 0x144454a85e1080e 0x464d87cf0fae)))) (q (q (q (w 0x34400e84b90242 0x129416280230786 0x615383ab07ea 0xf540648a7313d5) (w 0x41dc8a29164e 0x12e415385b30db2 0xf0c18b80dd000a 0x61fa82c50046)) (q (w 0x164e1838102bd 0x15c200ec5130ae1 0x2d6c4c640c98a2a 0x3760008bbd0ede) (w 0x1b9c6aa80ef0651 0xe041a98303042a 0x3bc6fb8a3281df 0x1cb446483e90df2))) (q (q (w 0x448980dd0ede 0x1b8451289f3177a 0x15c0008bbd155e 0x24d206ec001177a) (w 0x2ef43b780dd1bc6 0x2eec4b840dd8002 0x406e83b081df 0xe1c39f415f977a)) (q (w 0x37451c854303aa 0x25c401183c3145a 0x244c0008bbd02be 0x27ca06ec001177a) (w 0x2ef4000876f1bee 0x2ef406e86d51466 0x2ef451c80570002 0x1b34196415f8002))))) (q (q (q (q (w 0x57c36889710046 0x65de800101ba 0x13b206ec20b1065 0x118a0afc4b30ad2) (w 0x76a0c4c5410a62 0x119c53441958ac6 0x6ae27a8ad28343 0x1f9c54587f30529)) (q (w 0x75638887dd14ee 0x2a1a0edc1ff1b05 0x18f450a42638eaa 0x1afc16442959432) (w 0x81413942a78da6 0x79e11d81e6858b 0x1f92164ce0518f1 0xc3c3e5432d89ea))) (q (q (w 0xeae29888fe870f 0x28621dcc1a71a59 0x44c086e3155e 0x256392809487db) (w 0x70c42083ab150d 0x1f3447e80950746 0xd4c6a986f30ac6 0x2d2450840958606)) (q (w 0x1dbc1f480950757 0x1204ac0011432 0xe1c1a385690af6 0x1c941ea875b0eb2) (w 0xa52002c3030de6 0x323a14ac6331512 0xee438083a70dbe 0x1dbc00088830ff6)))) (q (q (q (w 0xa5439843f58606 0x1c4404a8a1307ea 0x1f3403f80051332 0xc0c1a9873b1aa6) (w 0x450c89470ede 0x1a52002c3ed0de6 0x2eec4b240958c9e 0x28643b78005052b)) (q (w 0x28643b783ab0002 0x2fc408240058002 0x16440c5842f093e 0x6ac47e8481065a) (w 0x12b457986f109de 0x318c082c4f50ac6 0x315c518432d800a 0x10c4303860d146a))) (q (q (w 0x262c0828bd113e2 0xcb6002832d0ede 0x370461443ab886a 0x262433684f11722) (w 0x1c0438386df0bfe 0xb1e1d38765058e 0x2e5c0798a8f09a1 0x262447b851f0cda)) (q (w 0x1a5c36f85ff0e66 0x1fd454587010e0e 0x179c4aa86d7058e 0x3812163c3a7095a) (w 0x13545c882151876 0x147c336898701e6 0x1ccc4c4863d11ee 0x1a5c36f8dcf0bfe))))))) (q (q (q (q (q (q (w 0x1fd454587010e0e 0x1b5c25682c70772 0xf0a163c5e712aa 0x24e44c282c718c2) (w 0xcb40f780050756 0x262c53d8a2a858f 0x2b5a163c32d058e 0xcb625684f50dae)) (q (w 0xeae1818351068d 0xee60ee81e1068d 0x2a7c14086c31aa5 0xfb617687ed039a) (w 0xfd610a861b04f5 0x101e25884af02c5 0xc0c19483550a01 0x109c2e286ca885b))) (q (q (w 0x2b221ac4550e46 0x774111825d04be 0xd241a58d570fb6 0x5dc5ef83970646) (w 0x1472233c6f30606 0x45428044698e46 0x80c268852515d2 0x12ec51f89d90426)) (q (w 0x1cec194816502de 0x1b5c12583531aa6 0x5be07986f30606 0x1c8436586290ec1) (w 0x1b5c5748015067a 0x33fa19ec6f30606 0x1b8416c446b8e42 0x26cc48e89b70eda)))) (q (q (q (w 0x140216cc9bb136a 0x3cc0b58ae90212 0x2ba2238c3030a7a 0x134c238811502d6) (w 0x3cc36b84b109aa 0x376c4db44718606 0x1c8423589c91372 0x26ec4da8b730eda)) (q (w 0x12040f787068903 0xe3437985350a8e 0x152429e86d70606 0x1b5c0798738891f) (w 0xcf408a856c89af 0xc0c079872b15d2 0x5ac2a385350a7a 0x1afc2088c36867b))) (q (q (w 0x54067800d002e 0x21ba235c5ff08d6 0x2a5c0068b350c02 0x180443544ef8e42) (w 0xd4c6c6450990de 0x1b5c47085158606 0x16bc067452b81e6 0x13be23584ef0a12)) (q (w 0xca423884c909ad 0x11ac29584ef067a 0x1bcc29a8547091e 0xcf636b80f30606) (w 0x17fc15386090ef1 0x104462b886f0e0e 0x54067800d002e 0x12040f7833d0c3e))))) (q (q (q (q (w 0x1bcc1c683030dae 0x151c29a853d0a92 0x287c307892a854f 0xcf638387010dc2) (w 0x37216cc2d903de 0x355c4ec82d9043e 0x15241c680f30652 0x1b0425884ad0a7a)) (q (w 0x1bcc36b8303054e 0xc8c6d682d881bb 0x131c06780dd06a6 0xa9c36286c1095a) (w 0x152429e85350a8e 0x1bcc1c683030dae 0x26dc6e4891c81bb 0x248a153c9bb136a))) (q (q (w 0x32cc49789330c6a 0xe3415382d983de 0x1a6431d42a786a6 0x1c4430783238dfe) (w 0x263c4db891d0eda 0xb644dd89b5127a 0x11c65ef817685b3 0x24743078c031365)) (q (w 0xd4c19e4481936e 0x300a19ec76f065a 0x28c44998a230c1e 0xcb41a98481067a) (w 0x104a153c38d054e 0x19401b432d8416 0x5a6203816900fe 0x5dc01b81c300c9)))) (q (q (q (w 0xdc0338280806f 0xe041aa835302d2 0x87c06e80f30d82 0x108c26785010846) (w 0x1b0425684b11066 0x1bcc18180f30dae 0x10b201bc35501ba 0x2ba423481150abe)) (q (w 0x103c702843502ae 0x1354268861f0846 0xc0c07986d7006e 0x21ba01bc0dd0de6) (w 0x229c3b7899118ae 0x1c02488c50e76 0xa9c3798037001e 0x1dbc58d4037871a))) (q (q (w 0x15b451f8a9c80cb 0x12b42e984c511fa 0x118439089c90c4e 0xcec3ed81eb051a) (w 0xc0c36b83db07ba 0xe5c1c080dd0de6 0xdc10585a90022 0x27043654067854e)) (q (w 0x25720b4c4d50c3e 0x1b0470280cf0c9e 0x1bcc06e8169095e 0x7ae36b80f30606) (w 0x5a40f586c113ed 0xdc2d4820b00ce 0xc0c07986d7054e 0xde1cd80dd0de6)))))) (q (q (q (q (q (w 0xee41ed8a3f05b1 0x11bc233816f0446 0xe3423c842708aa 0xe043798d5701ba) (w 0xca401a83970736 0x3cc18186d7006e 0x30d4258816880cf 0x374033820b0b8a)) (q (w 0x355c07986d70652 0x19e3798303006e 0x5da0b7c21f0659 0x2ee0d98b310176) (w 0x101c08d852302ed 0x12b437985010176 0x11c40a040bb8962 0xb405d811b8182))) (q (q (w 0x27641cb8223004e 0xca46ab84b102de 0x19c26784d5095e 0x37401b86d70702) (w 0x9e07983030de6 0xa2c53388e10e05 0x46c2188069019e 0x1f6c1a58ad9026e)) (q (w 0x276401383b903ba 0x1b0425684b1095e 0xe0403384d5099e 0x37401b83291aae) (w 0x3cc36b83030de6 0xde0148b1c804f 0x2e62033cc370a11 0x74205dc6f30c32)))) (q (q (q (w 0x8c55d40cf8c36 0x46e3088c4481bb 0x5be32d864b0029 0xdda0e8c0231489) (w 0x1bbc68941eb8046 0x26aa140c6190447 0x8c5ee42a7996e 0x1c0a196c95905b3)) (q (w 0xa9c4db433b8c16 0xdde0f5891c867b 0xee61ba82bb0511 0x10b601187d1025d) (w 0x10d6181835316bd 0x2a82233c55f0af9 0x1c8c5d2447185f2 0x123e5e088d08903))) (q (q (w 0x17ea026c6f30099 0x24c3a144c5874e 0x13265b089ba898f 0x18c226bc4e50861) (w 0x2fd2272c7590576 0x13be59e86830d4e 0x148e01186e112cd 0xc62295c7211099)) (q (w 0x98c642454789ba 0x18f43c1455b968e 0x274c10c411b8236 0x85c6ba456b8c32) (w 0x15f62d287888adb 0x183c2bfc0230dfd 0x31e06382fc8b5f 0xea17ec39d121d))))) (q (q (q (q (w 0x95c12d817f055a 0xee3e487fb07e2 0x5fe322864f0019 0x2f0212dc671153d) (w 0x16d612582ad91c2 0x16ee391872118b5 0x28dc2e2c7631775 0xb222ecc5bb0ba7)) (q (w 0x176422a84570c36 0x16d449886af0d7e 0x93c3de803e8bb3 0xdb466f82a50132) (w 0x190c26d83f30662 0xbfc37187fb0fc6 0x138c3e340998752 0x93e1ad8109061e))) (q (q (w 0xc3411987910f8d 0x84c43742a586b6 0x93e072824f0406 0x4c08484730691) (w 0x28ba1f9c3550606 0xb2a239c839102e 0x243a26dc3171072 0x17a650b85e1804e)) (q (w 0x138c0a5811109f9 0x354c3e384bb00be 0x3941aa83031182 0x136c19444bb804e) (w 0x24c41f984730606 0xd5448780e50976 0x1bcc4dc87730ae6 0x23ac00085e88977)))) (q (q (q (w 0x102c51b89b90976 0x2ef451b440b9372 0x178426dc9b90977 0x24c41f984728bc3) (w 0x243c0728329049e 0x1bcc1818a350ede 0x4475835509b6 0x93e4dc85e1142e)) (q (w 0x93c239c39b121d 0x17a606c8c16849f 0xb2c53382d113dd 0xc5c127844f0ede) (w 0x4440ca42cb9372 0x4475824f0596 0x28a426d85e1142e 0x243a0cac9b90816))) (q (q (w 0x6560ca824f871a 0x2c82165c1c5121d 0x1d8c307862110ee 0x1b8c38883bb14de) (w 0x22e27a808a8817 0x193c322855f18b5 0xfec5a3855b150e 0x1fbc3ad444f9182)) (q (w 0x1ffa26dc6f10ac6 0x1b8c5da455b9076 0x184663f89ee8bc3 0x262407f84731469) (w 0x65612789b9032a 0x25b2127c611145d 0x25b2239c19501ba 0xdc2308c19503a6))))))))) (q (q (q (q (q (q (q (q (w 0x13dc268437185f2 0x11cc51a4621895a 0x243c30889b9072a 0x2e7406d880a88e7) (w 0x19e4443854d08ae 0x2c2460987ed080a 0x186c34686cd0212 0xb12308c2ed0c9a)) (q (w 0x1746a642c58466 0x304c6e287c68c4f 0xbb43f686f3178e 0x2eec4b6462986ae) (w 0x32dc4f7462f832a 0x18ee3068bd08c6b 0x1c1a321c0230455 0x4d4584464b8ece))) (q (q (w 0x18d4517465b9826 0x136a31ac19512da 0x288407e8a77098a 0x2d8c68c8add0f9e) (w 0x23041f6898905ee 0x3442398a290046 0x44dc819512da 0x89c02585d311d6)) (q (w 0x186c51a827304f6 0x11cc5148aef05da 0x44dc819512da 0x324a262c63511d6) (w 0x174e366864d14be 0x4964f08b470249 0x12dc2348157121d 0x19143278c5b0abe)))) (q (q (q (w 0xc3b18a37024a 0x186c38085d3146a 0x28a401188c105da 0x26e40ca896d08e6) (w 0x81443788eb0002 0x285c31a84c5042e 0x13161bd890e824b 0x113c4a78471145d)) (q (w 0x1f7429e83911492 0x28841d382e5121e 0xfb408284051312 0x28d43b18a3705da) (w 0x11cc51488c1150a 0xbe4317812511d6 0x6544b684c51342 0x8c615824e87db))) (q (q (w 0x28a429d819512da 0xb2c1f6444f88e6 0x18ba1f6c4731452 0x494238c44f0ed2) (w 0x25b2092c3ed1372 0x28d4262c1950bce 0xfb44dc81250d07 0xbf617e894e824b)) (q (w 0xab60ca82ad12d9 0x10042e94125824a 0x49412784731452 0x17fc00089b90972) (w 0x25b447580230e06 0x157c2ac43ed832a 0x16ec2c48b5518b6 0x1a3424c8b470cd2))))) (q (q (q (q (w 0x28a4460869513c2 0xc4dc84b908e6 0x28dc38185ff0002 0x25b401187010ec6) (w 0xfb451a88eb032a 0x1d7412d85588b13 0xffc19c425b96aa 0x16ec62d855f04b6)) (q (w 0x28a4460864f0c8a 0x26e425c812508e6 0x28dc31a80010006 0x25b401187010ec6) (w 0xfb451a88eb032a 0x96c200858884b7 0x49447580011372 0x8140ac886e84b7))) (q (q (w 0x316c0478b8f0a3a 0x1ae435d8d810ea2 0x126456d86690ce2 0x1a544f0868d0bb2) (w 0x31fc2ff88e1145e 0x28a401188c10e06 0x285c0ca896d08e6 0x113c51a89ef04b6)) (q (w 0x100412d8a170e82 0x2ad43ae4159824a 0xfb665b8a2e8673 0x10060ca896d0c9e) (w 0x100462d864507d9 0x27bc0ac83390abe 0x11cc514819512da 0x20ac0e8869282b3)))) (q (q (q (w 0x2c4c2c1856706ca 0x16ec62d86691b6e 0x25b446085390a5a 0x96c50b8125032a) (w 0x5620e8c4731452 0x11cc51481d10596 0x14f4131869282b3 0x127c381890f0bfe)) (q (w 0x5641fe83ff168e 0x6544b680231182 0x28a412d8a17024a 0xb0c33c412588e6) (w 0x243c3b182e882b3 0x6544b680230e02 0x26e2092c125146e 0x28d20e8c125098a))) (q (q (w 0x4944dc81d108e2 0x2ca2092c25b142e 0x2aac2ca407380e6 0x157c23386710cfa) (w 0x194c62d84bb0a5e 0x11cc51488c10c8e 0x1cc25d41d1824a 0x6541f484731452)) (q (w 0x4ba12dc2fd0522 0x1b3412d4263977a 0x27bc0ca896d07da 0x193412741d183a2) (w 0x96c0ca896d0046 0x243a0e8c1d10d5a 0x74634181d10712 0x24c2127c60d1495)))))) (q (q (q (q (q (w 0x6544b682ed0b6a 0x26e20cac1d11372 0x96e48781d1072a 0xd8430d88b316d5) (w 0x1d8c51b8195055a 0x4940e889b91182 0x243c31784731452 0x49612d8a350c6a)) (q (w 0x23242aa87630e8d 0x22dc27a849b09d6 0x11453b8acd05ca 0x21ea0cac6e30092) (w 0x3c00381d1977a 0x3c436425b8022 0x2322156c011000e 0x11c290825b84b6))) (q (q (w 0x182452c42cb808a 0x4946bd8357112a 0x1f6445082cb0dee 0xb2e042807d010e) (w 0xb2c0e8c3bf03a1 0x23240088007001e 0x1f404387d90a42 0x22840228047010a)) (q (w 0xc2c0e8834e8597 0x2324008800f000e 0xb2c02280470a42 0x21c042807d0fb2) (w 0x9c43641d19142 0x21ec1f2800115d6 0xd3c6ab8cc106a2 0x1140078b7718be)))) (q (q (q (w 0x1f40238011000e 0xda44508087010a 0x37400c42cb83a2 0x1140078acf09ea) (w 0x22740248011000e 0x1fe426d42e98596 0x1d8c45d88690796 0x1140078bbb1576)) (q (w 0x1240238011000e 0xb2c44e88a10046 0x22ec2b18afc85fb 0x22345de88691576) (w 0x224417e887b0002 0xb2c44e802305d2 0x1240088007001e 0x22da165c8c51142))) (q (q (w 0xb2c462876f1692 0x2ddc1a88d568597 0x2272174c8a1000e 0xce617482fd9776) (w 0x2f021f6c2cb114e 0xd5c09288950c12 0x21a41e58d7b0ff2 0xba444e83ed0ec6)) (q (w 0x3c46282cb114e 0x1240238011000e 0x31fc45642cb9142 0x14ec5d783ed917a) (w 0x1b0c1fb834e87fb 0x2284023804507fa 0xba444e80230596 0x22f465b88ac87fb))))) (q (q (q (q (w 0xff41a586c3175e 0x11c02282e9113a 0xff6165853b1142 0x12bc23481671695) (w 0x118c442855f1a8e 0x30ac0be8647084e 0x1da4434812f1652 0x3c29d83fd10f6)) (q (w 0x7441b48011000e 0x21b21fec2cb0d9e 0x643b988a7072a 0x44003800f07fa) (w 0x150c43643fd8596 0x325c45e8baf07ff 0x22b40088007001e 0x3c0038891113a))) (q (q (w 0x186c1f644018022 0x22541ab82ed04f2 0x1b7402380430802 0xff43b488a705d2) (w 0x3ea021c8a10596 0x22341ac81cb072a 0x1da445382e90086 0x10e1fe82cb1142)) (q (w 0x351c35a817d08c5 0x2c4c1e58669190e 0x44003800f10d2 0x1d64334846281f7) (w 0x160c62a43ed9a8e 0x18c439f80730536 0x1ce334864711fa 0x2d2c33e81bf0b29)))) (q (q (q (w 0x157c23384690e7e 0x1b2403984630a5e 0x5f41f6800f0d8e 0x18cc417812480e7) (w 0x333c39f866d117a 0x1cfa14dc52f08ce 0xa6c231864707fe 0x5f403987c7112a)) (q (w 0x21a40e8836900fa 0x3ec43d8001111a 0x224445082cb0086 0x44007800707fa) (w 0xb6444a4073913a 0x1ad436687c7117a 0x21a403e889d00e6 0x3ec43d8001111a))) (q (q (w 0x224445082cb0086 0x44007800707fa 0x21ec000888d18be 0x11c022804301f6) (w 0xff444882cb1142 0x10e008800f000e 0xd3c6ab83f707c9 0x11402186c30e32)) (q (w 0x22840438085008e 0x10e16581d106d2 0x641658767025d 0x44003800f0086) (w 0x10c3b3801880e7 0x3ee008800f000e 0x22547018c5d0249 0x21a41e58d7b06ae))))))) (q (q (q (q (q (q (w 0xba444e802301f6 0x44003800f1142 0x1dcc43d407380e6 0x3c021801900e6) (w 0x21b2021c011000e 0x3c16583670736 0x22da039c011000e 0x22840248d330fa6)) (q (w 0x3c43d824b00e6 0xbf2039c011000e 0x10c45080730e76 0x223462f82fc80e7) (w 0x1cc07dc8910002 0x10c4508047008a 0x44003800f10f6 0x1b84021870080e7))) (q (q (w 0x21a402481ab116e 0x22ec0088007001e 0x11c02280fb00e6 0x3c43d80431142) (w 0xbf2039c011000e 0x1cc1a580fb8606 0x10c4508047008a 0xf9407d834e80e7)) (q (w 0x11c02280730e82 0xda44508087010a 0x10c19c804303a2 0x1161ca82ac8087) (w 0x114462876314ad 0x228402186f31192 0x228402186f304b6 0x21b2022cb5b0087)))) (q (q (q (w 0x20044364073871a 0x5f6378843881f7 0xe409384c70251 0xe244624039915e) (w 0x229a094c0450ede 0x2f42094c12906f6 0x186c34a41ab8c12 0x6ac44a81d185da)) (q (w 0x10c0248c57024a 0x17fc638850884b7 0x312c44a8bd105da 0x5dc23f825b117a) (w 0x21422a849902c6 0x3c3b188690086 0x96e0228011000e 0xa6e377866d0901))) (q (q (w 0x492156c36104e1 0x118c456829b17ca 0x1b8c3b1886904b6 0x3c09480450086) (w 0x231212dc011000e 0x2f4212dc25b072a 0x231461587f90a12 0xf7c3b4876f10d2)) (q (w 0x3c094825b10f6 0x1240238011000e 0x10c1958087010a 0x1bc12a4129808a) (w 0x3c3b788a70722 0x114042807d000e 0x956094846108ae 0x1bc0bb838902c5))))) (q (q (q (q (w 0x118412a88c5073a 0x1c007812908ae 0x227203ec08500fa 0xe6c45688bd196e) (w 0x1da43b788c51856 0x1c00781c510f6 0x1c0a094c0450022 0x21a461587f90a12)) (q (w 0xe5443d83df0ed2 0x21c0428049008e 0x3c02286e30656 0x2160218011000e) (w 0x2f9c45e8c571181 0x1edc45b88ad14ca 0x31402480110246 0x21e021812900fa))) (q (q (w 0x22dc1db81030071 0x3e465d808b032a 0x29dc3d680871982 0x227453487cf0fae) (w 0x1d8c4538869071a 0xbfc04288c50ede 0x44003800f15ce 0x10c371832b0092)) (q (w 0x1f40628573008a 0x1dbc46240398252 0xe41bd838910f6 0x1140088007001e) (w 0x181c5e880428073 0x1a2a021c125115a 0xa2c021407d8c8a 0x150c462876310d2)))) (q (q (q (w 0x1c00780390312 0x11402480470022 0x1dcc1ca88a68073 0xe400c876d118a) (w 0x1140088007001e 0x1c007801110da 0x2a840ff893a800f 0x1854092400f85ee)) (q (w 0xe651e81248023 0x19e2021c5d7085d 0x169409240458bae 0x1262d58124808f) (w 0x21c2042c5d70b61 0x19b409240878bae 0x3e62f981248117 0x492094c5f90249))) (q (q (w 0x17dc09241898bea 0x9562fe8124832b 0x912124c5d70491 0x175c12342458bae) (w 0x96e37b8124848f 0x492145c5d70c39 0x1864092429b8c2e 0xb6637a81248597)) (q (w 0x492174c6ef0249 0x16b4092423b8476 0xce6333812485fb 0x4921a7c6730249) (w 0x19bc09243678cee 0x8fe11f812486d3 0x49211ac2350249 0x8e409243e58be2)))))) (q (q (q (q (q (w 0x90612081248473 0x49211ec23d0249 0x175c47043ed986e 0xffe44b812487fb) (w 0x49216ac2d50249 0x2e9c092440198e2 0x10e662b8124885f 0x492227cb2b0249)) (q (w 0x348c0924463965a 0x11c6593812488cf 0x492239cc010249 0x2e5c09244819a3a) (w 0x12ee67081248937 0x492262cd630249 0x33cc09244c795fe 0x13ae62c812489b7))) (q (q (w 0x492143c2870249 0x2b14092412d825a 0x12fe25f81248a13 0x492290c5b70249) (w 0x34c09245599c06 0x16266f9812481a7 0x4922d2c8470249 0xa3c09245ab9672)) (q (w 0x13c62788124851f 0x16322d6cc8b0249 0x2a6c092458d8bae 0x16d660681248b63) (w 0x4922dbc9d30249 0x2b2c09244c18982 0x17662eb8a668b77 0x4920d4c1a90249)))) (q (q (q (w 0x7ec09245f19772 0x17ce3d1812483f7 0x492170c2e10249 0x35fc0924187830e) (w 0x86610c81248beb 0x4922fbcbf30249 0x35cc092431f863e 0x1b603681248bf3)) (q (w 0x4922fecba90249 0xf4092461598d6 0x79e0f38124807b 0x49201bc5d7006d) (w 0xa0409242238446 0x2ee05d81248503 0x4922b5c56b0249 0x11ac092457d8afa))) (q (q (w 0xfce2eb83f2824b 0x562235c5d70c21 0xf343ae41598bae 0x1b7453745d78ce2) (w 0x96c11d81288c23 0x2ec403341298596 0x1c0c43486250bfe 0x22445dd87690ee6)) (q (w 0x117c208887b0002 0x1c43a8023082a 0x224422f894480cf 0x1b3c29280070002) (w 0x117e00380011122 0xfa400080fb00cd 0x2ddc092406788be 0x1c1c36d86e30dbe))))) (q (q (q (q (w 0x1dbc5de8869155e 0x1b5c209845308ba 0x444885e710ea 0x19c45840fb800e) (w 0x1bcc419406781f6 0x1b44003889916ee 0x1c6401186e310ea 0x496159824281f7)) (q (w 0xf02047c007011d 0x1c3ba43c1800e 0x14960038b8c88bf 0x29e21f1c00707c5) (w 0x1c5a34617800e 0x18760038b588c33 0x154a312c0070fb5 0x1c2a64553800e))) (q (q (w 0x18be00389cc8a9b 0x104a229c00708a5 0x1c22e4413800e 0x1056003841488bb) (w 0x240a207c007081d 0x1c5cf4635800e 0x10be003842e8ccf 0x2fb2336c0071831)) (q (w 0x1c5e7466f800e 0x131600384c48ce7 0x357233bc00719e9 0x1c1a64679800e) (w 0x1a0e003882a869b 0x34a028c00700a1 0x1c64140d3800e 0x1a7e0038b848d3b)))) (q (q (q (w 0x17c2350c0071825 0x1c4ec45f1800e 0x1ae60038c4c8d4f 0x3102036c00700d9) (w 0x1c61a46c5800e 0x11ae003846a8dcf 0x196a314c0070c51 0xb643654007800e)) (q (w 0xbac52d465b895a 0x29e053808e8ddb 0x1bbe288885519b1 0xd122d1c1030b45) (w 0xe5448546f5821a 0x289c011836a8def 0x1bde37b8a2a86d7 0x1012314c3cb0c51))) (q (q (w 0x17c2a6470f8a9a 0x12c621456b8ad6 0x96c2db80390696 0x8ac4f545b78476) (w 0x130239dc92d0e67 0x182456484c18116 0x18941ef473d8496 0x281c0cd861d056a)) (q (w 0x1d363ac87570d1a 0x207c516873d0e05 0x28ac2168023136a 0x19341b5473d8dee) (w 0xba43a647519456 0x1d9638185ff0c02 0x28b4594853704d2 0x10b401189b5103e)))))))) (q (q (q (q (q (q (w 0xb7414447759216 0x9a434682050c62 0x169c1c4861b166e 0x2ca42a5853704a2) (w 0x28b42168775144e 0x242c01189b5103e 0x22c165874c84d3 0x1b345138c070a6f)) (q (w 0x28b421682690d5a 0xe7401189b5103e 0x1bdc515890b0ea2 0x15fa134c73d125a) (w 0x10c699439d8c02 0x152e3508148885b 0x1a840e383c70c2d 0x1a321e3c6bb0d92))) (q (q (w 0xbb432386f78672 0x1d46335808e8e7b 0x28aa39ec2cb0e79 0x242c13489690736) (w 0x1dd6165819484d3 0x30723c0c08b0ead 0x11ca3c1c3550606 0x1c6426047898c9a)) (q (w 0x4c60988c5e8983 0x1e3618383090031 0xbea3c8c3a708a1 0x151c18d80210162) (w 0xdbc05a814e8163 0x1ed405887cf027e 0x273c45c87990f2e 0x9a44ce871113fa)))) (q (q (q (w 0x10046e0865e816b 0x22c2dd80490f33 0x24b417482810596 0x9a43968229045a) (w 0x141c150422d844e 0x22e43cb80b50162 0x267438889fd139e 0x17c15640b184d2)) (q (w 0x34ec0f681f5125a 0x2c4080818103f2 0xccc2fd8227045a 0xbdc19580231296) (w 0x28b439681ef136a 0x2444ce82690ec6 0xfdc04e827a8163 0x186c48581c102ee))) (q (q (w 0x289c49680c5029a 0x2a8c18d836f03da 0x29243f385471542 0xe9c28f80b10fba) (w 0x186417b832b1296 0x267438883cf0a4a 0x26d43b18a2d078a 0x2c6134872d03de)) (q (w 0x27c516860709d5 0x5dc03787630e06 0x27ac025827b0806 0x8c30d8bb70256) (w 0xfbc4da868304d2 0x6040bd8a1301aa 0xa14232852902f2 0x147c2838c2d1216))))) (q (q (q (q (w 0x2cc39887350efe 0xa5c1418293029a 0x22e4388836d06de 0x2a2c3f389fd139e) (w 0x29dc3f987e10f5a 0x7f40f68aa1144e 0x2a8c496831903e6 0x1f74524831b018a)) (q (w 0x27e134894b05ee 0x2ce174808b0eb1 0x8c05acbe513d5 0x28b439280b281ab) (w 0x2eec06a87630162 0xdec48540b184d2 0x1cda0a6c09f133a 0x7bc1f882990162))) (q (q (w 0x292418c8a8b0e5a 0x27c4ce82f70fba 0x252c134814d136a 0x2e204fca770fe6) (w 0x21845c3850508da 0x1d8c3a387450c72 0x88a058c0230e16 0x289a05cc011008e)) (q (w 0x2c451680b91896 0x1f3c52a8acd10fa 0x24b458f86eb0452 0xbdc134894b139e) (w 0x2c604f85fb044e 0x1f5453683010b7d 0x166c31e81ff1542 0x9a405c8281144e)))) (q (q (q (w 0x2ed4516414d85ee 0x9a4011814d02f3 0x18f4007414d844e 0x706538808e82f7) (w 0x5320fccdc104a1 0x27c2fd80b1016a 0x105204fc94b0046 0x8c39940b18b52)) (q (w 0x22c2788798816b 0x1d8c4da8a2d05da 0x5ec1658701155e 0x9a4011872d144e) (w 0x24b44a5809f074e 0xbb40fc414d816a 0x2cc27889b50e46 0x5ee04582690ede))) (q (q (w 0x5e430d80230e02 0x27c1d382690046 0x35405a892d029a 0xf2c530817a813f) (w 0x1c0c3b189b5145a 0x9a40118701155e 0xdac30d809f130a 0x2f0204fc0230e76)) (q (w 0x10c40f340b58c0e 0x18042ce8c3c81ab 0xe344b4414d8ec6 0x5ee4858179813e) (w 0x7c2bd84610bdd 0x270c352875a803f 0x134228810d003e 0x267437983d5169e)))))) (q (q (q (w 0x1a5c3848711053a 0x25a4181835504d2 0x2c6a00fc17b013e 0x1b843fd8a1d0f22) (w 0x252c39886ff1106 0x7c134872d03de 0x5ec4da809f12d2 0xe9c3fb8064803f)) (q (w 0x42412b83490f8a 0x442e6801903da 0x289c36a8783008e 0x9a400f86330c7a) (w 0x27c4b4830306aa 0x5ec4da894b059e 0x89c379823f083a 0x7bc4968991125a))) (q (q (w 0x9a4396817b136a 0x1e0c10a8a028033 0x289a00fc3550daa 0x8ec119801f1bb6) (w 0x5ec4da81ef0032 0x27c4b482690e5a 0x4445a48a1c8033 0xd5437980190696)) (w 0x5ec4da81ef0606 0x27c4b482690e5a 0x33 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,995364242830393397),(2,631425590184373861138412404761),(3,8006756223334684565657),(6,128657491853445),(7,3984960646211910934573),(8,15638241382),(10,128657491853459),(11,128657491853475),(12,9408848384525260234848),(14,1144036915261628574),(17,974901),(18,7969822190145161576581),(19,1148535015250239645),(21,300845505733192607123278528083850012336273),(27,4706006832039969056498352718389351),(28,6789226074625289551974),(29,589390329264606284216299573498257460174872),(30,76473782561668017872805990),(31,10847144907794861588519),(32,4353823461293957480455),(33,1630311),(34,1144045712696524903),(35,15369789542),(36,15772442726),(40,75566940483364826897465493),(42,9740061028098951421956),(43,1144013269855346753),(48,83572548509828),(49,92370050875529),(51,729663412841750553),(53,779191460716609589),(54,73753182891128349166551142),(57,869294244757651588),(61,7969961814379738636420),(62,1071985919501574352),(65,534854480019640030567171694740),(66,1053967672365301863),(67,1053967672365326439),(69,17114718310),(70,1040488),(71,11678236816),(74,1044961021591658672),(75,12101532526851584983057),(76,71947061722376946686617601022831812614),(77,2072757),(79,123156845822005),(80,609131788111892360949530804372),(83,97318457319582),(85,1053962173263577112),(88,125909316288644),(89,140204511314022),(90,6912811061),(92,140203101831270),(93,1148542162075721830),(96,74356944617484283339317401),(99,169328347652115),(100,1144052309028421790),(101,38690311993429270745948201),(103,1031438675689709737),(105,9408852905716872323174),(106,1148535565005955174),(110,8389402677),(119,139650057371774),(123,83569930969112),(124,9076870068534930620518),(125,9408978977367836885111),(127,8389140535),(130,1148541614467752105),(131,7969822189595674222739),(140,819742003801809042),(141,309521885785527021149855522857),(142,963870386419859607),(143,963870386419851410),(145,729669461565677652),(146,819752450236145826),(148,1017922379719188582),(150,4990076946455274525821426648367206),(151,16980598910),(152,74356944617485932942270613),(156,10805747849),(158,7895936133009253769302),(159,3383611),(166,4686036001307274682413),(170,9297888682611179692156),(172,1144045712696664167),(175,9408947483511224983702),(180,42374132442590650273090883088098410644),(182,4949380892003280824068868993654932),(183,1067479020399337619),(188,1008912430947082336),(189,123158255730784),(190,631424986016823653483358371992),(191,130307497607301),(194,1144019871287689398),(195,9335178535359663997030),(196,9076870068534930358374),(200,316950433490340239419535294484),(202,1071984267951915110),(208,3209981195944173182996),(209,68726255525961),(210,117659959009345),(212,77075810226508333615022182),(213,6912663593),(216,534847829968333896031388483717),(224,9408965512751597469840),(232,1062975420101042345),(233,6510092341),(234,770037394673712985612833144877),(237,107598382906348209667743789),(242,100067035119783),(245,105557411668009),(247,138553498542145),(248,174245343525658697456788782995672133869574),(253,828762947690086502),(259,815242252061605928),(268,7010591510958326489190),(269,1044961022799421613),(277,7919444009),(279,8560158545546373832840),(280,70124191579785292424700040),(282,92919941062758),(284,96218610196582),(285,100616656707686),(286,96218475946086),(287,100616522457190),(288,100617059360870),(289,819750800968704162),(290,783718705347706983),(291,819750800968704103),(292,819750800901554279),(294,849262534061933689622128803881),(295,563014831385944129),(297,8590778441),(298,9076870065234516426854),(300,604179726793211598816805068946),(301,16577388646),(305,16980598849),(308,15033401440),(318,139104127500332),(322,222849155601905810708910620676),(323,129205167038566),(325,128108406833255),(327,1148547110549250150),(330,116560313188436),(333,128108473950310),(334,139653010686070),(337,74355727132375418844422291),(338,77075773301490041740353689),(339,105559894786101),(341,1071984266475348105),(347,12885745728),(350,604185469892033728732838142116),(354,70126146975197199670255779),(355,631425589077569216715839307801),(356,604185469892033728732838142157),(357,15637749862),(358,8449581680390569140357),(360,70376663851081),(361,119686534117683002794442758),(362,1071984266945257574),(363,729669461565677620),(364,16577650790),(368,609131183944067401819221704768),(370,11437373172956055093273),(372,17114783846),(377,1396185707433091110),(381,983017480915911197966488092676),(382,15235047526),(384,123152349569120),(393,896319142197739652),(398,68725986893865),(399,6752323580378127450214),(401,38690238463182896900710441),(406,864790091280154665),(407,1396149973036613654),(411,57430765657765662059315344),(412,16040943718),(413,105561035939904),(414,125357210992693),(418,855785096552431766),(422,74356059173768196061970585),(423,140203773485158),(435,140203772993638),(436,16040452198),(440,11585104749883287748634),(441,7084364964907732607040),(443,105564391079989),(447,12550840364),(451,9076766462650938220691),(460,16980025388),(462,70375657218101),(469,9076667383459068944550),(470,1135028615890567264),(471,9335119983066211582004),(472,139650124464252),(473,7084410014100092207265),(474,128101628428385),(476,105014904578210),(478,12618536781615085559887),(480,106115691405456),(481,7919640641),(483,7785395294450169946265),(488,6913040437),(496,105564391522368),(497,11879686302),(498,131404995551334),(501,8389320769),(502,1148545463496523878),(505,74355690229874573739974759),(506,8449437547608025669768),(510,11275149415),(511,134701919838310),(512,1148547662922252390),(515,959382731590189211),(516,179227241136199),(517,38388006918205594973691949),(518,15053020601789300105250),(519,108312768168068),(520,109412279795844),(521,116009349562500),(522,124805442584708),(528,6653284013773255429744325292130308),(530,116561924366468),(531,125358017388676),(532,3136225745947647590425),(534,968391030155190375),(535,7121267469050499432550),(536,1753287),(537,89070240825423),(538,9003042532902391062676),(540,140203102093414),(543,1053962173263298661),(551,140204511060070),(553,112710814679172),(556,1148548761762930871),(557,68726456590391),(558,120407396073604),(559,122607426191521),(561,70124449807177977076711526),(563,139103590449254),(564,9408839397670125191322),(565,5132016664599325343901191979032679),(568,140204712640614),(569,1099008066819752038),(572,15302434957),(576,1108014716520022118),(581,9002835366218879410324),(582,12618036868861838139465),(583,98966247899160),(584,123615100264523036400721926),(586,117654791430230),(587,1513262256791060496),(589,1148545461617410150),(592,123159329734800),(595,12618577296968697438233),(596,1270061829732941851),(605,125906229502054),(607,9076870065235590168678),(608,1148557008570155110),(610,9408965505057231151206),(611,74357387276285060783947878),(612,138551351042112),(615,990910679573102740),(619,14967054535),(621,9076829517442761146470),(622,102266795630643),(625,55616823408919120069165201),(626,631424986976139925256530575535),(631,38690238400132502117589028),(632,140203504681062),(644,609135717120774578350027063398),(648,3383639),(650,9002835366219214913669),(656,70124449807171929561407590),(657,14362771575),(658,12953460894),(661,1148553160681832623),(665,9335106469518751998149),(667,77078245480484728254832742),(677,65289115531160426537730184),(678,106115691372688),(679,15237560108916392214578),(680,55617007930405251917725829),(681,12819243169),(684,1148555356886458470),(685,1002834194058028017549679247380),(693,477900472504160116484212858982),(694,70126147015730145602445445),(695,1144037465621479582),(696,1144036915530088606),(698,93393098625440303915671572),(699,7822234731705210650708),(700,7084364968756828586048),(702,9003074083387744747622),(703,8590786613),(708,140203102224486),(710,17046626407),(719,14094447449797462769743),(720,31133566520765790011596820),(721,11437553330685313736729),(722,75566313294082264026914918),(725,9003074085041038983270),(726,7010586999660439847014),(727,70375522607145),(728,1099004214770999398),(730,1071986465297473638),(731,5679649148818036138483153281163284),(732,609122116668419432823647404168),(733,9076870066881837711462),(734,267426484283635819374929559620),(736,4381456082568430915963916080717860),(738,8523849781),(743,12544321954009664102473),(745,9335097462319765684400),(746,1062977070777794724),(747,140202632290479),(748,14362271847),(752,8523849783),(753,31133566489239492302782484),(755,8389140533),(756,55617340025843423485517960),(757,65289927187904619238072468),(758,1008905832602181728),(760,7121267468501817434214),(761,609136625364764877852272533606),(762,1031433178601300070),(763,7010587006259187490918),(764,9076870068531105128550),(765,1396149973036736550),(766,1108014716520284262),(770,6913040425),(773,105560163524672),(776,8523849832),(778,8781681621609257156710),(779,74355948493304303560368272),(780,140200686117008),(782,140200551866512),(783,77078097856988695796269234),(784,9003002018100078125204),(786,140200551833744),(787,70126146975193350909665413),(788,1148524020133863577),(789,65289853400915678338359429),(790,529870376669163829950157144080),(791,999917878962176150),(794,69218973125745250625945748),(797,6778593335),(800,4612122918172334858281),(801,4899381289),(805,8523677793),(813,75566866754954021261688934),(814,9076798002144061104275),(817,1648378493627318318),(818,1648386740300103726),(819,11879653534),(822,1058471818124632210),(823,108314177724548),(825,64986884076261718724296848),(827,66498890031626628634001540),(828,950359038520238226),(833,106114751733918),(846,77077802618991731143016608),(847,534855083523274103454310801556),(848,106114550341785),(849,7969817698090406273160),(851,7859263336088862007444),(852,9371761233896812986494),(853,302093036513265115335368261654),(860,73752592536779443454517410),(866,73752592536779443454361757),(883,108312969625746),(886,62871263824369477196325004),(887,1022574139598789424553990078486),(890,7010591510957521100953),(891,1062978720246399078),(893,345764772171009431550445834850400467492900),(898,64878166155329),(902,138546787565609),(903,7121271975400449507472),(917,7748456757111532191891),(924,73752887684684622807212180),(926,1139539911294394470),(929,237708063957665923211175526406),(934,77078245480485830719766720),(936,131407411396752),(942,140203706269886),(943,102263239450682),(946,77078245444455931235450981),(949,2760969),(954,1071965574308085862),(955,13134545706773861965860),(956,1031423831544315944),(957,14647012050793696116740),(958,1532085),(959,15089733908562725355524),(960,1148555360443547750),(961,9003042532902390931589),(962,7822230225905956069522),(963,14056905430107817787460),(964,1139544861512597606),(965,3547417),(966,1008905834346872928),(967,3252489),(969,999917878961954963),(970,8449410519962276364451),(973,15385134061506068627506),(976,14295441557),(978,9297992278594801811496),(979,38690238463185093508186144),(981,74356833941526190025367704),(982,3514649),(983,1143983582974058537),(984,70375522623529),(992,3350823),(993,1053962173935091798),(995,9408663734191557648528),(996,3547433),(1007,70126147164364327273922692),(1011,3416379),(1012,12618104419007823659030),(1016,1139532766214004890),(1022,14499618272979467206722),(1025,3252551),(1029,73753182904656193365115084),(1030,3514697),(1033,130307497607292),(1034,14610298737421724516418),(1036,8389402679),(1037,59488125444868289422899942028556886086),(1040,1855533629716447300),(1041,316941969976585268889523978308),(1043,75566940623001157109244051),(1044,8191327264457341788313),(1048,3514711),(1052,8590762025),(1054,89070240825416),(1058,774708206148550700),(1061,3416421),(1066,3383655),(1067,1616842849465811012),(1068,3449191),(1069,1878051627853299780),(1074,756693807639068712),(1075,131403183644834),(1076,1144003375592931454),(1077,1026909785281298532),(1078,89070912028804),(1081,963859390498111574),(1082,810737003167514676),(1084,38690238463179048140636192),(1085,864780198695960640),(1087,38690238400125902631862304),(1095,47152018080079915230937104),(1096,954852191243370580),(1097,138550545735732),(1103,1135012667133272128),(1105,3210116305033915269145),(1106,1908823),(1108,729666712316706840),(1112,1134996176338190460),(1119,1008876691718070313),(1132,1062977070777671843),(1150,140204243247326),(1151,1053962173800874068),(1154,128657491853468),(1168,1396149973036736534),(1171,13208400242012121243718),(1183,8449599694786998206597),(1185,12147957909),(1198,8707894651364685938852),(1201,1135035763789889620),(1212,62870636635070970534658181),(1215,1134975282597077057),(1224,8590778409),(1236,1144006124372000887),(1250,604183656060523896177241505996),(1262,65288230010875998232559764),(1266,9002839869818506780819),(1277,1071986469257224337),(1283,130857723297937),(1285,74357940935343790536409266),(1287,55531847295017),(1309,10330505466592283009044),(1313,117108257235016),(1314,1908854),(1316,3416373),(1317,68727396433985),(1318,1148555358832369736),(1319,9003002018649834406021),(1320,1071984269763879057),(1321,1711438235534458939),(1325,62870636635070971071570060),(1329,3416405),(1332,169328482099220),(1334,3481957),(1335,69827377938536),(1338,604184865318429923084078465157),(1339,3383607),(1341,6510092343),(1342,852071),(1343,843877),(1344,8590786663),(1345,68726389776449),(1348,8707894628272794050705),(1350,9371761230047717007486),(1353,169328750534676),(1354,3514709),(1355,140204578537635),(1356,8560118005452541993105),(1363,70376663867465),(1366,9003002018649833939091),(1367,8389574721),(1368,8389451841),(1369,579421832369809290518511001762),(1371,9076798002144061595846),(1372,139646433304617),(1373,8389574753),(1374,1130524467246309524),(1375,75566055071195379099230367),(1376,3449143),(1379,117659959255191),(1382,3383679),(1384,3219739),(1391,156),(1392,1071984268623225001),(1393,134702322122836),(1394,1071986469257093289),(1396,7859114700806403817619),(1398,8412530542063915925548),(1400,73753035317191154599231620),(1403,9003002020299303198868),(1404,4706083584322330994628697533776004),(1408,9224484556820459643050),(1409,74355727132375418508853392),(1412,869295345141883030),(1413,267426484283635825972804730948),(1414,8523677761),(1415,257522057164172478927826354196),(1416,8191327264457341984921),(1417,1148555359906439351),(1418,1139536614907216041),(1419,9076626847213192241302),(1420,13134568225872584286281),(1425,1053962173263740972),(1426,1139541013557887076),(1428,1148557009576886492),(1433,8560118012050081652872),(1434,1053967671761666148),(1435,1139536614974103716),(1437,8590786615),(1441,70124486700667224745771157),(1442,8560118009301034098824),(1444,1048663),(1446,169328482099236),(1447,1148520721666203798),(1448,15637414006),(1451,128657491853384),(1453,1048631),(1454,9408708773487305965718),(1456,1040509),(1457,1387155418165714969),(1458,130857454665837),(1459,64986773391292577327947926),(1460,139101174169624),(1463,3449173),(1464,7932928714643804045465),(1465,1053962173263904832),(1466,8590532649),(1467,99517815881782),(1468,963870386016935960),(1469,130306759041148),(1470,11585127269531094761514),(1471,130856716443824),(1473,125356540428342),(1476,1053962173263806516),(1477,169328750534692),(1479,8560320698775009304709),(1480,140203706245335),(1482,8523792481),(1485,1099007517265797316),(1486,7121204404911619604625),(1488,1148557008570065101),(1489,9002826357370692771973),(1493,1040481),(1494,1148557008972873936),(1495,139105000005852),(1496,140204712960220),(1497,3136225745947647483926),(1498,8523849846),(1499,8560320691625230835845),(1501,1048629),(1502,1040449),(1504,852021),(1507,869299193029795985),(1509,8389451873),(1512,852023),(1514,8389460065),(1515,70375657103433),(1517,12544168821175362166809),(1519,119859250946199),(1521,455615133428830169469295992983),(1522,7919689801),(1523,843849),(1524,5071211541165355067697820354396340),(1525,1144053404110143552),(1531,17047142519),(1533,968375087236694163),(1534,1144013821423296638),(1537,852055),(1539,7919689829),(1543,15301681255),(1544,16912449639),(1549,1144031415488389246),(1551,7859128216003466666008),(1552,8707894651364685750405),(1554,11437512780696078565398),(1555,1955580069388444925960),(1556,1053962173263822902),(1557,139103590645886),(1560,4949472509238775234862699766775945),(1561,139104798605517),(1564,68727396434017),(1565,1099007517265797284),(1571,1581237),(1572,1135012665723715625),(1573,6778445865),(1575,1148547661311639727),(1576,869299194036560032),(1577,869299193969451168),(1583,9076622342513851834518),(1584,14362787959),(1586,105565331128384),(1587,1144019321196298385),(1588,1044961020786090153),(1590,8560118009301033877543),(1591,92366023991336),(1593,257522057164195006273020002312),(1594,74357940935341590908985522),(1595,9408668240540568117401),(1597,75566940623001156505100451),(1598,139649520476204),(1599,7919673417),(1600,1026915280959905836),(1610,2072769),(1612,1053962173263708200),(1613,1387155418434150425),(1614,16980025408),(1616,53331213426729),(1619,100067638698036),(1620,89464347776934416151093256),(1621,139100368863256),(1622,139102449475668),(1623,92367567495208),(1624,15301681193),(1627,6778593333),(1628,1135035763589218428),(1629,11437512782895235981337),(1637,138546787459173),(1638,116555279802452),(1639,139103590686939),(1641,12953493548),(1643,12214861896),(1645,94905178124557991190732831),(1646,116561186037844),(1650,117659019509800),(1652,963870387829194903),(1656,73752887702700670785831116),(1664,124825649627337670324174870),(1665,9003002018649968648388),(1666,2941257),(1672,9113790569483148492948),(1674,125352714706985),(1675,73753035317191154599469229),(1676,3210116305033915211784),(1679,9335115478367811158212),(1682,9408839395470833500358),(1683,7969822189595405746312),(1684,65288746528717261757423752),(1687,1148555359705112759),(1689,968391031162069145),(1690,819750800968704165),(1693,4611965274043434958874),(1694,8560118005452542083217),(1703,1144053408405110880),(1704,8560118009301034123397),(1705,9408668240540568248489),(1715,2924887),(1717,9076626847213796245663),(1718,999917328065290387),(1720,604183656060510382628975837316),(1723,6980034615),(1724,70124486700667224745771140),(1726,8560158545546373832856),(1728,1112518865903722660),(1731,1144042962843959422),(1733,92369782382724),(1737,1112518866104737967),(1740,55616823422429918951276689),(1742,9371720677856370925605),(1743,1139540462795399294),(1752,100066833465398),(1754,117659958812713),(1757,69827377569833),(1758,69826908061793),(1760,130857454641328),(1761,1148553157863235759),(1764,68726255525929),(1767,1711438235534549100),(1769,140202833862855),(1770,1026937274548166740),(1771,8154415749262129758261),(1773,8590778469),(1777,139646567694377),(1781,8389460033),(1786,125350835658793),(1787,8590762057),(1789,1008875042450710569),(1791,125355600904232),(1794,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e51686dd0539 0x242a00cc17b0032 0x1b8c14e804d871a 0x27c4b48019130a) (w 0x7bc45f892c80cb 0x5e44da82690e5a 0x34d20bcc019130a 0x2e4421841e78566)) (q (w 0x5e60bc890a83f3 0x26d40f783011675 0x644c282690e5a 0x13604f8969009a) (w 0x9ec01b844f0ccd 0x1e3402e861b0ba2 0xca436386c3060e 0x19400c86d5042a))) (q (q (w 0x27c4b4817906be 0x640268a268033 0x6604f89690bda 0xde36e860114dd) (w 0x13618183510651 0x5ec4da8dfb04d1 0xc0c1a9832880cb 0x27c1c0896882f3)) (q (w 0x9c16341ef9216 0x5ec00f42238e5a 0x7c11183a2803f 0x284c0f78065125a) (w 0x239c0bd89b50002 0x1cb404f89690032 0x7e1cb801984d2 0x25a40118aaf04d1)))) (q (q (q (w 0xa8a00fc90b003e 0xe4400c4065861e 0x66485801f136a 0x2c2200fc56b0071) (w 0xe6350823717c6 0x2f4204fc6ad1a21 0x12242ef417b8c26 0x2f9c4f141ef890a)) (q (w 0x8c5f289e28447 0x28243b1859e8453 0x94600089f4845b 0x130412bcabb1411) (w 0x8c5e0860d1402 0x2e5450685730452 0x38142e942698046 0xbb458a8ccf0e7a))) (q (q (w 0x18344d68a091402 0x1c043818bbd0ec6 0x6411480230596 0xa06321892504d2) (w 0x22c24d8dd30eb9 0x41412888de8527 0x113c04740d381a6 0xfb40ca86bf0472)) (q (w 0x18644d680d30862 0x28340458a510526 0x249411482cb0502 0x34e13480190c86) (w 0x41636982110af9 0x5c00a800d0865 0x7160e280188453 0x62128c53b0031))))) (q (q (q (q (w 0x160400c426989f6 0xa4e2a180188503 0x620e1c1c30031 0x14f400c41bf837e) (w 0xa6629f8018852f 0x6214ec5410031 0x126400c42a18a72 0xab62b180188547)) (q (w 0x62163c55f0031 0x159c00c43018ac2 0xd2e2b280188667 0x621b5c5830031) (w 0x127c00c43818b0a 0xfbe2c780188747 0x621f8c58b0031 0x13e400c43f78b0e))) (q (q (w 0x107627a80188807 0x620e5c1cb0031 0x14bc00c44518a5a 0x1196298801888c3) (w 0x6224cc55d0031 0x6dc00c41b98372 0x6ce0d98018836f 0x620e6c1cd0031)) (q (w 0x166400c41c98392 0x127e2c880188937 0x62260c5930031 0x165c00c44eb8b2a) (w 0x13d62b9856e8033 0x1402250c5730941 0x15cc27e44f98ae6 0x13f630d8c6889f7)))) (q (q (q (w 0x29f2280c1c70dd9 0x1ba45f245058c06 0x7e1b0801e8a0f 0xb2201cc3610071) (w 0xfa403542c988aa 0x11ae1b0846a80d7 0x16da296c6e5154d 0xda4349452f8596)) (q (w 0x734298c08f0a4a 0x63e24f849b031e 0x223a29cc2ad0ead 0x446f453b8736) (w 0x9c447453d935a 0x34c29d89608a7f 0x1dc222844713c6 0x14ee224807500f2))) (q (q (w 0x27e22a0c2ad0c59 0xab447e45438a0e 0x2a424f45478de2 0x4a449240a98982) (w 0x1bf4081861312fa 0x167c445883109c2 0x11c21c8a0d0ec6 0x14ec5048487090a)) (q (w 0x31fa094c5070dc2 0x4a4500855d8dc2 0x27e446f89e30862 0x18622afc41d04d2) (w 0xa8424f45618746 0x184450645638546 0x114411488fd0acb 0x157c2b1853b1412)))))) (q (q (q (q (q (w 0x159c25689c48acf 0x1d42ae862d05b2 0x111c222807900ee 0x1b5c30685630892) (w 0x28042af80d312c2 0x12b4692456793c6 0x278c28380430c5a 0x2164444822d141a)) (q (w 0x1d436f860103de 0x111c222807900ee 0x16742af853b0892 0x278a0f7ca010ace) (w 0x2d8450445678c26 0xc94268456b8a76 0xa22192c4af08a2 0x281c10d82b50c3a))) (q (q (w 0x150a10dc68d11b2 0x8a447e82e90de2 0x158c2b58a0d064a 0x278c2af81ef0da6) (w 0x186c1158924864b 0x1b6c3ae86310436 0x258447e86690e42 0x86e2d3864501a6)) (q (w 0x24922a1c20b0865 0x17fc2b38c3b042a 0x28343b186dd0dfa 0x14ec50486d30436) (w 0x7bc4f180d312c2 0x249411a82768437 0x82c2ff85670c0e 0x23622b3c0d312c2)))) (q (q (q (w 0x249430d83f50d12 0x10f4407878b1476 0x3b409c88df0ace 0x13440cf8417018a) (w 0x130424f86b9099a 0x86c11484af08a2 0x278c0698961064a 0x157c2b181ef0da6)) (q (w 0x10f209cc4850906 0x181c2f284171a0a 0x7a411a85d10dbe 0x3845a18433044e) (w 0x120c31a80f501da 0x8543698489090a 0x26b20f7c0d312c2 0xd4c1ae897d01fe))) (q (q (w 0x34c4b0853b1412 0x27e409488de8437 0x4a620e826909ae 0x4a430d821b03dd) (w 0x150450641298272 0x1dc03a86dd0dc2 0x1124223844500f2 0x14ec3088a0883df)) (q (w 0xc960f787028437 0x4e409489250c26 0x72c0a2412993c6 0x4e6192813887eb) (w 0x278a10dc21b1419 0x4a450081390c1a 0x4e629d82568253 0x14fc4be41298252))))) (q (q (q (q (w 0x1b743718961141a 0x1dc03a81290046 0x1124223844500f2 0x1de10a89e480eb) (w 0x1e629d85e11411 0x22c21c81f902fd 0x10d44be8079141a 0x2bc42e685d10066)) (q (w 0x1d4023829b042a 0x278c06989610daa 0x4a610f854280f3 0x24920fcc0110ba1) (w 0x5ee4f1807902f6 0xcc3c1804d0a79 0x1d44fa85d115e2 0x278c06989610daa))) (q (q (w 0x1a2c0458564809b 0x28242e4842508de 0x87c30980750a76 0x1e44928011009a) (w 0x2584023817b12fa 0x86a12bc9e301a6 0x8a425b86cb0e46 0x95c5cd85cb0c9e)) (q (w 0xc0c008804d0252 0x184c0bd897d04b6 0x258436a8079124a 0x13602389e301a6) (w 0x4e203cc3330eb9 0x149c3b688230d36 0x1d44fa84870906 0x1d72069c53b1412)))) (q (q (q (w 0x22c27586910aa6 0x12f450686330a3e 0x1a6c36e81ef0b7a 0x2024531822b0d32) (w 0x249420d843d01a6 0x120c2ff82cb13c6 0x280403a89f5090a 0x2d942de4129809a)) (q (w 0x278c045860d0836 0x120c34c86dd141a 0x280403a89f5090a 0x249209cc129009a) (w 0x2834115808b15c2 0xb443b78763135a 0x134500853b1412 0x4a64f181390252))) (q (q (w 0xab45c888fd0451 0x27e437083bc8273 0x5ee03a89f5090e 0x34c151808b0271) (w 0x14440bd82d90252 0x106c242843d100e 0x278c306807513ea 0x34e241804d1402)) (q (w 0x34c50686dd0459 0x106c21e8807159a 0x121424189e30c1a 0x280403a89f50a76) (w 0x23da026c223009a 0x8545764075871a 0x233c000893c81a7 0x4e63b787b08253))))))) (q (q (q (q (q (q (w 0x5ee28c851b0d95 0x24720f7c5131415 0x5c559421b9892 0x8a65de8b728447) (w 0x1bfa116c6bf166d 0x1b343b4878907fa 0xf84116812f0dba 0x325409786dd045a)) (q (w 0x95e11d85ba845b 0x8ec192cbfb0861 0x4c11043bd8bea 0xa8c24d40138012) (w 0x105e1a584ea87c3 0x2eea122c1dd0489 0x181c4f344338ece 0x111e0268814888b))) (q (q (w 0x1d0a224c04d0ff9 0x1341694483809a 0x7c602681f085a7 0x26201dc04d0075) (w 0x98c15b404d809a 0x6cc20b4099992a 0x199c12e839f05c2 0x2f0438086950ece)) (q (w 0x256468f847508de 0x1afc10882150536 0x1b7438f822d0d6e 0x1c6c38e812f0452) (w 0x232114cc950c9a 0x26ac114891d0c26 0x98c64a812f0132 0xedc0498482811b)))) (q (q (q (w 0x15d417288a31a32 0xc6c3e78a771976 0x1e02049c02305f2 0xce403e409985d2) (w 0x8a62328ade80fb 0x19ca116cbc112e1 0x443468a0705be 0xc0c1a88a330c8a)) (q (w 0x2fdc08d8339144a 0x8ac34c86df0dc2 0x18242c687028237 0x46e08d89f284c7) (w 0x244a170c2971225 0x11446c342e5838a 0xa5c56f43b78542 0x1b4c61d82bc88eb))) (q (q (w 0x3ce0798ade857b 0x120e0e681b90a61 0x26f4242c38d1225 0xeaa244c001090f) (w 0x12244b843ab8482 0x12f64f9822b0046 0xeaa266cb611436 0xeae36d8bf70a9a)) (q (w 0x25c2289c22b13e5 0x23c28980230756 0x146613181cd0372 0x147c150811b1b0d) (w 0x1a5c00c849b0932 0x254c3708a25083a 0x144c01189710716 0x13343b789bd0a32))))) (q (q (q (q (w 0xeac339411b96c2 0xc0c1a8811b0746 0x1b845fb8971144a 0x1dbc4de85130046) (w 0x2d846f18b6104c6 0x26a208dcb610f5e 0x4442f5802501b2 0x2fdc181835516e2)) (q (w 0x98e28b84f481b3 0xeda02cc0590281 0xe2e008849b00fa 0x362170c2e11435) (w 0x1b844b88a250806 0x72c38180d98046 0x46c4778deb137a 0x44458143ab8f5e))) (q (q (w 0x28940e4830306aa 0x8c37080d912e2 0x2ae41d540d98db6 0x4c0ef86e68757) (w 0x19143938631050e 0x11c19c8c3b1736 0xa1e6668a1483bf 0x23fa12bc25b04ad)) (q (w 0x1a4a1dbc6450c9e 0xccc3aa84cd8cce 0x1bc4156875a8a33 0x71423284ea8a37) (w 0xe8c1f7870e8a63 0x14f604084a08a77 0x6229fcbe713cd 0x191c34645418746)))) (q (q (q (w 0xe8c04788ff0cd6 0xdc20545438546 0xf0450d89811332 0x2bc201bc6190a9a) (w 0x85436a829b14ea 0x2cec4c0440b808e 0x26c22a9c76f0606 0x2345d7455f977a)) (q (w 0x15965de8a1a8ac7 0x159e0dc81cd011d 0x241a2b5c3e30d21 0x1f1c471456f872e) (w 0xb2c17182728ae7 0x15d610683530476 0x15ee11d8b711421 0x2852296c7670a59))) (q (q (w 0x2c04295458194fe 0x31da295c2b50562 0xa6447f45838606 0x32b450c458588c2) (w 0x146433385428b0f 0x11c404c844f058e 0x1e228cc2cb0e32 0x260203cc52507f2)) (q (w 0x370432f8819051e 0x372449482cb0802 0xa3e0458a150e5a 0x197c1d1861909e1) (w 0x13c60458dc10d26 0x10022a1c8a51421 0x734275440189e2 0x23fc01b849d16fe)))))) (q (q (q (q (q (w 0xab45c888fd0eba 0x251c14784010a86 0x22c174872d142a 0x1d746e48332806f) (w 0x149417683cf1252 0x28542b7808b006e 0x29ba01bc5870b02 0x286c147c6dd199a)) (q (w 0xde2c38a15006e 0x20e2147c28f1429 0x15ec4c0449d8ede 0x1dbc5258b3b0dc2) (w 0x154c24e892906be 0xdc4d88587050e 0x12143c581142a 0x20e449444f18496))) (q (q (w 0x286c14388e309e2 0xdc4d8876f051e 0x15bc50a85870e5a 0x1a2c237880a806f) (w 0x11c00886d50b56 0x61a143c08b006e 0xb1c04c4187811a 0x10c45c883b6851f)) (q (w 0xdc21c808b050e 0xede66e855e850f 0x116a143c2871436 0x33744d88287088a) (w 0xd4c54444f18b0e 0x172c237868a8a87 0x1dbc4c882868aa7 0x15ca2afccdd1362)))) (q (q (q (w 0x157c49480050a86 0x286c181856f0e5a 0x26c42788981076e 0x162c3803719ba) (w 0x28643b78a81050d 0x26c401b80050c9a 0x16143844519ba 0x52c69382b3014d)) (q (w 0xcc1af86270816 0xa6c10a85d10052 0x23a01bc6d5008e 0x37545e040a78386) (w 0x14643ab82ad0b12 0x2594174808b0e32 0xa52143c565000a 0xa1c50c876f000a))) (q (q (w 0x144b280230786 0x94439f42878a7e 0x353c61542958d9e 0x32dc4f942b39466) (w 0x1dbc51c82b3076f 0x35c43442b38ee6 0xacc5dd444581c6 0x1b541af807689e3)) (q (w 0x138c395808e80ef 0x21a228cc10901ae 0xca43638307171e 0x85436a835f01da) (w 0xbb44de453f80ee 0x189c11d8bf7155e 0x14fc023840b15e2 0x85436a835f0536))))) (q (q (q (q (w 0x14fc3c48a388a7f 0x92229fc2150daa 0x189c3c1827705ba 0x1b541af800b00ba) (w 0x2ff41944249842a 0x924434830704ef 0x14fc03b82150daa 0x2dc229fc35f0c36)) (q (w 0x2fdc11d8a250606 0x150e1af86df0dc2 0x150c29f8c7f1465 0x2abc1d8453f93e6) (w 0x12162428bf7137a 0x286c36b8c1b02f1 0x14fc47784870002 0x2d24512453f890a))) (q (q (w 0x1dbc6ed823b17f6 0x1aa4243848506a6 0x121629f82151466 0x1b5c00480e11ae1) (w 0xec624283b0890f 0x1bfa29fc76d05a1 0x13c44b845438566 0x30922afcbeb0736)) (q (w 0x11c0c445658046 0x7fe0ff84ee8adf 0x1012277c4f70599 0x17ec04783a70372) (w 0x15b46a882270472 0x5fc37b8d868adb 0x15ee32885b48ae7 0xf942bd815b0749)))) (q (q (q (w 0x15cc259815309e6 0xd2c0ce84eb0546 0x361a0adc2d90536 0x13ac23f84b38932) (w 0xe8c056807d0d2a 0x8e4133815b011e 0x19f420b415b8536 0xa402d85d5011e)) (q (w 0x56c30a827506d2 0xe9c07e8103144a 0xbdc01185fb066a 0x23bc10b829b12e2) (w 0x13aa02dc2ed06c2 0x5fc30a84990cfa 0xa468c85d5144a 0x16c11382750096))) (q (q (w 0x1f3c53b82170536 0x25c41b088ef16c6 0xc39682e505da 0x10c202dc97107d2) (w 0xda411c81950c2a 0xa6c0e681b9011e 0xd5c02d898c82b7 0x1dbc4de83b10eda)) (q (w 0x11c14d8b8f1436 0x10a44c6405b8ec6 0x89c11d88ef074e 0x16c6a88627080a) (w 0x56c1d8897105da 0x286c3b6876f137a 0x1d8c023829b171e 0x1dfc206879a80b7)))))))) (q (q (q (q (q (q (q (w 0x7f40eb8283094a 0x2e2c1b68a1b144a 0x29243f382690806 0x23c3ee80af020e) (w 0x8d411c85fb10d2 0x8c4ef88c7044e 0x1c441d8897105ee 0x153c2548a1a820f)) (q (w 0x1f04206826915a2 0x76414181450f76 0x3f40c0827f007e 0x4fc2fd892106da) (w 0x34ec22287cf14ee 0x9cc0f682050632 0x319c4a98711020e 0x16cc1bd8391134a))) (q (q (w 0xe9c011829b0496 0x263417b8361080a 0x1092083c3b112e2 0x13f406781050546) (w 0x11fc03840cf8ca2 0xe8c02f80ad0d2a 0x41c06783a50782 0x1cb41b0801f080a)) (q (w 0x56c17683b10536 0x1dbc4de805b0eda 0x18f40ff405b8ec6 0x33e03a8954815b) (w 0x2d6a082c1cb0809 0x11c2e641078ece 0x6e616d86a08303 0xa8c275819b0ae1)))) (q (q (q (w 0x31fc4f841d788aa 0x7f627f84c083b3 0x19842ed82d90add 0xeca0ffc2270bfe) (w 0x1d6c312861d0586 0xb9635682db8eae 0x104a19ac291073d 0x6dc04743b38962)) (q (w 0x17c38741b78392 0xd6c1388039081b 0x7e2f8801e882f 0x15341ad80390809) (w 0x9941a6442580be 0x22c21a6c6bd084a 0x1012212ca1901d6 0xbb41388039067e))) (q (q (w 0x21a2138c35b069a 0x36c1a6c83d0a5a 0x4f609e89088853 0x2f1a23fc0d71201) (w 0x9c613887c70796 0x55201cc1b90071 0x3ac2144155872a 0xbb45ce870e81d7)) (q (w 0x7c1ad834d0212 0x23a0dcc03904e2 0xd360868341178e 0x3ac0dc805d0282) (w 0x7c1ad82370466 0x1bd2075c03904e2 0x105c0dcc68307f2 0x8dc1a6441786b6))))) (q (q (q (q (w 0x3ac20b434d882e 0x99427d8d2881d7 0xd6c5e38405066e 0x10a61a684170072) (w 0x153402f84fb0291 0xe41ad80eb0852 0x1c3a075c4d9069a 0xe41ad805f04ca)) (q (w 0x48c4834265882e 0x52407582690466 0xe420b834d0282 0x75a091c26506b6) (w 0x10a603881d788fa 0x15340b8853b0a01 0x5240758c5107f2 0xd6c1a682650282))) (q (q (w 0x186c48680eb8072 0xe462883f904f6 0x24021fcc26506b6 0x31411383f90bc6) (w 0x7c20b834d0282 0x48c132835b0072 0x16346de40eb81d6 0x3ac201813c8247)) (q (w 0xd3413281490282 0xd6c01c84170466 0xbb413d85ff0246 0xd6c00f827104ca) (w 0x2c3c1c98d9c8247 0x286c61c841b1472 0x10b420182f90b3a 0x27cc4b889a51466)))) (q (q (q (w 0x16340918a250762 0x9ec1df85ff0c36 0x9c400f82ed080a 0x9940a080c50292) (w 0x3ac01c834d06b6 0x17c2a683448073 0x3ae01c835b04be 0x296c14f81710851)) (q (w 0x3ac0a080310a76 0xe458486a106b6 0x1dda091c54d05d6 0x4f621587e91ace) (w 0xd6c58486a10281 0x996584854a82e3 0x5344f883951201 0x27b410782719282))) (q (q (w 0xe400f862913e6 0x20f4100827085d7 0x9841ad806505d6 0x18a44f989ed0072) (w 0x1c2024271803e 0x290c0b887390686 0xd6c13886ad0d76 0x5c2138c03904da)) (q (w 0x257a175c10901b6 0x814101827184e2 0x85c138434d8072 0xbac1a6883d0426) (w 0x52a138c03913ce 0x36f21a6c1cb04d2 0xfe600f85ff0dbe 0x105e38b84ab0d55)))))) (q (q (q (q (q (w 0x106620c863f0b79 0x1bbc68082af0cc9 0x217c02a8441100e 0x10ac22384490f1e) (w 0x76c53687ea80ab 0x1c54141863706da 0xbe420b841900aa 0x2444bc89a50926)) (q (w 0x10141d3854d077e 0x1b7c1ad81210496 0xb400d826d0bfe 0x10ac107895313be) (w 0xe410b8a330b3a 0xd1a00dc01f0c52 0xfec39c809f0d6a 0x289400d83c7000e))) (q (q (w 0x34cc130835b07f2 0x85c3148031006a 0x7c02180fd0072 0x6c29689708037) (w 0xc40b88629069a 0x9c401c835b0426 0x14b400f401b803e 0xe8c015849a806b)) (q (w 0xd6c10081050a9a 0xae0e5803904da 0x72c08285410a99 0xac22e857100ab) (w 0x9a41a68d2901ce 0x9b41ad80350396 0x7c0218d330072 0x6c138874105d6)))) (q (q (q (w 0x80c314822c8057 0x21a201ac5ff0072 0xac01a809f8c52 0x48a00dc2eb0036) (w 0x1a8450d81490a5a 0x2fec584834516ba 0x7c1ad830f0212 0xe8c21485008057)) (q (w 0x41450c854d072a 0x286c296814d0396 0x2dc44a38a150c52 0x22440f08201040a) (w 0x984136801f06b6 0xd601c857712ca 0x52c2a6853b14b5 0x286c29681cb020a))) (q (q (w 0xd4018802d0c52 0xd6c138801b0056 0xe4130826d003e 0xae1ad82648037) (w 0x23c13c8341178d 0xac69480358d06 0x39e11786a106b6 0x2f5c0a6c767013d)) (q (w 0x7c2168873107a 0x39e073826905d6 0x2d120edc3c90de9 0xe41ad81dd0372) (w 0x5c408680348373 0xd6c07380358062 0x39e0dc822f0072 0x8bc01c835b0069))))) (q (q (q (q (w 0x100c09140358036 0x5c406b890683bb 0x39c01a88910212 0x64200dc01b0372) (w 0x97420240358e16 0xd6c11b86a10072 0xd429381dc81cf 0x1cb403583a5088a)) (q (w 0xf2c062823303da 0xd601c8327077e 0x2be4035c46b0749 0xc412e8261003e) (w 0xd40aa8785077e 0x8dc350814901ce 0x6c25c823306b6 0x6460b88039064e))) (q (q (w 0x5540c883931221 0x5c4119801b006a 0xd6c11b86a10292 0x1d9c29d403581ce) (w 0x1db429d41919472 0xe4c14f8a5b0322 0x1a8401c825d06b6 0x1ac3c24191846e)) (q (w 0x1ae01c8327003e 0x1ac222876302a9 0x6c25c819115f2 0x52412e82610466) (w 0xc41ad82370d42 0x39c1df83cb0a9a 0x1ae01c8171064e 0x1ac01a82d711e9)))) (q (q (q (w 0xe40b88233064e 0xb60168978806b 0x1a8401a83410809 0xe412e835b046e) (w 0x3f409e895e806b 0xc44b3896b02e2 0xe40f68213042e 0x1ae00d801f0dbe)) (q (w 0x1ae035807310e9 0x7a039c763013d 0x1a0c13c85ff1502 0x27e01a835b03b6) (w 0x22c41c9861b0449 0x9e401c809f00e6 0xd41ad81db0d06 0xe8a035c06b062e))) (q (q (w 0x412016c02d09f6 0x1ac016854d09f6 0x1a0c00d84b90072 0x1c01a835b03b6) (w 0x13ac0f78570805b 0x1c41ca81750db2 0x15341a18a5b03ae 0x13ec082853b0246)) (q (w 0x81410181e30c52 0xe400581e10402 0x76c341801b0972 0x1e003803506b6) (w 0x6c25c84fb0245 0x4245ae8035068a 0x1c016830f06b6 0x15341d1849a800f))))))) (q (q (q (q (q (q (w 0x15408285710a16 0x76c34181cb0c52 0xb6003803506b6 0x28c44f885c11445) (w 0x7b43c28c39072a 0x80c10284b90dbe 0x240429686fa80ab 0x52c0de806b9212)) (q (w 0x4242ff81ed00aa 0x6c01680070056 0xe4102801f0c52 0xd6c0ed868304f2) (w 0x18a40354055806a 0xb400f803903da 0xd6c0a581bd0036 0x85c436401b800e))) (q (q (w 0xe40a581bd0036 0x1c015810906b6 0x53437e401b80aa 0xb402a801b0062) (w 0xe4003802b0212 0x9e42ff801f0dbe 0xd41ad81db0d06 0xf2c22e84f4800f)) (q (w 0x1b2427980310806 0x5c40158345162e 0x1be45b88bfb0086 0xd40ed80070222) (w 0x1e01c801f06b6 0xd6c07581330819 0x1e01c800704d6 0x1ab41e98c3b0519)))) (q (q (q (w 0xb8c0868d6b068a 0x1e5416282b10cce 0xd6c1868233040a 0x1c5de89aa8037) (w 0x20f418787c713e6 0x7e02f805d0036 0x11fc0a083c30391 0x4245de89f30f8e)) (q (w 0x1c4d586df061e 0x27b41ad85ff003e 0x240200fc6070c02 0x199c16e810d0aa2) (w 0x6c00f883d0c4e 0x17fc303860113da 0x1b7c382401b86b6 0x6c53e401f8036))) (q (q (w 0xa9417787c68057 0x1b5c28a402d861a 0x3a436a85148063 0xe636f8542806b) (w 0x1c4d98b0d1449 0x6c37f4055892a 0x15450f84310bea 0x26cc51286dd0ed2)) (q (w 0x15601580d5000e 0x2e8a035c6d702f1 0x2d3c0b040718da2 0x35b40c9851704c6) (w 0x44425a85190186 0x1ce1ad85eb0806 0x21ec0388c391375 0x100c021801b00e6))))) (q (q (q (q (w 0xdcc11b85eb0dbe 0xc0c18f8c5f16ce 0x1be40888b17000e 0x154447d401b86b6) (w 0x27e003811106b6 0xad44de83b504f1 0x22411b833707b6 0x51c201809f0102)) (q (w 0x8c088835b00ba 0x6e003801b12b2 0x8dc11d804300e5 0x21ec1878bfb070e) (w 0x44458b80070036 0x23ea00dc35b0df2 0x15400d800701ae 0x21ec07188fa80e7))) (q (q (w 0x2c5c003801b00e6 0x1541ad86f90222 0x44401585ac8037 0xcfc581407380aa) (w 0xd6c01281b10392 0x100c03986f90222 0x7240a4402580aa 0x10c588409f80be)) (q (w 0x8ec04f808f0336 0x9403d8b71046e 0x154088835b0806 0x7c00d402580e6) (w 0x2dc400fc23b004a 0x27e02a86c906b6 0x14fa06ac303063d 0xc7c48689110dbe)))) (q (q (q (w 0x94181803500e2 0xd602a81111202 0x1dcc01a8bbb11e9 0x25c201ac01b004a) (w 0x17fc12a8bbd0072 0x2dc462f82790d8e 0x8dc1ed82b50586 0x174039801b06b6)) (q (w 0xe602a81110df2 0xd6c01c85510069 0xb5a01ac0550222 0x21b431284e31776) (w 0xd422e84f50ee6 0x9400d835b162e 0x1be404f84f30336 0x6e03980550222))) (q (q (w 0x2fea012cbbd12e1 0x15400d835b003e 0x104416585208037 0x6c021823b17f6) (w 0x15408886f9162e 0x144c49a401b86b6 0x7e1aa858301b2 0x1b4451981f11471)) (q (w 0x2a344f9816d0daa 0xf0c34b86df03f6 0x434181801f0ee6 0x160c4ef88c7126a) (w 0x91413b401f86aa 0xd141a486ad04b6 0x4340448303003e 0x96a00fc3550b06)))))) (q (q (q (q (q (w 0x5b41a28349048a 0x286c07686d70652 0x4340448303003e 0x7e5de83550b06) (w 0xd61aa83030141 0x17aa01cc6e10455 0x1561aa83030806 0x2542039c08b097d)) (q (w 0x1184275409f8732 0x7141d240a1858e 0x188c0ac40d9880a 0x186c1d186930d2a) (w 0x3a62b3840481cf 0x114a075c26907e9 0x23ca082c0df01e2 0x24f43b981238526))) (q (q (w 0x181c06984628267 0x17c37e82d10bfe 0x1b8418189530f8e 0x25443b781290036) (w 0x6dc0a040d3927a 0xc9c351810909f6 0x211209ec355040e 0x17c09e89e5005a)) (q (w 0x354c3e386d100e2 0x13645de895301a6 0xc0c49e824b0036 0x250409483550972) (w 0x24f46f5809e805b 0x24dc01689150c26 0x9c479402d9282 0x1eac028407192a6)))) (q (q (q (w 0xd4c33c832901da 0x12c435d86d70606 0x1c449b4051895a 0x24f45de802d128e) (w 0x24f42f38950805b 0x2eec0164071805a 0x19f40b284ea813f 0x9f416387570fe2)) (q (w 0xa5412886f3073e 0x1da43b982b3025e 0xc5c49e8071013e 0x141c2fa4071805a) (w 0x6c26c89410862 0x1c44a389150252 0x31fc4a04071929a 0xb4011807101a7))) (q (q (w 0x2e846cf8b2280e3 0xb2094c9530c9a 0x23ca09ec93d0bce 0x4f44a880710712) (w 0x4f620e8d0280e3 0x25343078bc10059 0x1dbc4a8856300e2 0x2544099893d013e)) (q (w 0xb649e809f0ede 0x19a409483d11299 0x1d0438c84711626 0xb1a038c02d0796) (w 0x8c391875b1576 0x254401686f30796 0x250204fc94700e2 0x4a628d89490a0e))))) (q (q (q (q (w 0x18044a8857f0eda 0x4a405941338166 0x1b4c099894c8253 0x1c401683cb0d5e) (w 0x5263908d2e8267 0x1afc05d85af1229 0x536016839d0ab2 0x8c35f8b510591)) (q (w 0x1bfc303894082ab 0x5344a681550166 0x2c8c09983cb0046 0x34a099c02d0292) (w 0xf2c094414d8046 0x14943484129805a 0x13aa0aac74b0666 0x5862eb81598ace))) (q (q (w 0x554327814d1299 0x4a415082a302c2 0x52459181330eda 0x251c0388951013e) (w 0xe544794071805a 0x8c2b18c80813f 0x1d9c3b1895104a2 0x1c44a989410e02)) (q (w 0x23ca038c9470046 0xb40388937071a 0x4a6669802c80e3 0x1492099c18b011d) (w 0x1c943ad80e90332 0x254c3798b5d1b86 0xdf44a887630eda 0x25020a4c02d0616)))) (q (q (q (w 0xccc275414d8456 0x36403c85250d0a 0x1d8c3b68953038a 0xfa41ca89510006) (w 0x52449b8071005a 0x4a449b8bbb11e6 0x27c5b0895080e3 0x1c41e58953005a)) (q (w 0x53448a4071805a 0xd4449b802306ae 0x24f2016c02d00e2 0x1b8c0a64071955e) (w 0x1e60168939122a 0x22c5c88dc11645 0x1b8c3818be70bfe 0x1e4176802d1272))) (q (q (w 0x1b8c03885471282 0x1c204fc02d1272 0x1c601689390dc6 0x2f9c2ff84390801) (w 0x1b8c4a084310e06 0x27c396802d1272 0x1c603c807105da 0x31f203cc4a703f9)) (q (w 0x24e43718abb00e2 0x11c0fc4071805a 0x16a418886ca813f 0x24e437180d28253) (w 0x34e5d8894d005a 0x48c0698bbd12a5 0x34e016893914f6 0x116a091c00902c5))))))))) (q (q (q (q (q (q (q (q (w 0xdd43ac41498c1a 0x24e20a6c6690c62 0x34c4a8802d01fe 0x1c60388950805b) (w 0x34e256841d09a1 0x23cc01683951279 0x31fc4db402d80e2 0x158c65b89b680e3)) (q (w 0xe541cd89590a92 0xdb40c1828482ab 0x1134141871506e2 0xe544d8416385f2) (w 0xe544d5415582aa 0x96c25f415582aa 0x51a0b6c2fd047e 0x12820a3c1451b16))) (q (q (w 0x6cc053417193f6 0x14dc341868c814f 0x113c174808b0596 0x1a34292874c82eb) (w 0x5e622782e90116 0x2ada0c1c60d0e09 0x18f4529418b883a 0x125c3b584208323)) (q (w 0x6e62af89128363 0x219c14482b90311 0x76e15a875883af 0xeba0eec3790059) (w 0x18943ad41e18c8e 0x7c6173802c83c7 0x144442a881b0919 0x4b20fcc6e90856)))) (q (q (q (w 0x2df2096c3bd0476 0x257a100c2ff0776 0x2562103c96b0c1a 0x181c4af420f81fe) (w 0x44416b8058844b 0xa4c482400b8016 0xa641d640599972 0x844016405980b2)) (q (w 0x23940008a108423 0x8be00088e8845b 0x5c00680150821 0x826104802c8467) (w 0xce416c84310329 0xc0429242458902 0x976241869509d6 0x158c2338533030d))) (q (q (w 0x119402c41878d9a 0x1b3c2a28b2884c3 0x7843b2896a84c7 0xab416385230b12) (w 0x1c641f480990116 0x25c44b78a7d04cb 0x1c1c3b4876f0ee6 0x245c02380ba84d7)) (q (w 0x257c306861312d6 0x9b636f86e312aa 0x2abc4b783c304c9 0x9ac012826d044a) (w 0x89636f8926804b 0x99636782511ae1 0x287c4c18c4b1255 0x9b6328802c84d7))))) (q (q (q (q (w 0x10c2138ccab11a1 0x95c4664277895a 0x2374306861311d2 0x1b7447786df0116) (w 0x9f636b865a84f3 0x8c46880271195 0x262141c6dd11de 0x9e43834285855a)) (q (w 0xab43ae42798ede 0x1db42938878853f 0x1a7414f8555033e 0x235c1e5835108b2) (w 0x1a5c14188e304f2 0x8c46886e111ca 0x1b7c36e88ef0116 0xa0e011827084f3))) (q (q (w 0x23b214fc6530155 0x233213cc2790506 0x5d638c81751942 0xa140ba8647053d) (w 0x5d638c808b1722 0x23a2141c2990155 0x235c0ba858918fe 0x22c13c87191626)) (q (w 0x1dbc5a8817882eb 0x57c055429f91ae 0x19141a084c50862 0x4421c80470c9e) (w 0xa7c16888e90172 0x156405988d70ede 0x1bcc0ba88ed04f2 0x2e632785528167)))) (q (q (q (w 0x292c46b415f8022 0x123a14fc27908b2 0x149412080e906a2 0x1bcc156833300e6) (w 0xa963098c3880e7 0xa94039849d11ad 0x57c474829f0e9e 0x2ec05588cd0c26)) (q (w 0x1afc35787210e46 0x22c0ba88ed0166 0x232a039cbe704f2 0x118414140b3814e) (w 0x5d628388dc8177 0xb1c04c800f04e1 0x18cc5de88ef0e32 0xb432386530156))) (q (q (w 0xf0c32688e90caa 0xa4c465400f8dc6 0x2ca4368848e84e3 0xb1c05586530507) (w 0x13aa14fc2710bfe 0x1d5c33886810166 0x2ce38c8271053e 0x3c163816111ad)) (q (w 0x2ca446980ab0d0e 0x2cc35686f31866 0x191c141400f84e2 0x3e2ff8271001e) (w 0x23740398bd111a5 0x23a400781790c02 0x2122039c719175e 0x262059cb1903f2)))))) (q (q (q (q (q (w 0x191c05582c714fe 0x2ebc47480730ca6 0x5d447240738e32 0x2ec323854702f2) (w 0x3e38c800f00e6 0x23bc5de8b6911ad 0x1674059400f801e 0x2ae13c870080e7)) (q (w 0x2ce1d9830f0d95 0x2b7a05dcbbd11ad 0x144b24175838a 0x9c628389ec800b) (w 0x268a141c29315bd 0x6e451c42938ebe 0x1d8c28d8970853f 0xcbc4b783a70eda))) (q (q (w 0x103c26942a58aca 0x2ab4527840e855f 0xac627b84ad1a06 0xd8404481b50d3d) (w 0x6d620184c08113 0x32a215ac25b0259 0x1bc429c404f809e 0xb1614883a08573)) (q (w 0xb216bc3970059 0xe4401642dd870a 0x836106802c85c7 0xb210ec21d0059) (w 0x195c01642e78caa 0xbbe324802c85d7 0xa22146c2910519 0xa4403742898522)))) (q (q (q (w 0x886148822080df 0xb2188c2910cbd 0xf8c016431f9666 0xcbe336802c864f) (w 0xb219bcd170059 0x16c4016433f96f6 0x5be0b7802c8687 0xb21a2c2910771)) (q (w 0x12ec016434d8b6a 0x4e148801286b7 0xb2111c2910445 0x308401643718aea) (w 0xb62b5802c86e7 0x75a06cc29101b1 0x8bc4db41d78522 0x106c0fc8820845f))) (q (q (w 0x22a2148c4a50b3a 0x54006837580ce 0x8be1178a1486f3 0x25d44c0800111a5) (w 0xe16300837086fb 0x1b3432c82991651 0xe2630d8c3a870f 0x10f21bcc01706f1)) (q (w 0x11b440380970362 0x10ac14881f900e6 0x1ce301841b0b3a 0x25e46e800113cd) (w 0x1c640d8c2e70529 0x23b40008a1883f3 0x367c13183788523 0x55c0bb42638e82))))) (q (q (q (q (w 0xe4e06880928723 0x26f21cacaaf1379 0xe5e38082b38566 0x8c1cb82e31225) (w 0xe761bd8912872f 0x186c1ab8d7d01d1 0xe744de439f85da 0x2b921d0c4f1073b)) (q (w 0x13ac32283a30ea2 0xe9630d85711c0a 0x81404780610461 0x55c29888690746) (w 0x101c26a83a50a2e 0x186c5db81c505da 0x8c6369829701a6 0x21a42d482050579))) (q (q (w 0x2edc118815302a2 0xa8c04a42318c36 0x138421b8702812b 0x1f843d688310256) (w 0x263411381030aca 0x1142e485a504ea 0x74064864509aa 0x13ac34a86930aaa)) (q (w 0x20403f83a3013a 0x2894118817700de 0xa5c0e28bb701a6 0x8c09080c51226) (w 0xbb430d80950da6 0x764f98643126a 0x10c40d085f51319 0x8e42404045944a)))) (q (q (q (w 0xd2c24c808f1b0e 0xb641c5862f0746 0x56c022841d095a 0x1eb40938be501fa) (w 0x25400e831b0fae 0xbe449a82ed0c36 0x26f41d089a50c86 0xedc519839709e2)) (q (w 0x16ea00ec02313e6 0x147204ec3690472 0x361c40581570d5e 0x9d4240867d098e) (w 0xb64023861b0c2a 0xe9c0a9819c818b 0x263432285fb1b0e 0x89c1f2823b0d1a))) (q (q (w 0xd2c27584f3018a 0x32616c861b012a 0xe8c03e84b309d5 0x244c04e80c9011e) (w 0x130c16c84a30a3e 0x10ec0ad804517b6 0x186c04a89f317ce 0x12c00089bd05da)) (q (w 0x1f3c53b82f9184e 0x3f40118703152a 0x326c3eb87ad024e 0x11600e8a1b01a2) (w 0x7450d80010739 0x28ca022c045134a 0x116022804b876e 0x49e0fa81dd1349))))))) (q (q (q (q (q (q (w 0x24d2095c11b1471 0x7450d8045097a 0xc845498126803b 0x7406e829e808b) (w 0x24d42af812a803b 0x244c00e89710762 0x46e08d8934803b 0xeac14f41278762)) (q (w 0x6861d8893502b7 0xb82095c1b90255 0x6e451c83e90006 0x77600082e0838b) (w 0x26f40e2812712e1 0x49e0dc8a3903ba 0x24d40e2c09d011d 0x7f41d583a305b2))) (q (q (w 0x5dc28b81530a62 0x2bc404f8033005e 0x49c00e819f0242 0x12e402381b91472) (w 0x361c00089bd0022 0x13fa017c64f0c8a 0xce24d84eb0932 0x289416c80c90389)) (q (w 0xdec05b89a50126 0x1bc12b8177131a 0xcc1d1867d00c2 0x85c43484b702ae) (w 0xeac49a82ed040a 0x7b419087cf14ee 0x193c3228d87005e 0x740cf88c70242)))) (q (q (q (w 0x3440dc8a39024e 0xcdc489848912e2 0x26f400884b9008e 0xd2c27f402f8002) (w 0x25424d84eb0a4a 0x11c017880b0546 0x740cf81210022 0x44de84b9024e)) (q (w 0x24d41df839e805f 0x2a4c022898d134a 0xd5c297404594d2 0x184636409385da) (w 0x15b41d38c670bf6 0xa9205bc37b080a 0x32406280fd044e 0x3161a584eb12e2))) (q (q (w 0xa42ea867d0c29 0x314030826f04ce 0x254047834b09d6 0x1f40198d868053) (w 0xa403c8a248067 0x263405b80330746 0x1acc1ff80950126 0x4401782ed0d5e)) (q (w 0xeac3808be5126a 0x1f5c53b85110f5a 0x8c06880450f9e 0x67c090848912e2) (w 0x49c0dc8a39003a 0x244c00089bd0972 0x37c1c8402993e6 0x81411a8274805f))))) (q (q (q (q (w 0x5dc0a883a48067 0x37c017841d09aa 0xcc43483b30d8a 0x254369806100de) (w 0xbe30d8bb705da 0x1ee41698cdb0359 0x1f9c53480cd05f6 0x89c2b287dd1492)) (q (w 0x37c57486bd09b6 0xce38882f7015e 0x8d43ca86bd09b5 0xa340198869040a) (w 0x47428b8103134a 0x135c2b88a2506f6 0x126c275807d083a 0x244040807f0746))) (q (q (w 0x277c4638121005e 0xcac093801d033e 0xb8c30d8bb707d2 0x25c40148a1b1226) (w 0x2f940dc8a39090a 0x28e408d86e313e6 0x28e437183950372 0x121402b401d8372)) (q (w 0x28e408d81b91472 0x39c15a402f8372 0xbb41ab839f0a9a 0xbc4de812b126a) (w 0x286c369801d131a 0x25c402581210052 0x46c0dc8a39090a 0x3ba00ec1b91472)))) (q (q (q (w 0x1db40958935090a 0x7600e81b91472 0x17a2014c53d0d1d 0xa8c016402f86aa) (w 0x3d40338c1e8067 0x11ca022c0ed01c2 0x1dbc0c8404b84da 0x7600e88ee80af)) (q (w 0x72030c2e315bd 0x56c49a898d000e 0x1e60d089710566 0x1e603c81a101dd) (w 0x134203ec1bf15bd 0x9dc2d2409188ea 0x2f9c02d40938bea 0x27cc5dd863b1466))) (q (q (w 0x25c40dc8a3900f2 0xeac49a405b8342 0x7600e829f00b6 0x16e00e8bbd054d) (w 0xca203cc28f0039 0x24ba057c6d50ef2 0x248c30683fd0872 0x2dc1f28692816f)) (q (w 0x1bcc1f987070bfe 0x1940d480a50146 0x1bcc18183f3005e 0x2c11f8864814b) (w 0x376c67281a916e2 0x1dbc05280af125e 0xe6c07280c11266 0xc5c00e86f315be)))))) (q (q (q (q (q (w 0x2472005cbbd0606 0x1b8455780a5988e 0x2dc04d8932816f 0xd5400585ea816f) (w 0x24cc07f89190606 0x24ac56f839b01ca 0x29400088cd016e 0x29607f89188017)) (q (w 0x24741cd8933004e 0x2c4948adf071a 0x9e5de801c8017 0x2b7c1c6891d0016) (w 0x2de08481468017 0x2464491863b125d 0x3160118ca68183 0x3264aa820f12dd))) (q (q (w 0x26ea070c70d1265 0x117a072c9591bae 0x1a441f08c3303b6 0x1f0a073c6530532) (w 0x262077c4610532 0x9aa07ec71917ce 0x199c144828b02da 0xe8c5038691005a)) (q (w 0x1d640a682bb011e 0x2ca435886ad0c62 0xccc3238283175e 0x1c0a08dc7190572) (w 0x1834368811d8a46 0x2ebc3298a1f1652 0xae408d80ef0f86 0x27a407e82c70e32)))) (q (q (q (w 0x2ca2077c7190572 0x3f63ab86ad0506 0x23c35886ad09c9 0x1c641b583a31652) (w 0x5b208dc3330c8e 0x5341a283df0516 0x1ac435686310eb2 0x2eb42a38baf1652)) (q (w 0x14ac3338525005a 0x46c34883330e32 0xb614186690c8e 0x3f208dc2871361) (w 0x191c3348719005a 0x3f604b89aa805b 0x49e230829916e5 0x2dcc234816515bd))) (q (q (w 0x13ac16d86bb1866 0x4ae38c802d024e 0x4007807d09d5 0x118402c412b8256) (w 0xb4396812b028f 0x5543f883788257 0x194c0c681cf02ca 0x94414a826909d6)) (q (w 0xb438c812b0236 0x29e0538ade8257 0xb432983790142 0x46a0a6c12b0102) (w 0x536016814d04c6 0x9a40e4858509d5 0x536095802d029a 0x54627580a100b1))))) (q (q (q (q (w 0x534000800f0392 0x536095802d0e5a 0x53409380a709d5 0x49e016812b0102) (w 0x4ae1c1848702b9 0x49c3ae8671014d 0x49e016872d02a2 0x261a095c39b0255)) (q (w 0x354406081ab0c0a 0xcd41b1816704ca 0x64c04782bf0256 0x1a24343875d0c3a) (w 0x7e43f884af0cfa 0xfbc04c81fd052a 0x1c641f88baf0746 0x49c151802d06f2))) (q (q (w 0xa8c016837902fa 0x264093804307e2 0x5f44d940c18e32 0x3045b989ab0a0e) (w 0x26402182a3005a 0x30638c812707e2 0x2ca2095c6f303c5 0x1d6c3ae86ad0cfa)) (q (w 0x106c2de414d8e32 0x3ba0a8c59d0c06 0x1c6404c87530a0e 0x55628387c281df) (w 0x23c35981930a3a 0x1d5c33e86711652 0x100c526814d01de 0xe8c1f8812b0182)))) (q (q (q (w 0x1c6404c81270546 0x843bb40c1805a 0x20b4126884b00e6 0x1ab42d0842b091a) (w 0x841e8895e8043 0xa0459486d10aaa 0x30415685d90242 0x9c438c82950236)) (q (w 0x1c640608281175e 0x27a405a89668043 0x2ca436882ad0042 0x472010c0c10502) (w 0x1b4401081790bfe 0xab438c82811652 0xab414a84ff0182 0x10fa010c7190182))) (q (q (w 0x194c59287c30dc2 0x30415682c70042 0x29141f64021805a 0x1f0c37084150822) (w 0xb1c00b800d002a 0xb438c8099050a 0x3bc16d40738ca6 0x1304054814d13da)) (q (w 0x2cd41638461093e 0x1934010802d0e32 0x1ce0398a7f0ca6 0x130405482e51651) (w 0x1c6416384610133 0x262060c0730042 0x26603980210e32 0xb4060872d00b1)))))))) (q (q (q (q (q (q (w 0x19c40ed869081df 0x5407d8702824f 0xb4060800d002e 0x2ebc59a8b570c1a) (w 0x30438c802d01de 0x3be283822c8183 0x3f40778cb712b1 0x449440ef845e)) (q (w 0x6dc07740fb923a 0x49c36882ad0116 0xf84594809901ce 0xa641c382a31866) (w 0x8403982950182 0xb7c62740218e32 0x126c15684fe80e7 0x159c050805902c2))) (q (q (w 0xa54016872d00e6 0x51a04cc0210e32 0xccc0e040c18e5a 0x39e594814d0d5a) (w 0x2641d186190182 0x2660108719005a 0xe8c30c871901cd 0x2f1c14540e78042)) (q (w 0x1a4434a808b0eaa 0x5841998525011e 0x1cc04c8719175e 0x1cb405080590042) (w 0x8404c81cb005a 0x1cc0a380e680e7 0x302039c02d0e5a 0x18345ab4099805a)))) (q (q (q (w 0x532050c653164a 0x26401081610ac2 0x7840508bc08133 0x1cc1c78099058e) (w 0x24ba010c02d0042 0x31ba016c6010c12 0x2ef44db40738c1e 0x6dc201869e8133)) (q (w 0x30664e89588143 0x16a02ac0551365 0x2645de80c10042 0x8664a8021003a) (w 0x8601082830ac5 0x4ca02dc60d1aed 0x3061a383490482 0x2b7a073c1b315bd))) (q (q (w 0xa9c4ac40ef8386 0x4ae1808abe824f 0x6d2099cc0f0e05 0xa444dd41478932) (w 0xde4082811a829b 0xdec56f41058002 0x56e120818882af 0x2b7a078c0f115bd)) (q (w 0x14d456f415d837a 0x59601089f082c3 0x2b7a0b3c30b18e9 0x8a4275416d84c2) (w 0x5f60f2863082f3 0xa60f380291a69 0xd9435b812b01d1 0x5ec06141918be6))))) (q (q (q (q (w 0x96c337806d0226 0x107426584310322 0x23c18084c104d2 0x114412e83a30d0a) (w 0xce42b38e05095e 0x108c0c0804706d2 0x1e4a089c6d30b56 0x5ec0f780c30996)) (q (w 0x652061c115095a 0x50a0c0c369057e 0x11442684143958e 0x1a2a0c8c4af04d2) (w 0x32c4525417182e2 0x686518819f8dc6 0x6840108ca113d9 0x6a632189ec8343))) (q (q (w 0x820d6c2ad0039 0xb5c56f41b383a6 0x22e045801c836b 0x6e621c82850861) (w 0xcc20dec2dd15bd 0x74c01241bf8752 0x169c19c81888383 0x115c16441c38022)) (q (w 0x70401041c58da6 0x1dcc0108a30839f 0x8c0ec41db8ede 0x13b20f0c5e703bb) (w 0x45e37c81170696 0x7820f1c1db1775 0x7860f181d30042 0x2b7a0f1c2c70039)))) (q (q (q (w 0x152456f40df81be 0x179c05a89f083cb 0x6e401341e78366 0x6e60f081d303ce) (w 0x1c8c54b810502d1 0x2eec3b4801d0c3e 0x1afc36186c10d6e 0x4841f4841f0372)) (q (w 0x74c14b81e10da6 0x41656f8001050e 0x27c401380b50871 0x4f421881b30bce) (w 0x2b7c14b86d3020a 0x414381e103a6 0x2d606d80b6804f 0x6c2fa84d90861))) (q (q (w 0x2024397885a816f 0x10ac0a8843d05a2 0x26ac2528c0f0836 0x4164dd89b3136e) (w 0x1ab41b583f719e1 0x844dd413d8d76 0x5a618185f682a3 0x10d201fc2a9007d)) (q (w 0x1b543c141b38daa 0x14636080508373 0x35f2018c0f50061 0xecc33b40f5800e) (w 0x79e394882683c3 0xf2065c7690195 0xd7c205403d8d9a 0x7e630d824883eb)))))) (q (q (q (q (q (w 0x3020afc04702bd 0xbfc0df40c184b6 0x20e3538082837f 0x4b20efc01103bd) (w 0x2405a412d816e 0x2d600083928013 0x58a061c30f0185 0x1c9400e41638896)) (q (w 0x83e379801c83fb 0x7210bc6f10039 0x1c8c00e42318e42 0x936174801c8493) (w 0x72128c3d50039 0x19a400e425d8eaa 0x98e338801c84c3 0x72132c3cb0039))) (q (q (w 0xd9c00e4267878a 0x9be2b4801c84d7 0x72138c3dd0039 0xf3400e427587b6) (w 0xa0e1e7801c84ef 0x72142c3d90039 0x19d400e428787ae 0xa2e1a7801c8513)) (q (w 0x72146c3330039 0x1d6400e428f8eba 0xa563ad801c8523 0x7214bc7570039) (w 0x1d042b8401d8ec2 0x6163a081848533 0x2b7a14fc74107cd 0x5ac56f415382a6)))) (q (q (q (w 0x1a60348ade82d7 0x2b7a06bc0d715bd 0x5cc56f41bb8376 0x38e0718ade82e7) (w 0x2b7a0d7c1af15bd 0x5dc56f429d853a 0xa96045868a82ef 0x1b4c4db86d7024d)) (q (w 0xab6283808a8553 0x1c2159c2630521 0x1ac404580f90022 0x26ac4d986e10d5a) (w 0x1db43b181ad0862 0x6b44d989ab0a0e 0x5e2038c76d0ec6 0x3bc047417981de))) (q (q (w 0x136427f8019031a 0x98c14a82a90eda 0x1ab43578071052e 0x2dca0c6c1210ec6) (w 0x3bc0bc84eb053a 0x26cc2798197011e 0xa543b686b3031a 0x22c021826104c6)) (q (w 0x1ab43578071052e 0x106c42b40ef8ec6 0x129421589b7044a 0x147c07289b30daa) (w 0x6dc00c84eb0806 0x1db439680ef11ae 0xa5c04582630cc2 0x1d8c35686af00e2))))) (q (q (q (q (w 0x3be154811b1356 0x13cc07286d50209 0x2dcc04781970256 0x3bc24982a30746) (w 0x98404586df0086 0x1c414b829504c6 0x1d8c3b682a90236 0x1cb435986af0d5a)) (q (w 0x2a4073808e80e3 0x9d404740a98982 0x39635686b50c2e 0x39e3d08475099d) (w 0x90a077c45115ed 0x1882082c28704a2 0x1e84048412b8f42 0x6b4317409184d2))) (q (q (w 0x1dd20bcc4ad083a 0x2eac010418d8116 0xf419c8170844b 0x2340c3864d0022) (w 0xbf463d403d8042 0x61e11980f8811b 0x93435f82490462 0x83c13282948487)) (q (w 0x5ae0b5819c84a3 0x122c0f481310031 0x21c042867d036e 0xa54365829704ea) (w 0x1d8c038820f00f2 0x1c618180211376 0x21612482311669 0x61a043c37916e5)))) (q (q (q (w 0x4c61218079049a 0xa441b5819b0999 0x61e165824d052e 0x6761418277011d) (w 0x7a610a83110419 0x18d2106c0b10fbd 0x174106826901da 0x83636a827b13ca)) (q (w 0x5ac0c281330115 0x4ce33e8019026e 0x4cc140819913b9 0x250c050837f18c2) (w 0x19ec18f805f011e 0x4ce0db8cd304da 0x22c09bcbbd0991 0x334c0108133048e))) (q (q (w 0x24cc0d5898a8267 0x22c1fe870282d7 0x842018c61026e 0x32e40cf8b72830b) (w 0x642858c291932 0x188c23d8021030a 0x616669826d0cfa 0x6140ccc1e904e5)) (w 0x11ec01081b70266 0x4ce33f86230cf6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,995364242830393397),(2,14227767348),(3,106115154387097),(4,65289853400928323728777363),(5,12148080680),(6,128657491853445),(7,139098422247448),(8,15638241382),(9,810740302977589293),(10,128657491853459),(11,128657491853475),(12,999917878492004448),(13,100616656592982),(14,9224480053219892379774),(15,6752323574879898247233),(16,2072672),(17,974901),(18,12080128052),(19,4362510361),(20,4827797863492864889367266189418593),(21,100616656592999),(22,125355600715879),(23,6752323570481449033864),(24,959367338091946117),(25,8781713141308351840300),(26,74356907723997784650727572),(27,567041827809198087583638265958),(28,5839069225),(29,71947061677808383824055595571809099800),(30,16980418662),(31,1324114368425951271),(32,4353823461293957480455),(33,1630311),(34,959366237305086017),(35,15369789542),(36,15772442726),(37,1099004214166470700),(38,8782600307907342124824102896590854),(39,89464347776934416151158801),(40,959382731389051049),(42,475424290120243881642155491392),(43,14020088501502380302381),(44,1053963823470313568),(45,55531176271927),(48,1581100),(49,92370050875529),(50,9076626847212990832787),(51,729663412841750553),(52,13758505101),(53,7859137233649222844564),(54,73753182891128349166551142),(55,918813498284212269),(56,187093860680856100166781604835093352428298748186853440),(57,11275149413),(58,106115087376438),(59,1031423831812808851),(60,1126020311822418016),(61,7969961814379738636420),(62,10805780576),(65,65289853400927224888369300),(66,1130528864486801508),(67,1053962173263904920),(68,65289927228429318027944084),(69,16040050790),(70,75566940622992357526364262),(71,11678236816),(72,1098995421160874080),(73,9224403478279714316390),(74,1044961021390094432),(75,116558433681473),(76,125357211508836),(77,2072757),(78,1108011414159958118),(79,1099004216314462310),(80,64986551989824697419333728),(82,819747499547303976),(83,11678261344),(84,999920078052245600),(85,100615515537432),(86,4722929490004449599533),(87,69217792390006044389163048),(88,125909316288644),(89,5071211541165059897263096381726852),(90,26297272788853333315231750),(91,1031424931324436582),(92,9003083092240293970125),(93,105563317854232),(96,57430765657770610062917734),(97,4990076945549871640387038838448275),(98,12215287927),(99,169328347652115),(100,1135012671428919348),(101,4685765761137155350569),(103,106115086336052),(105,9003002018100078084192),(106,824258248953741414),(107,10268876947),(108,5111645122406224552872423432388653),(110,8389402677),(111,14295408787),(112,138549740404854),(113,10268876933),(114,74053458720922223359688830),(115,972894630654976096),(116,7121298997547969658976),(117,64382421166437909583265888),(119,9002997515050206527584),(120,14295408773),(121,14295670933),(122,1044941228704391337),(123,83569930969112),(124,9076870068534930620518),(125,954868685393428505),(126,116561118691400),(127,8389140535),(130,7047498501657552240766),(131,8523620407),(137,39715473597214220587992941646297481312),(139,7969961829223414095968),(140,819742003801809042),(141,14228652116),(142,14362771560),(143,963870386419851410),(145,981886983952621701),(146,819752450236145826),(147,105565196689472),(148,75566940623002805772705955),(149,1098999269787607193),(150,74357940948833146525524070),(151,16980598910),(152,589330189420595642534363709536),(153,39715493852375541816162155902490378284),(155,16913006719),(156,563005483121041449),(158,74659582080920792013045856),(159,3383611),(161,534854781217969165410344534152),(163,8117553798958835507296),(164,563005483657994295),(166,1135023667216056444),(168,105561438552128),(169,14698143899),(170,8634058128876272148553),(171,1581243),(172,8191345275007225151584),(173,74357719601438150637248614),(174,12953329817),(175,1099009166331715686),(176,14832853205),(177,6368941552548642981366534993133572),(178,8322285640),(179,74357940935341590908985527),(180,855784546662424678),(181,1135007172930797671),(182,128657692524640),(183,1067479020399124524),(184,1071986469257183329),(185,1810581),(186,12953329760),(187,990879889287708812),(188,968391027940376672),(189,9076897086833690034331),(190,619041959436878880845826687143),(191,130307497607301),(192,1044943978020331622),(193,531480287877079105),(195,75566645371481844003684448),(196,9076870068534930358374),(197,9076798001594171441248),(198,891805646093008998),(199,70125815077932806009831520),(200,9002997513396912554080),(202,1071984267951915110),(204,41875489377726979052556358964856823974),(206,106115691053182),(208,1026875694984388649),(209,68726255525961),(210,117659959009345),(212,125351036887081),(213,6912663593),(214,122609975935072),(215,10805829785),(216,1139548158973181996),(217,1031424932129874068),(218,1482796),(219,95668317397088),(220,1031424932129742981),(221,10805780625),(222,1531948),(223,11437512786194039496742),(224,12080390209),(225,1108014716318695526),(226,1044961022799683789),(228,88520954880096),(229,106113677860960),(230,106113677795424),(231,16980017217),(232,1062975420101042345),(233,6510092341),(234,770037394673712985612833144877),(235,609136625364710828609026965549),(236,138546787565669),(237,125352983429185),(238,138546787426357),(239,73753145997634154232348774),(240,8117540287061851127940),(241,122610244370528),(242,16980353237),(243,9076897086833690108051),(244,76171071446367051472773285),(245,105557411668009),(247,9076897086833958805682),(248,12953460780),(250,69218825407669225529745510),(252,8449424030210529992807),(253,828762947690086502),(254,16845856894),(255,1031442519617773607),(256,1414200105942573098),(259,125356406022196),(260,125905155678252),(262,4706086060202446458875745148280928),(263,16577388670),(264,125905424130092),(267,16577650814),(268,7010591510958326489190),(269,1135012670488715328),(270,125905155432492),(272,6641584561993418833965),(273,70730204146705235390537773),(274,2072703),(276,14832853088),(277,7919444009),(278,963886878691082305),(279,1026937276159164516),(280,16846250110),(281,128657491853511),(282,92919941062758),(284,96218610196582),(285,100616656707686),(286,96218475946086),(287,100616522457190),(288,100617059360870),(289,9261337509270549151846),(290,129208186880102),(292,16846119038),(294,16576921702),(295,563014831385944129),(296,1126021965586817150),(297,8590778441),(298,9076870065234516426854),(299,1071982617677865062),(300,604179726793211598816805068946),(301,16577388646),(302,131406606360702),(304,16040943742),(305,16040452222),(306,106115691372670),(307,106115691405438),(308,119311307055200),(309,131403384602726),(310,15906676780),(311,122610245099646),(312,105015642677374),(314,105015642808446),(315,106115691307134),(316,100615515463704),(318,75566202622626670157643878),(321,106115691176062),(322,105015911112830),(323,105015911243902),(324,131407411535998),(325,131407411134566),(326,122606217838688),(327,130856783429758),(328,1126035162746306686),(329,138550948405306),(330,1126035161672564862),(331,1126035162746568830),(332,1004422578033639551),(333,128108473950310),(335,7047494005754975993983),(336,121510330736736),(337,14027432032),(338,1062977069367935078),(339,105559894786101),(341,1071984266475348105),(342,131400095948873),(343,604180029024783584518598705284),(344,9003002018100078198937),(345,1126035159524958334),(347,12885745728),(350,8560320698775345209508),(354,1135012671697354797),(357,15637749862),(358,8449581680390569140357),(360,70376663851081),(362,1071984266945257574),(364,16577650790),(371,16980484140),(373,15906480172),(375,15906725932),(377,1396185707433091110),(384,122610244640864),(392,9298226494919463764013),(393,896319142197739652),(398,68725986893865),(401,38690238463182896900710441),(402,896317493198766227),(403,11879563308),(406,864790091280154665),(407,1058471817587605548),(412,16040943718),(413,105561035939904),(414,125357210992693),(415,130306758639660),(417,1099004214502015020),(422,1071986465028489260),(429,125906228920364),(436,16040452198),(437,122610379268192),(440,824258248953348140),(441,8707894651364685422636),(442,729666712316706881),(443,105564391079989),(444,1053962173263577153),(446,954868686333870134),(448,122610378874976),(450,6752323575426029756460),(452,1099007517063979172),(460,16980025388),(465,14026940512),(473,117112149655684),(478,8449437548707067355238),(480,106115691405456),(488,6913040437),(496,990910679035936864),(498,131404995551334),(501,8389320769),(504,121510599204960),(510,11275149415),(513,119311441272928),(516,179227241136199),(519,108312768168068),(520,109412279795844),(521,116009349562500),(522,124805442584708),(526,119311441764448),(530,76168304069934186304077908),(531,125358017388676),(535,7121267469050499432550),(536,1753287),(537,8523620405),(552,121510733455456),(557,68726456590391),(558,120407396073604),(569,1099008066819752038),(570,14832803936),(572,15302434957),(581,9002835366218879410324),(584,123615100264523036400721926),(587,1513262256791060496),(588,122610245099616),(589,990910679237263456),(590,68726255263785),(608,999920078052130912),(611,74357387276285060783947878),(612,138551351042112),(619,14967054535),(621,9076829517442761146470),(622,102266795630643),(629,999920077515260000),(631,8449577176790941769861),(636,119311374155873),(637,119311374647393),(642,6913040457),(643,6912925769),(644,609135717120774578350027063398),(648,3383639),(658,12953460894),(672,999917875270656096),(685,1002834194058028017549679247380),(686,6778708041),(689,16980418780),(690,1396146124611698710),(700,7084364968756828586048),(702,9003074083387744747622),(721,11437553330685313736729),(732,609122116668419432823647404168),(733,9076870066881837711462),(738,8523849781),(743,12544321954009664102473),(752,8523849783),(761,609136625364764877852272533606),(762,1031433178601300070),(764,9076870068531105128550),(766,1108014716520284262),(770,6913040425),(773,105560163524672),(776,8523849832),(787,70126146975193350909665413),(789,65289853400915678338359429),(797,6778593335),(800,4612122918172334858281),(801,4899381289),(805,8523677793),(813,75566866754954021261688934),(814,9076798002144061104275),(817,1648378493627318318),(823,108314177724548),(825,64986884076261718724296848),(833,106114751733918),(847,534855083523274103454310801556),(851,7859263336088862007444),(883,108312969625746),(954,1071965574308085862),(957,14647012050793696116740),(958,1532085),(963,14056905430107817787460),(976,14295441557),(978,9297992278594801811496),(979,38690238463185093508186144),(993,1053962173935091798),(996,3547433),(1011,3416379),(1025,3252551),(1030,3514697),(1033,130307497607292),(1036,8389402679),(1044,8191327264457341788313),(1077,1026909785281298532),(1087,38690238400125902631862304),(1097,138550545735732),(1103,1135012667133272128),(1112,1134996176338190460),(1151,1053962173800874068),(1183,8449599694786998206597),(1185,12147957909),(1198,8707894651364685938852),(1201,1135035763789889620),(1215,1134975282597077057),(1287,55531847295017),(1316,3416373),(1317,68727396433985),(1319,9003002018649834406021),(1325,62870636635070971071570060),(1332,169328482099220),(1339,3383607),(1341,6510092343),(1342,852071),(1343,843877),(1345,68726389776449),(1354,3514709),(1356,8560118005452541993105),(1363,70376663867465),(1366,9003002018649833939091),(1367,8389574721),(1368,8389451841),(1373,8389574753),(1374,1130524467246309524),(1376,3449143),(1382,3383679),(1393,134702322122836),(1394,1071986469257093289),(1396,7859114700806403817619),(1409,74355727132375418508853392),(1413,267426484283635825972804730948),(1434,1053967671761666148),(1437,8590786615),(1442,8560118009301034098824),(1446,169328482099236),(1451,128657491853384),(1453,1048631),(1456,1040509),(1457,1387155418165714969),(1463,3449173),(1465,1053962173263904832),(1466,8590532649),(1467,99517815881782),(1468,963870386016935960),(1473,125356540428342),(1476,1053962173263806516),(1479,8560320698775009304709),(1486,7121204404911619604625),(1489,9002826357370692771973),(1493,1040481),(1497,3136225745947647483926),(1498,8523849846),(1501,1048629),(1502,1040449),(1504,852021),(1509,8389451873),(1514,8389460065),(1515,70375657103433),(1519,119859250946199),(1522,7919689801),(1523,843849),(1524,5071211541165355067697820354396340),(1533,968375087236694163),(1537,852055),(1539,7919689829),(1543,15301681255),(1544,16912449639),(1556,1053962173263822902),(1560,4949472509238775234862699766775945),(1565,1099007517265797284),(1571,1581237),(1573,6778445865),(1576,869299194036560032),(1577,869299193969451168),(1584,14362787959),(1586,105565331128384),(1593,257522057164195006273020002312),(1599,7919673417),(1610,2072769),(1612,1053962173263708200),(1614,16980025408),(1616,53331213426729),(1623,92367567495208),(1624,15301681193),(1627,6778593333),(1628,1135035763589218428),(1637,138546787459173),(1641,12953493548),(1643,12214861896),(1652,963870387829194903),(1674,125352714706985),(1689,968391031162069145),(1690,819750800968704165),(1694,8560118005452542083217),(1723,6980034615),(1724,70124486700667224745771140),(1728,1112518865903722660),(1737,1112518866104737967),(1740,55616823422429918951276689),(1752,100066833465398),(1754,117659958812713),(1757,69827377569833),(1760,130857454641328),(1767,1711438235534549100),(1773,8590778469),(1786,125350835658793),(1787,8590762057),(1791,125355600904232),(1794,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x664016861102d5 0x4cc160836904c6 0x188c33d847b0042 0x22a016c26d0cfe) (w 0x8a4043413396c2 0x11ec0168cd302d7 0x11ec0b5402d8c46 0x376c045416b8c46)) (q (w 0x143c286807116c2 0x26ec5b989b70a16 0x5ac311847b0042 0x28c2016c26d005a) (w 0x22c36f8ab1180e 0xb41368021177a 0x7a4106402d99a6 0x19fc311867b0042))) (q (q (w 0x220c304803a80e3 0x1cdc43f808b03da 0x1dbc1678b610ba2 0x2dcc64c80b1081e) (w 0x1640068017002a 0x19ec319851f0452 0xc4403881210daa 0x11ec3118021005a)) (q (w 0x311c043402d988e 0x11ec311802d0452 0x30a40d58c98805b 0x188c23d81330452) (w 0x5ac1af83550077 0x104c1574071805a 0x1b5c0068017002a 0x36228826901da)))) (q (q (q (w 0x1c4099c2291971 0x1c6311847b0042 0x188c23d80210265 0xd741a8803a8267) (w 0xb6099802d00e2 0x62a01dc2291025 0xa5a038c1ad042e 0x2c2a099c1ad042e)) (q (w 0x106c38186990d36 0x27c45188a190c1a 0x1420d8b0a82d7 0x1634c869b0046) (w 0x11d4319851f0e06 0x9241188b56830b 0x188c1148b568317 0x27a20ccc18508f6))) (q (q (w 0x62c0cc81331806 0xa0c2c47b030a 0x248a0ccc95f155e 0x32c40458243030e) (w 0x6142ff8c0f0c1a 0x61c497418588f6 0x17fc6078cb10486 0x287a0c3c18508f6)) (q (w 0x2140c381331806 0x2cd20c3c47b030a 0x6140c386230452 0x2f9c0cc418588f6) (w 0xb604586df005a 0x8a447f807102a9 0x2d5a038c64508f6 0xb403889e708a2))))) (q (q (q (q (w 0x11ec04580430076 0x4c2016c1850c8a 0x141c5ab403b8022 0x614322847b0452) (w 0x21c132811880e3 0x13cc201828f032e 0x8cc0d6821709d2 0x1c401d4119802a)) (q (w 0x105420981190f86 0x8a40bf8017002a 0x11ec0c28645005a 0x261c0d089b6802f) (w 0xee5b08016805b 0x18cc28f847502d5 0x84114803b1026 0x1620aac68d00e3))) (q (q (w 0x288c09982490462 0x844f8860d1806 0x16436e81d880b3 0xce40b640598042) (w 0x84608805980b2 0x65c0b9814482d7 0x142c14c825c82db 0x6603880190d22)) (q (w 0x616010816b1461 0xf04161816d053d 0xe8c1f88ae5033a 0x10140c281d10c36) (w 0x1c4176800706c2 0x332c518416d8396 0x61e0458290830b 0x24cc0cbc64313e1)))) (q (q (q (w 0xc0c4b780070333 0x4cc218419f885e 0x9c01241a181f2 0x267a0f4c09b0357) (w 0x261a106c9931bee 0x1b8c168422981fe 0x91e4c58a3113e2 0x220c455804d12f5)) (q (w 0x303c11480570c1a 0x91c10687110e0e 0xdd449f8303060a 0x408d80450242) (w 0x6ac184830707d2 0x7a60d581b503d2 0x262c4f8805b1445 0x1dbc3b981db083a))) (q (q (w 0x841f480010236 0x1ad452783030ee6 0xdd4022893f0d92 0x4840d583070612) (w 0x7a41f480010236 0x423a811a808b 0x1b8c5c1405b87d2 0x5840bf41e98e02)) (q (w 0x87c363842312ba 0x114183830906ea 0x4841f480010236 0x1dcc0f441618356) (w 0xc0c022816100b6 0x6b414a40458356 0x1b8c0c2870280b7 0x4d40dd8b0282c3)))))) (q (q (q (q (q (w 0x100c1468828826b 0x1b8c00d898a82ff 0x90c0c341858dc2 0x934045819d03d3) (w 0xdcc059832e841b 0xa42059c5a70412 0x472123c265041e 0x224a08ec28f035a)) (q (w 0x3cc11742738042 0x2dd44f6427b9286 0x8a2140c92f03b6 0xa6604d8a310606) (w 0x6ec04782750181 0xa7613a83468183 0x28c404c820f0451 0x2d6a114c3e90136))) (q (q (w 0x26c51842a983b6 0x97c09a802e855f 0x21ac0848065006a 0xd7c1948ba30406) (w 0x4d46cc80e480cb 0xd7c1a4803504e2 0x84c101886a806b 0x84e1a085b8826b)) (q (w 0x84c10c8bd713d9 0x424072805f026a 0x6c0328035021a 0x8a40ed82a9130e) (w 0xa64140835f0132 0xaba01ac3e904f6 0xa9202fc98701fe 0xfac50f40658596)))) (q (q (q (w 0x8bc36b847501a6 0xfa401a827b055e 0x8ec5fd8a1e8133 0x26455d86df0dc2) (w 0x1ac09a8353055e 0xd4117827b00be 0x83201ac28107d2 0x22c3498dc10746)) (q (w 0xd462389b680bf 0x2cd402486ca806b 0x1a42042c24d010a 0x13aa01dc4eb0076) (w 0x6424d409984ba 0x18e05180628033 0x942051c4310be5 0x2eec4b540e583c6))) (q (q (w 0xd40e7410d806a 0x24ba09acc95136e 0x1844db41cf8352 0x28c43b7810c83b7) (w 0x28c2086c1db026a 0x2eec0edc1350eda 0x2fc28380848427 0x47c67481e300d2)) (q (w 0x2842758a5b143e 0x67413b83a3173a 0x27b417680d90506 0x6a4497836102ae) (w 0x43436c80dd0006 0xd44b581351462 0xe4db815d142a 0xb2c11a8a990339))))) (q (q (q (q (w 0xbb45f3815701b2 0x6a449789ed06c2 0x38c06b886b136e 0xd44b58135021a) (w 0x4d4518800301ba 0x8c557803512d6 0xd44b581351462 0x4f40ce82908007)) (q (w 0x78c59a83a304c2 0x126c55e84c108de 0x1e84134847501ce 0x76c5ad406982ba) (w 0x50a034c069010b 0x109c0d6817700ba 0x24bc1f084c108f2 0x9a423a80e7005a))) (q (q (w 0xc03487a100fa 0x74c4b5402d930e 0x1a44db802d006a 0x17a001c9870006) (w 0x73c4b5402d981e 0x17fc0164069806a 0xbb4165805e805b 0xbb40168702817f)) (q (w 0x9c4db802300d2 0x21401a896b11d2 0x28c2001c9870006 0xc016c13516c2) (w 0x8c55789b68007 0x4d4518803512d6 0x5d41328c52810b 0xc034808501b3)))) (q (q (q (w 0xb401a896b0426 0x7f414382b28007 0xb0c142808e805b 0x1b844a18054806b) (w 0x7ac63f897512b2 0x247400189ab0c76 0x37fa034cd1500ab 0x15603480550ede)) (q (w 0x78c0de812302ed 0x130423c8427051a 0x1e8423a807d07c2 0x288a034c26901ce) (w 0x8449940859806 0x4360d6808481c7 0x288a08fc0210982 0x16408f84030072))) (q (q (w 0x8430789f117ce 0x38c02a807d0006 0xb4047403980aa 0x13041d1828d027a) (w 0x2562016c3e10936 0x292a02ac33d036a 0x4e41be805984f2 0x12e4000800f029a)) (q (w 0x3c47640e38c1e 0x47e09781b0801f 0x34544b78027001d 0x38c08d811f036a) (w 0x15601c800300aa 0x110c401881d092d 0x1f244068409009e 0x214c4288c730a52))))))) (q (q (q (q (q (q (w 0x170c34c86e1000a 0x7dc029841b18fe 0x26ac31e86050c1e 0x15744d9404f8236) (w 0x256407986d701a6 0x13c23a89ab054e 0xe4001805511ae 0x34c042404f82a2)) (q (w 0x844b78ae301e6 0x9c000811b08ea 0x183c027849d001e 0x1c0a027c0390006) (w 0x34c49586e100e6 0x245c23a80f30dae 0x2474466802701f6 0xe60018039009e))) (q (q (w 0x13e11882610265 0xcfc08c810f0065 0x4cc360824909da 0x13c20181ad042e) (w 0x36150800c8067 0x14e124823106f1 0x2f9c371837112e9 0x49c4d5860d0e06)) (q (w 0xd3202ac0390006 0x8ec0c640738116 0x38e19d8002810b 0x1dd207dc2370539) (w 0xd414a410f8476 0x6b410b81fd0266 0x25d4371833a806b 0x1b8407141198006)))) (q (q (q (w 0x9d405440e39366 0x22c28f877509ce 0x256411d80d502d2 0x31fc65b86df000a) (w 0x26ac0d6863d0c1a 0x15401c800301c6 0x3ea002c9bb0232 0x840024055841e)) (q (w 0xa8c23b8064800b 0x14426a842714fe 0x256436b80f30062 0x11d408c8039054e) (w 0x1bfa002c003000a 0x2d5a032c76f18c2 0xbbc175818b00f2 0x194300860d00e6))) (q (q (w 0x6a032cc6103b2 0x1b840ec40e387d6 0x19603280e30036 0x3ee0008aaf001d) (w 0x46608d800116f2 0x1dbc0008bbb11a1 0x47c1c286fc823f 0x8b408c86e10ede)) (q (w 0x46c0008065001e 0x6c07f897a80cb 0x7242a0411989b2 0x1dbc6fb8118823f) (w 0x10c0bf411980ca 0x47c131808b011e 0x46420181ad0066 0xc01c800500ca))))) (q (q (q (q (w 0x234c37180fa8067 0x25a021c11b0002 0x1dbc021827905a2 0x40018033001e) (w 0x692019c0050236 0x10e002803901c6 0xae218802b0109 0x1964c5863b13e1)) (q (w 0x2f9c1568431021d 0x10c0328a2313e2 0x373a021c0030072 0x106c12786990f0e) (w 0x38e3b7863d0c1a 0x1c4444186010099 0x22ac4c9805708b6 0xd4026c76f12f6))) (q (q (w 0x1400180e3023e 0x136400d8403035a 0x19201ac0390086 0x10c01a84d90036) (w 0xcc08d80390006 0x10e0718096806b 0xc0198035001e 0x84002811b0002)) (q (w 0xb1201ac0690067 0x9a403e8475005a 0x1c46c9402d8066 0x8c4144828f052e) (w 0x52c00681b70702 0x3b43538c3109a2 0x9a401c86d706be 0xb401a40578066)))) (q (q (q (w 0x52446e402d80ae 0xb44768003000a 0x15e07b80ac806b 0xc46e860d00b1) (w 0xd446988ed000a 0x3fc002402d805a 0x6ac016403582c2 0x2146304059800a)) (q (w 0x34c2188aaf0dbe 0x11d402c86d701e6 0x16601980050072 0x31843d383a702d1) (w 0x11545ef80d480cb 0x109c4f8850502ee 0x1df405384d508f2 0x1b5c001847501e6))) (q (q (w 0x1e9402a80510062 0xd402c896f1316 0x92c0168027008a 0x8401980050072) (w 0x34402080b4800b 0xa2c148402d8046 0x61a019c24d0462 0x6b46da40358d5e)) (q (w 0xea020c2650073 0x18141d1808b0a4a 0xa0c0ce81cd0082 0xe601c80028077) (w 0x10614786050115 0xc002803b0072 0x3a41a8811c8073 0x1afc21882550482)))))) (q (q (q (q (q (w 0x1494302808b030e 0xec307828d035a 0xe41078003000a 0xc002803b0082) (w 0x245c65b89228073 0xe600180390016 0x43201dcc4b1315 0xe449980030c1e)) (q (w 0xee01d89328083 0x5ac13182a302b1 0xa3c12482311972 0x10401d826504a2) (w 0xe600280030072 0xe40018a7f017d 0x5cc0544005800a 0x16a01cc4030142))) (q (q (w 0x84002403b842e 0x12020c21b000b 0x32ba028c0411bea 0xc02889330ee2) (w 0x1bfa020c041000a 0x32741964051818a 0x12020c0410006 0x283c00240558382)) (q (w 0x702020c0030082 0x104002891d0016 0x2f541c28c648017 0x2c06e89590eda) (w 0x1064dd80050006 0x70202cc27911a5 0x1060208005036a 0x16e0c2818313e1)))) (q (q (q (w 0x1a60dd81af011d 0xb9c4ac83d100e5 0x10400580030732 0x1f60a9851c80e7) (w 0x10403983990381 0x173c4d54041800a 0x1db408d85270dfa 0x1cdc43e8b6f0c16)) (q (w 0x1db431e811b0a4e 0xc940c640739376 0x1ac2bc8ddb0476 0x3cc5ad897506a6) (w 0x1db406e895900e6 0x10400280031376 0x136400d40738016 0x13200dc97b0056))) (q (q (w 0x1cc0e0877d0292 0xcac00180050082 0x1dcc6fb801a8057 0x2c001800500e6) (w 0x16c005401b8056 0x1cc00d8003000a 0x6ac02b88d08037 0x9c4aa402b8ee6)) (q (w 0x10c08d404d91a6 0x19c08a80d48087 0x20c10184f91506 0x1141a9803100d6) (w 0x3cc0d188dd12f6 0x2ac46940318086 0x2aec34b80648087 0x10e3b98043034e))))) (q (q (q (q (w 0x25fc01580ff0061 0x1400180730036 0x152005c0410016 0x49c00dc00b0136) (w 0x2c00d8c9d0006 0x6e183840e8017 0x2b2015ca7f0005 0x325400540318eda)) (q (w 0x15606e89f08083 0x91c4f8881912f5 0xbb449140578116 0x183402b82431b82) (w 0x145e0808b0bfe 0x104001802b0016 0x183c018819680af 0x7f413381868063))) (q (q (w 0x14018805680b7 0x142018c0410006 0x37041038243048e 0x2c04582cb05da) (w 0x1044b7876d0056 0xc448b80050062 0x1db4388832280a3 0x255a02bc60f12de)) (q (w 0x104028805700b6 0x93400580050006 0x2c62380310056 0x1241458188800b) (w 0x31455d402b849a 0x14030800a8063 0x2e3718058800b 0x772020cbab0009)))) (q (q (q (w 0xe00180410042 0xc024cb610009 0x25bc64a89588007 0x1460018005177a) (w 0xc00282070c21 0x311c0a8400380a2 0x1040018005177a 0x3c445840038092)) (q (w 0x424075400581be 0x2ef44dd404181b6 0x240fd82588093 0x1c1ac84f70222) (w 0xbc455d805e800f 0x33c37185e1041a 0xc0238011038a 0x10c413782bc8013))) (q (q (w 0x3e414b80811a6a 0x22c10682430312 0x11c00881c5049a 0x44c34640518006) (w 0xc008826d03e2 0x1661ad800280af 0x196a012c02512b1 0x25d45bb804300a6)) (q (w 0x1744319841f1032 0xa6c5c782150afa 0xc09080470da6 0x16e052891c8087) (w 0x22c07c40438086 0x934023829b00bf 0x10c402d80658006 0x1b4c021847501a6)))))))) (q (q (q (q (q (q (q (w 0x335a021c00301e6 0x4c202dc76d16ea 0x440e2808b0bfa 0x19e001824d008e) (w 0x16c23a80d30862 0xc36980f30086 0x26004802516c2 0x10e00180111875)) (q (w 0x9f202dcc4712dd 0x1744218841f00a6 0x1b4c14d821500ca 0x10c2029c003008e) (w 0x71412180f90cb6 0x11c36980110116 0x124032c003049a 0x2402d89bb008a))) (q (q (w 0x42c11c85088013 0x2240a2869f0d06 0x13dc1b087a102ba 0x136a022c00305b2) (w 0x1aec1d98431046a 0x2e3c3698091008a 0x16e00180470536 0x2e2421880110bf9)) (q (w 0x3bc09586bb083e 0x1e8423a809101ce 0x41c00182690da6 0x10c402f406b92aa) (w 0x934023804500bf 0x11602880030536 0x112039c0bf00a1 0xa40c4404580d6)))) (q (q (q (w 0x9b4045804b038a 0x93402386d30022 0x11406440298006 0x2cea022c00911a2) (w 0x112035c8cd0c26 0xc2400d4081988e 0x2e3c10a80530ba2 0xc02386d30536)) (q (w 0xea40ea81be80a7 0xbd4182822711aa 0x4404580650312 0x2c126876f00b2) (w 0x11c05d88d711a6 0x6c194400b8006 0xd7c10a80770ba2 0x11c369829b171e))) (q (q (w 0x25d202cc00301da 0x2160838083977a 0x91419c812502a9 0x87c10581e1001a) (w 0x1640238011057a 0x3b4369819104d2 0x2c042800d8006 0x21602280090102)) (q (w 0xc1c21884ef0821 0x19407c86c90612 0x93402380110116 0x20400580850006) (w 0x32005c009008a 0x27c430980510c96 0x1164b780591266 0x24cc4f88ca10019))))) (q (q (q (q (w 0x23b402289bb00b2 0x26004800b12de 0xc12d83570259 0x22c13281e88017) (w 0x11c00881c516c2 0x59a006c00304b6 0x11600186d3095e 0x52028c24901c9)) (q (w 0x36c0848ae902f6 0xdcc036866f0bfa 0x71413685cb0862 0x96c02386d30022) (w 0x3400440158006 0xa006c02512de 0x1b5400140258da6 0x1b610a800280b3))) (q (q (w 0xa040c61b0005 0x172c001408584da 0x25e2e380028113 0xa050c5c90005) (w 0x193c00140a5883e 0x2ae1058002814f 0xa056c2050005 0x2e3c00140c98ba2)) (q (w 0x3564ae8002819f 0xa06fc5630005 0x360400140e3898e 0x3a6409800281cb) (w 0xa075ce050005 0x5bc00140ed859a 0x3c60d9800281df 0xa07bc4730005)))) (q (q (q (w 0x11c00140118022 0x3ee2be8002808f 0xa07fc5f50005 0x6e400141078b76) (w 0x42e1de80028213 0xa086c6270005 0x77c001410f83ea 0x1de03b8002822b)) (q (w 0xa08cc2bd0005 0x7e4001411d84ae 0x2e605c8002823f 0xa01bc0370005) (w 0x27c001412183fe 0x48e0948002813f 0xa092c3430005 0x8240014127825a))) (q (q (w 0x4b60af80028253 0xa097c3730005 0x87400141338422 0x25604a8002826b) (w 0xa04ec09d0005 0x2bc00140938126 0x12e0258002815f 0xa09cc3890005)) (q (w 0x2dc001413d83a2 0x50e0e18002816f 0xa089c1130005 0x2cc0014145838a) (w 0x2c605880028167 0x32001c03d0005 0xbac06a403d988e 0x49a043c0eb010e)))))) (q (q (q (q (q (w 0x19206ac25b06a6 0x24ca093c30316c2 0x944f880d516ea 0x49c03289bb0ed2) (w 0x240068303007a 0x4945d580568013 0x360048025062e 0x2201ec7290245)) (q (w 0x27405440658866 0x2a616c841d0932 0x48e2d181570525 0x53c33185570e91) (w 0x8041b7816304fe 0x55c4d187130776 0x12443bd88630f66 0x31c18c80cd03e6))) (q (q (w 0x29243f3888914d2 0x288c09187dd1582 0x190c4998bbb0152 0x2417b88c30046) (w 0x12e44b1850311da 0x944f880650086 0x262c02380110232 0x288a006cb61001a)) (q (w 0x2eec002812301a6 0x24cc3e780ad14ee 0xbdc01286430632 0x11d40b281ed1316) (w 0x2d840068bab11da 0x8f40ca40058012 0x361808431011e 0x8e012812500ad)))) (q (q (q (w 0xe8c33e800d0849 0x63c55681470982 0x3dc08c80710322 0x11c01284b90022) (w 0x28a006c1cb04d2 0x39c09586bb012e 0x9402d809108ea 0x1940068269008e)) (q (w 0x1322002c00516c2 0x2400280bb004e 0x10e012804a801b 0xaa002c005026d) (w 0x3ac118828b02fa 0x17cc20880ef0112 0x4cc1268047004a 0x2202bc1350252))) (q (q (w 0x9bc14b405b81ba 0x90c05e86ca80cb 0x19c21883e502f2 0x8d405283b3081e) (w 0xb2c0678d790192 0x1c61268047004a 0x9c3b7806b11b9 0x1cc4ba406b86ee)) (q (w 0x90c03c404d809a 0x440a2808b00ae 0x13c2184057808e 0x51404580670262) (w 0x1ac165804f808e 0x16c026806780e6 0x1cb40048317000a 0x13440c8976809b))))) (q (q (q (q (w 0x1d8c5ad897680b7 0x15c021406b809a 0x14c05f89a68087 0x247c03880bf06c6) (w 0x25dc37189bf0456 0x14e035805b009a 0x1b44df822b123d 0x1ac029806712b6)) (q (w 0x1344bb86e300b6 0x36112800c809b 0x3e4074826f0861 0x4b41218171052e) (w 0x934023808b0022 0x134006802500a7 0x2401389bb00e6 0xc006804d11da))) (q (q (w 0x3400189da801b 0x30c075400d809a 0x4a419c86e7009b 0x51402581710112) (w 0x96c01280470022 0x454111811880af 0xb5400986e680b7 0x13421840138112)) (q (w 0x96c01280470112 0x2c3218932809b 0x27c401280271376 0x19e004800d16c2) (w 0x2c4668dbb11b9 0x9403388ed0176 0x4c07b4067801a 0x9402380110226)))) (q (q (q (w 0x1ae0f280de8027 0x2d844ed406780ce 0x1ce06e805280e3 0xc5c0118067004a) (w 0x92404340238012 0xb2c04981330056 0x19c00680470476 0x24013802306ee)) (q (w 0x2403380728047 0xc5c009402b804a 0x4e00680250016 0x4a039c223013d) (w 0xcc0758073014e 0x2c033805104ca 0xac0128317001a 0x472009c0230012))) (q (q (w 0x4c1bb80238116 0x24033800d004e 0x4406e804e801b 0x24033800d11da) (w 0x1c4002400d8006 0xe8c1788018800b 0x22c4186823f068e 0x2eac13480410c56)) (q (w 0x2d840cf807f038e 0x14003835904b6 0x15a003c025001a 0x140068015010a) (w 0xac41b586948027 0x45c09484ed064e 0x2140258111095a 0x96c0128011002a))))))) (q (q (q (q (q (q (w 0x14009800d04d2 0x5605b800c8027 0x8cc110823f0285 0x3b403d81ef0232) (w 0x34cc08884ad09da 0x5412d800d004a 0x660088047028a 0x11c008814500b5)) (q (w 0x268c022802b804a 0xddc5b089330196 0x4c0048317002a 0x11c002825b000e) (w 0x1e189865a800b 0x1401281250051 0xf4076845c8027 0x5601284af03ce))) (q (q (w 0x4e00280130085 0x33c2fc80070861 0x1e02380f9004a 0x5408284d70039) (w 0x1c01584af007a 0x22c00880f90312 0x9340068025008e 0x1e004831703fa)) (q (w 0x4645f480a10c61 0x36c32e84d304de 0x196c04681d7062a 0x90c21884f7095a) (w 0x440a280f90312 0x3401280470116 0x2418b8007049a 0x41a003c013000a)))) (q (q (q (w 0x13420840138472 0x3e4121812f0166 0x514042804b05aa 0x94023808b0022) (w 0x560038005049a 0x10c400684f70031 0x11c045801101f2 0x540048317049a)) (q (w 0x160018005000e 0x1e02c806d01f5 0x1a34121806501d1 0x1db404582ed1b82) (w 0x31438082cb049a 0x93413580128013 0x934023805e801b 0x265d580090596))) (q (q (w 0x4404281f10d19 0x20644b740138116 0x540188198802b 0x190400940158012) (w 0x262c4aa89190a4e 0x1400480151302 0x266238c951756 0x240e080c5113d)) (q (w 0x20640a640138006 0x3e200ac00506fa 0x1a40a0867f09ce 0x43427d80471286) (w 0x8d4207803700ba 0x141af810f00ee 0x11c03680c9000e 0x3400a80590596))))) (q (q (q (q (w 0x4c0048bab049a 0x2453d821a800f 0x86c3b98db1000e 0x4a003c0070012) (w 0x1d22003c0070136 0xfc09087bf0ab6 0x2a54179836d0e06 0x40453b813f159a)) (q (w 0x2ecc3e787d71446 0xeec3898b63005a 0x3c4c589a301a2 0x224c26e85c51432) (w 0x92c00280c5000e 0x66c01c400982ae 0x3616c809d053e 0x3e4aa85e112dd))) (q (q (w 0x35c09d8b451161 0x64c03784c102ee 0x60414f807f0336 0x254086800d0862) (w 0xb2c176816d080a 0x1714030836102ea 0x1c0ab8009001e 0x365da89ba8013)) (q (w 0x2600480c5177a 0x934023808b0341 0x22c05c82428027 0x4e00986af008e) (w 0x2600382cb0012 0x2400785c50331 0x3e00880128013 0x20a004c009000e)))) (q (q (q (w 0x4e00485e100ea 0x240098c470091 0x1c0108007001e 0x42c0718d3c800f) (w 0xd5c21886b50ce6 0xb2c07f800b01ea 0x24ca004c25b0476 0x2d844f880090456)) (q (w 0x1b7400686dd000e 0xc74007400b977a 0x374004895f122e 0x26003800b001e) (w 0x96c023826b02b5 0x96c01a8052801b 0x1c005800f04ca 0x8c10d40098012))) (q (q (w 0x2400580070382 0x352004c00b001e 0x9e455d401380b2 0x53408d821b0002) (w 0x240098c47000a 0x6005800f000e 0x104401780630555 0x4400680f9011e)) (q (w 0x86c00f80c10116 0x2c181825b008e 0x2ac05b810906aa 0x44a18c470916) (w 0x3c0048059000e 0x2f2c000c0030016 0x257c3b68aa68007 0x1600086df12de)))))) (q (q (q (q (w 0x1b7c0028be500a9 0x29f400040058002 0x3254002400787fa 0x2004c273000b) (w 0x84608400b84a6 0x2eec3b18001001b 0x257a004c0050012 0x392007c00117ce)) (q (w 0xa3c14a84eb0cfa 0x4609c8b5703c6 0xe8c5ab807d011d 0xa3c275826104c6) (w 0x137c27084a30aaa 0x29dc28885650bba 0x40c5803b13d2 0x2d340f680108027))) (q (q (w 0x9423a80130f9e 0x27a408180b513ce 0x62c45586df0076 0x5c04c40118002) (w 0x6741d1813d0d26 0x264c38180110027 0x25436f817502ae 0x23744bd800105da)) (q (w 0x4a008c0050012 0x2f9c000401385da 0x364040800f0022 0x40038009000a) (w 0xd840098c50801f 0x400381cb0102 0x311c002800f0012 0x25bc01389ba800b)))) (q (q (q (w 0xadc0004007800a 0x2f9c07e4009800a 0x460008005001f 0x1e035800711d9) (w 0x436f8aaf0011 0x400780070027 0x2c4f84005800a 0x243b9809b0006)) (q (w 0x35dc4c54003800a 0x24cc36f822a800f 0x288c303800701e2 0x4c4f8805901a6) (w 0x26c079800308ea 0xe0088001000a 0x2c4057801b0191 0x47c036808106be))) (q (q (w 0x16000800300ee 0x40068ab10001 0x2003c0090382 0x250c00140018dbe) (w 0x1c02c824b000a 0x400980e08007 0x26c00340018006 0x2)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h60 h94 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z891,Z4120,Z891,Z891⟩,(R u94 Z1643 94),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z1957,(R u120 Z2891 120)⟩,⟨⟨Z499,(R (R Z3968 u14 14) u100 100),Z499,Z499⟩,(R u57 Z1253 57),(R (R Z2274 u100 100) u124 124),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u7 Z716 7),Z4041,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1532 94),Z2462,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z911,Z4142,Z911,Z911⟩,Z1756,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z365 71),Z3906,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R Z2059 u100 100),(R u57 Z2924 57)⟩,⟨⟨Z546,Z3986,Z546,Z546⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2332,(R u121 Z3142 121)⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,(R u94 Z1548 94),(R u57 Z2503 57),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z961,(R Z1843 u44 44),Z2773⟩,⟨⟨(R u65 Z430 65),Z3930,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1174 71),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z593,(R Z4005 u100 100),Z593,Z593⟩,Z1384,Z2370,Z3211⟩,⟨⟨Z798,(R Z4080 u100 100),Z798,Z798⟩,Z1581,(R Z2565 u58 58),Z3506⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1000,(R u101 Z1901 101),Z2806⟩,⟨⟨Z476,Z3950,Z476,Z476⟩,Z1220,(R Z2195 u44 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z649 u69 69),Z4023,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1437,Z2412,Z3263⟩,⟨⟨(R u65 Z845 65),Z4102,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1601,Z2616,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4128,Z897,Z897⟩,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),(R u120 Z2901 120)⟩,⟨⟨Z522,(R Z3972 u14 14),Z522,Z522⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3105⟩,⟨⟨(R u7 Z725 7),Z4045,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1536 94),Z2470,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4148,Z922,Z922⟩,Z1765,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z369 71),Z3914,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3990,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1338,Z2346,(R u121 Z3150 121)⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,Z1554,(R u121 Z2523 121),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,(R u37 Z1880 37),(R u120 Z2783 120)⟩,⟨⟨Z444,Z3938,Z444,Z444⟩,Z1183,Z2154,(R u121 Z2944 121)⟩,⟨⟨Z597,Z4009,Z597,Z597⟩,Z1390,Z2374,Z3237⟩,⟨⟨Z802,Z4086,Z802,Z802⟩,Z1585,Z2586,Z3515⟩⟩,⟨⟨⟨Z288,Z3835,Z288,Z288⟩,Z1005,(R u37 Z1910 37),(R u120 Z2834 120)⟩,⟨⟨Z480,Z3954,Z480,Z480⟩,(R u120 Z1224 120),Z2217,(R u57 Z3013 57)⟩,⟨⟨(R u94 Z686 94),Z4027,(R u94 Z686 94),(R u94 Z686 94)⟩,Z1447,Z2420,(R u60 Z3271 60)⟩,⟨⟨(R u65 Z853 65),(R Z4106 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1606,Z2626,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4132,Z903,Z903⟩,(R u101 (R u65 Z1698 65) 101),Z2663⟩,⟨⟨Z334,(R Z3898 u14 14),Z334,Z334⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z529,(R Z3978 u14 14),Z529,Z529⟩,(R u121 Z1279 121),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z742 71),Z4052,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1540 94),(R Z2482 u128 128),Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z944,Z4156,Z944,Z944⟩,(R Z1813 u100 100),Z2748⟩,⟨⟨(R u1 Z389 1),Z3920,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R u121 Z2932 121)⟩,⟨⟨Z576,Z3994,Z576,Z576⟩,(R Z1363 u28 28),Z2359,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,Z1558,Z2537,Z3443⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,Z983,(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨⟨Z456,Z3942,Z456,Z456⟩,Z1194,Z2166,(R u121 Z2979 121)⟩,⟨⟨Z626,Z4015,Z626,Z626⟩,Z1421,Z2380,Z3254⟩,⟨⟨Z806,Z4090,Z806,Z806⟩,Z1590,Z2591,Z3564⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1017,(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨Z484,(R Z3960 u14 14),Z484,Z484⟩,(R u120 Z1228 120),Z2221,(R u121 Z3037 121)⟩,⟨⟨(R u94 Z695 94),Z4033,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1472 u30 30),Z2434,Z3280⟩,⟨⟨Z868,(R Z4112 u100 100),Z868,Z868⟩,(R (R Z1628 u28 28) u30 30),Z2639,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z4138,Z907,Z907⟩,Z1724,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z342 7),Z3902,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1089,(R u120 Z2051 120),(R u57 Z2920 57)⟩,⟨⟨Z540,Z3982,Z540,Z540⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z749 71),Z4056,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1544 94),(R Z2487 u128 128),Z3386⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨Z950,Z4167,Z950,Z950⟩,Z1830,Z2762⟩,⟨⟨(R u65 Z418 65),Z3925,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),Z2117,(R u121 Z2936 121)⟩,⟨⟨Z583,Z4000,Z583,Z583⟩,Z1369,Z2366,(R u94 Z3193 94)⟩,⟨⟨Z794,Z4074,Z794,Z794⟩,Z1565,Z2554,Z3471⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,(R Z994 u28 28),(R u101 Z1895 101),Z2796⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,(R u120 Z1212 120),Z2170,(R Z2998 u124 124)⟩,⟨⟨Z638,Z4019,Z638,Z638⟩,Z1426,Z2404,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z823 1),Z4094,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1595,Z2597,Z3570⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1021,(R u101 Z1938 101),Z2858⟩,⟨⟨Z490,(R Z3964 u14 14),Z490,Z490⟩,(R u57 Z1242 57),Z2256,(R u121 Z3041 121)⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,(R u94 Z1528 94),(R Z2456 u44 44),Z3321⟩,⟨⟨Z879,Z4116,Z879,Z879⟩,(R u94 Z1634 94),Z2644,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4121,Z892,Z892⟩,(R u94 Z1644 94),Z2650⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u120 Z2892 120)⟩,⟨⟨Z503,(R Z3969 u14 14),Z503,Z503⟩,(R u121 Z1265 121),Z2276,(R (R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u7 Z719 7),Z4042,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 Z1533 94),Z2463,Z3331⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z913,Z4145,Z913,Z913⟩,Z1758,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),Z3907,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1132 7),Z2064,(R u57 Z2925 57)⟩,⟨⟨Z548,(R Z3987 u100 100),Z548,Z548⟩,(R u94 Z1325 94),Z2335,(R u121 Z3143 121)⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,(R u94 Z1550 94),Z2511,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R Z1844 u44 44),(R Z2776 u56 56)⟩,⟨⟨Z436,Z3935,Z436,Z436⟩,(R u71 Z1175 71),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z594,Z4006,Z594,Z594⟩,Z1386,Z2371,Z3232⟩,⟨⟨Z799,Z4083,Z799,Z799⟩,Z1582,(R Z2567 u58 58),Z3509⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3825,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,(R u120 Z1221 120),Z2198,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z651 u69 69),Z4024,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1443 u124 124),Z2414,(R u60 Z3265 60)⟩,⟨⟨(R u65 Z847 65),(R Z4103 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1602,Z2618,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z4129,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),Z2657⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z523,(R Z3973 u14 14),Z523,Z523⟩,(R u121 Z1274 121),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z736 71),Z4048,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1537 94),Z2472,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4151,Z926,Z926⟩,Z1773,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z370 71),(R Z3915 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3991,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1341,(R Z2353 u14 14),Z3155⟩,⟨⟨(R Z780 u14 14),(R Z4067 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1555,(R u121 Z2525 121),Z3434⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,Z970,(R u37 Z1883 37),Z2786⟩,⟨⟨Z450,(R Z3939 u14 14),Z450,Z450⟩,Z1184,Z2158,(R u121 Z2945 121)⟩,⟨⟨Z598,Z4010,Z598,Z598⟩,Z1391,Z2375,Z3251⟩,⟨⟨Z803,Z4087,Z803,Z803⟩,Z1586,Z2588,Z3519⟩⟩,⟨⟨⟨Z289,Z3840,Z289,Z289⟩,Z1008,(R u37 Z1911 37),(R u120 Z2836 120)⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,Z1225,Z2218,(R u57 Z3014 57)⟩,⟨⟨(R u94 Z688 94),Z4028,(R u94 Z688 94),(R u94 Z688 94)⟩,(R Z1468 u30 30),Z2427,Z3274⟩,⟨⟨Z859,(R Z4107 u100 100),Z859,Z859⟩,Z1614,Z2627,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4133,Z904,Z904⟩,(R u101 (R u65 Z1703 65) 101),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1077,Z2011,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z531,(R Z3979 u14 14),Z531,Z531⟩,(R u121 Z1280 121),(R u101 Z2313 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z745 71),(R Z4053 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1541 94),(R Z2484 u128 128),Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,Z4157,Z945,Z945⟩,(R Z1814 u100 100),Z2753⟩,⟨⟨(R u1 Z392 1),Z3922,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1161 71),(R u121 Z2102 121),(R u121 Z2933 121)⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,(R Z1364 u28 28),Z2361,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z788,Z4071,Z788,Z788⟩,Z1559,Z2541,Z3445⟩⟩,⟨⟨⟨Z161,Z3783,Z161,Z161⟩,Z989,(R u101 Z1890 101),(R u120 Z2793 120)⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,Z1199,Z2167,(R u121 Z2980 121)⟩,⟨⟨Z629,Z4016,Z629,Z629⟩,Z1422,Z2381,Z3255⟩,⟨⟨Z807,Z4091,Z807,Z807⟩,Z1591,Z2592,Z3566⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,(R u101 Z1934 101),Z2843⟩,⟨⟨Z485,(R Z3961 u14 14),Z485,Z485⟩,Z1229,Z2222,(R u121 Z3038 121)⟩,⟨⟨(R u94 Z697 94),Z4034,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1474 94),Z2435,(R u60 Z3283 60)⟩,⟨⟨Z869,(R Z4113 u100 100),Z869,Z869⟩,(R (R Z1629 u28 28) u30 30),Z2641,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z908,Z4139,Z908,Z908⟩,Z1726,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z344 7),Z3903,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1104 94),Z2052,(R u57 Z2921 57)⟩,⟨⟨Z541,Z3983,Z541,Z541⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2322 101),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z751 71),Z4057,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1545 94),Z2488,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3755,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,Z1834,Z2770⟩,⟨⟨(R u65 Z424 65),Z3926,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),Z2126,(R u121 Z2937 121)⟩,⟨⟨Z587,Z4001,Z587,Z587⟩,Z1372,Z2367,(R u94 Z3202 94)⟩,⟨⟨Z795,Z4077,Z795,Z795⟩,Z1566,Z2557,Z3500⟩⟩,⟨⟨⟨Z179,Z3789,Z179,Z179⟩,(R Z996 u28 28),(R u101 Z1896 101),Z2798⟩,⟨⟨Z470,Z3947,Z470,Z470⟩,Z1213,(R Z2191 u44 44),Z2999⟩,⟨⟨Z641,Z4020,Z641,Z641⟩,Z1428,Z2406,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z830 1),Z4099,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1597,Z2601,Z3572⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1022,(R u101 Z1939 101),(R u120 Z2886 120)⟩,⟨⟨Z491,(R Z3965 u14 14),Z491,Z491⟩,(R u57 Z1244 57),Z2262,(R u60 Z3057 60)⟩,⟨⟨(R u7 Z707 7),(R Z4038 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1529 94),(R Z2458 u44 44),Z3322⟩,⟨⟨Z880,Z4117,Z880,Z880⟩,(R u94 Z1635 94),Z2645,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4122,Z894,Z894⟩,(R Z1657 u128 128),Z2651⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u120 Z2895 120)⟩,⟨⟨Z519,(R Z3970 u14 14),Z519,Z519⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u188 188)⟩,⟨⟨(R u7 Z720 7),Z4043,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1534 94),Z2465,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,Z4146,Z915,Z915⟩,(R Z1760 u100 100),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z367 71),Z3908,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z551,Z3988,Z551,Z551⟩,(R u94 Z1326 94),Z2340,(R u121 Z3144 121)⟩,⟨⟨Z775,Z4064,Z775,Z775⟩,(R u94 Z1551 94),(R u121 Z2516 121),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,(R u37 Z1873 37),(R u120 Z2780 120)⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,Z1177,Z2145,(R u121 Z2942 121)⟩,⟨⟨Z595,Z4007,Z595,Z595⟩,Z1388,Z2372,Z3233⟩,⟨⟨Z800,Z4084,Z800,Z800⟩,Z1583,Z2577,Z3510⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3830,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1002,Z1905,(R Z2830 u56 56)⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,Z1222,Z2201,(R u57 Z3010 57)⟩,⟨⟨(R u94 Z681 94),Z4025,(R u94 Z681 94),(R u94 Z681 94)⟩,(R Z1444 u124 124),Z2415,Z3268⟩,⟨⟨(R u65 Z849 65),(R Z4104 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1603,Z2619,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z4130,Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z332 71),Z3896,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z525,(R Z3974 u14 14),Z525,Z525⟩,(R u121 Z1276 121),(R u101 Z2307 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z739 71),Z4049,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1538 94),Z2476,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z4152,Z935,Z935⟩,Z1787,(R u101 Z2742 101)⟩,⟨⟨Z386,(R Z3916 u100 100),Z386,Z386⟩,(R u7 Z1146 7),(R u121 Z2093 121),(R u121 Z2930 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3992,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1358,Z2356,Z3158⟩,⟨⟨(R Z782 u14 14),Z4068,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1556,(R u121 Z2529 121),Z3437⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,Z973,(R u37 Z1885 37),(R u120 Z2790 120)⟩,⟨⟨Z454,Z3940,Z454,Z454⟩,Z1187,Z2164,(R u121 Z2977 121)⟩,⟨⟨Z599,Z4011,Z599,Z599⟩,Z1392,Z2376,Z3252⟩,⟨⟨Z804,Z4088,Z804,Z804⟩,Z1588,Z2589,Z3550⟩⟩,⟨⟨⟨Z291,Z3841,Z291,Z291⟩,Z1009,(R u37 Z1913 37),(R u120 Z2837 120)⟩,⟨⟨Z482,Z3958,Z482,Z482⟩,(R u120 Z1226 120),Z2219,(R u57 Z3015 57)⟩,⟨⟨(R u94 Z690 94),Z4029,(R u94 Z690 94),(R u94 Z690 94)⟩,(R Z1469 u30 30),Z2430,(R u60 Z3276 60)⟩,⟨⟨Z864,(R Z4108 u100 100),Z864,Z864⟩,Z1616,Z2630,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4134,Z905,Z905⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,(R Z2034 u56 56),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z535,Z3980,Z535,Z535⟩,Z1282,(R u101 Z2316 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z746 71),Z4054,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1542 94),(R Z2485 u128 128),Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z947,Z4160,Z947,Z947⟩,Z1822,Z2758⟩,⟨⟨(R u1 Z398 1),Z3923,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨Z579,Z3998,Z579,Z579⟩,(R Z1365 u28 28),Z2362,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z790,Z4072,Z790,Z790⟩,Z1560,Z2544,Z3446⟩⟩,⟨⟨⟨Z162,Z3784,Z162,Z162⟩,(R Z991 u28 28),(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨⟨(R Z462 u14 14),Z3944,(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1206 u56 56),Z2168,(R u121 Z2981 121)⟩,⟨⟨Z631,Z4017,Z631,Z631⟩,Z1423,Z2382,Z3257⟩,⟨⟨Z810,Z4092,Z810,Z810⟩,Z1592,Z2593,Z3568⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1019,(R u101 Z1936 101),Z2847⟩,⟨⟨Z486,(R Z3962 u14 14),Z486,Z486⟩,Z1235,Z2250,(R u121 Z3039 121)⟩,⟨⟨(R u94 Z698 94),Z4035,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1475 94),Z2439,Z3317⟩,⟨⟨Z875,Z4114,Z875,Z875⟩,(R (R Z1632 u28 28) u30 30),Z2642,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,Z4140,Z909,Z909⟩,Z1735,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u71 Z361 71),Z3904,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u94 Z1113 94),(R u120 Z2053 120),(R u57 Z2922 57)⟩,⟨⟨Z544,Z3984,Z544,Z544⟩,(R (R Z1312 u28 28) u58 58),Z2325,(R u121 Z3137 121)⟩,⟨⟨Z754,Z4058,Z754,Z754⟩,(R u94 Z1546 94),(R u57 Z2490 57),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z956,(R Z1839 u44 44),Z2771⟩,⟨⟨(R u65 Z427 65),Z3928,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1171 71),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨Z591,Z4002,Z591,Z591⟩,Z1373,Z2368,(R u94 Z3204 94)⟩,⟨⟨Z796,Z4078,Z796,Z796⟩,Z1579,(R Z2562 u58 58),Z3501⟩⟩,⟨⟨⟨Z181,Z3810,Z181,Z181⟩,Z997,(R u101 Z1898 101),Z2799⟩,⟨⟨Z472,(R Z3948 u100 100),Z472,Z472⟩,(R u120 Z1215 120),(R Z2193 u44 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z646 u69 69),Z4021,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1431,Z2409,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z840 65),Z4100,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1598,Z2604,Z3574⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R u101 Z1940 101),(R u120 Z2888 120)⟩,⟨⟨Z493,(R Z3966 u14 14),Z493,Z493⟩,(R u57 Z1245 57),(R (R Z2270 u100 100) u124 124),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u7 Z710 7),Z4039,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1530 94),(R Z2460 u44 44),Z3324⟩,⟨⟨Z881,Z4118,Z881,Z881⟩,Z1637,Z2646,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,Z4123,Z895,Z895⟩,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u37 (R u7 Z1973 7) 37),(R u120 Z2897 120)⟩,⟨⟨Z520,(R Z3971 u14 14),Z520,Z520⟩,(R u121 Z1270 121),(R u37 Z2285 37),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u7 Z722 7),Z4044,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1535 94),Z2466,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z4147,Z917,Z917⟩,(R Z1761 u100 100),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z368 71),Z3910,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3989,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u94 Z1331 94),Z2341,(R u121 Z3149 121)⟩,⟨⟨Z777,Z4065,Z777,Z777⟩,Z1553,(R u121 Z2519 121),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3774,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z968,(R u37 Z1879 37),(R u120 Z2781 120)⟩,⟨⟨Z443,Z3937,Z443,Z443⟩,Z1182,Z2148,(R u121 Z2943 121)⟩,⟨⟨Z596,Z4008,Z596,Z596⟩,Z1389,Z2373,Z3234⟩,⟨⟨Z801,Z4085,Z801,Z801⟩,Z1584,Z2583,Z3512⟩⟩,⟨⟨⟨Z284,Z3833,Z284,Z284⟩,Z1004,(R u37 Z1906 37),(R u120 Z2833 120)⟩,⟨⟨Z479,Z3953,Z479,Z479⟩,(R u120 Z1223 120),Z2205,(R u57 Z3012 57)⟩,⟨⟨(R u94 Z684 94),Z4026,(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z1446 u124 124),Z2418,(R u60 Z3270 60)⟩,⟨⟨(R u65 Z851 65),(R Z4105 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1605,Z2620,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4131,Z902,Z902⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3897 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1999 71) 101),(R u120 Z2908 120)⟩,⟨⟨Z526,(R Z3975 u14 14),Z526,Z526⟩,(R u121 Z1277 121),(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z740 71),Z4050,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1539 94),Z2479,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,Z4153,Z940,Z940⟩,Z1791,(R u101 Z2746 101)⟩,⟨⟨Z387,Z3919,Z387,Z387⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R u121 Z2931 121)⟩,⟨⟨Z573,Z3993,Z573,Z573⟩,(R Z1362 u28 28),Z2358,Z3172⟩,⟨⟨Z785,Z4069,Z785,Z785⟩,Z1557,(R u121 Z2532 121),Z3439⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,Z977,(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,Z1193,Z2165,(R u121 Z2978 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4012,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1393,Z2378,Z3253⟩,⟨⟨Z805,Z4089,Z805,Z805⟩,Z1589,Z2590,Z3563⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1010,(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨⟨Z483,Z3959,Z483,Z483⟩,(R u120 Z1227 120),Z2220,(R u121 Z3036 121)⟩,⟨⟨(R u94 Z694 94),Z4032,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1470 u30 30),Z2432,(R u60 Z3277 60)⟩,⟨⟨Z866,(R Z4109 u100 100),Z866,Z866⟩,(R (R Z1627 u28 28) u30 30),Z2636,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z906,Z4135,Z906,Z906⟩,Z1712,Z2677⟩,⟨⟨(R u7 Z341 7),Z3901,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,(R Z2035 u56 56),(R u57 Z2919 57)⟩,⟨⟨Z538,Z3981,Z538,Z538⟩,Z1288,(R u101 Z2317 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z748 71),Z4055,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1543 94),(R Z2486 u128 128),Z3385⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,⟨Z948,Z4161,Z948,Z948⟩,Z1828,Z2760⟩,⟨⟨(R u65 Z415 65),Z3924,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨Z581,Z3999,Z581,Z581⟩,(R Z1366 u28 28),Z2365,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z791,Z4073,Z791,Z791⟩,Z1564,Z2553,Z3469⟩⟩,⟨⟨⟨Z164,Z3786,Z164,Z164⟩,(R Z992 u28 28),(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨⟨Z467,Z3945,Z467,Z467⟩,Z1210,Z2169,(R u121 Z2982 121)⟩,⟨⟨Z632,Z4018,Z632,Z632⟩,Z1425,Z2401,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z817 1),Z4093,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1594,Z2594,Z3569⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3873,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1020,(R u101 Z1937 101),Z2850⟩,⟨⟨Z487,(R Z3963 u14 14),Z487,Z487⟩,(R u57 Z1239 57),Z2253,(R u121 Z3040 121)⟩,⟨⟨Z700,Z4036,Z700,Z700⟩,Z1499,Z2449,Z3319⟩,⟨⟨Z877,Z4115,Z877,Z877⟩,(R u94 Z1633 94),Z2643,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z4141,Z910,Z910⟩,Z1755,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z364 71),Z3905,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u94 Z1119 94),(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨⟨Z545,Z3985,Z545,Z545⟩,(R (R Z1313 u30 30) u58 58),Z2329,(R u121 Z3138 121)⟩,⟨⟨Z758,Z4059,Z758,Z758⟩,(R u94 Z1547 94),(R u57 Z2497 57),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R Z1842 u44 44),Z2772⟩,⟨⟨(R u65 Z428 65),Z3929,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1172 71),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z592,Z4004,Z592,Z592⟩,Z1378,Z2369,(R Z3205 u128 128)⟩,⟨⟨Z797,(R Z4079 u100 100),Z797,Z797⟩,Z1580,(R Z2563 u58 58),Z3505⟩⟩,⟨⟨⟨Z184,Z3820,Z184,Z184⟩,Z999,(R u101 Z1899 101),Z2804⟩,⟨⟨Z473,Z3949,Z473,Z473⟩,(R u120 Z1217 120),(R Z2194 u44 44),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z647 u69 69),(R Z4022 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1434,Z2411,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z843 65),Z4101,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1600,Z2615,Z3575⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨⟨Z496,(R Z3967 u14 14),Z496,Z496⟩,(R u57 Z1248 57),(R (R Z2273 u100 100) u124 124),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u7 Z713 7),Z4040,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1531 94),(R Z2461 u44 44),Z3327⟩,⟨⟨Z882,Z4119,Z882,Z882⟩,Z1638,Z2647,Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
