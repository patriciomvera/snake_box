import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 5436448781) (lf 57731273498697)) (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 121510599237781) (lf 110621361574202983892762670)) (node (node (lf 14563877013) (lf 94569274638376) (lf 14563877013) (lf 14563877013)) (lf 9224218816401005428890) (lf 14967070875) (lf 8389615675)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (lf 55531042054213) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3539273) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 663631) (lf 128108474212521)) (node (node (lf 11879456905) (lf 3375485) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 119311441649815) (lf 1657385142991847472)) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 68725718556749) (lf 2072701)) (node (node (lf 87650737709102135901454371) (lf 16644882534) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125907840311429) (lf 15504023779) (lf 3211543))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 123709085556937) (lf 9224444023324234498218)) (node (node (lf 14161240211) (lf 10470088732) (lf 14161240211) (lf 14161240211)) (lf 20669939748) (lf 48933972287513) (lf 2023603)) (node (node (lf 121508719730837) (lf 17047142526) (lf 121508719730837) (lf 121508719730837)) (lf 106115691405487) (lf 139103053717661) (lf 2089087)) (node (lf 55528357437477) (lf 40136939708425) (lf 130307497681061) (lf 3440925))) (node (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486540) (lf 14430134419) (lf 130307900350637)) (node (node (lf 118209782161559) (lf 12886147096) (lf 118209782161559) (lf 118209782161559)) (lf 16711491737) (lf 136904298930377) (lf 17114783975)) (node (node (lf 10805829787) (lf 17047224446) (lf 10805829787) (lf 10805829787)) (lf 12953460897) (lf 105785658228184424664121374) (lf 17114800321)) (node (lf 1026913085091496068) (lf 8560226109437932765320) (lf 108203214782563847118569510) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 6241755149) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 3408241) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 990910679573217428) (lf 1076488969238724782)) (node (node (lf 50029859676187) (lf 109962437656616) (lf 50029859676187) (lf 50029859676187)) (lf 4094124061) (lf 1810525) (lf 8255266875)) (node (node (lf 123705863938201) (lf 125358687682646) (lf 123705863938201) (lf 123705863938201)) (lf 55531042021381) (lf 15101321425) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (lf 10994736874783114616866) (lf 1712335) (lf 1117020815994978472)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 483379) (lf 9076770979996205891734) (lf 974931)) (node (node (lf 1286173) (lf 1491011) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 105181121531399715726917660) (lf 1711436586065690684)) (node (node (lf 15235063971) (lf 139654889193596) (lf 15235063971) (lf 15235063971)) (lf 8412670172895966150788) (lf 15504007331) (lf 3375385))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 97318390292645) (lf 941365585509941392) (lf 7315742765)) (node (node (lf 117108525670547) (lf 1572871) (lf 117108525670547) (lf 117108525670547)) (lf 12282388631) (lf 136903762043093) (lf 1859795)) (node (node (lf 8117414155484147122316) (lf 1572931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691372703) (lf 9298167940976811278492) (lf 14093884496544902529118)) (node (lf 3020201989) (lf 99135754527523827993837576) (lf 130307497435301) (lf 3211553))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 51133264076883) (lf 130307497500845)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 9150593986187843141784) (lf 16577650871)) (node (node (lf 14966579355) (lf 15301640259) (lf 14966579355) (lf 14966579355)) (lf 565315) (lf 140202699612375) (lf 16980385985)) (node (lf 56628003282983) (lf 745549) (lf 131407277777063) (lf 3440941)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 15906513101) (lf 7047028777)) (node (node (lf 2214731785) (lf 3506545) (lf 2214731785) (lf 2214731785)) (lf 3288719401) (lf 1761367) (lf 7449976913)) (node (node (lf 10404368998033204142098) (lf 123156577386536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 68725718605909) (lf 16980599003)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 117111747322053) (lf 8302034753247350751392) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (lf 129204361732267) (lf 1712209) (lf 16040960235)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 53332287348821) (lf 1007667)) (node (node (lf 10478164998020239958028) (lf 1695926) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1135012671898730668) (lf 121510733455517) (lf 16980599021)) (node (lf 15235113123) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3490073))) (node (node (node (lf 22541666230281) (lf 3211615) (lf 22541666230281) (lf 22541666230281)) (lf 95119232770189) (lf 6107603027) (lf 7315693645)) (node (node (lf 117108525670533) (lf 1695879) (lf 117108525670533) (lf 117108525670533)) (lf 12953510057) (lf 136903762043081) (lf 2023543)) (node (node (lf 4228128799) (lf 1695936) (lf 4228128799) (lf 4228128799)) (lf 140200551866551) (lf 69825498701915) (lf 14093884494345342271550)) (node (lf 125905424130211) (lf 110514274869385) (lf 1062975421309026468) (lf 3227943))) (node (node (node (lf 9887797112474236461060) (lf 3539301) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 1531274456747122770) (lf 1135037413930401964)) (node (node (lf 18143619768329) (lf 16644243480) (lf 18143619768329) (lf 18143619768329)) (lf 94905178115550791936065562) (lf 6376087635) (lf 16712016089)) (node (node (lf 53328528793625) (lf 123158724870216) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 9371954918370892693662) (lf 138555109933248)) (node (lf 127005338443943) (lf 1925325) (lf 9076870068535266394310) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 15906611405) (lf 136904835915977)) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (lf 3288670225) (lf 103367511432038939215151126) (lf 7315529777)) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (lf 68723570745373) (lf 53332555767837) (lf 17114816699)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (lf 117111478853765) (lf 6778806307) (lf 3293455))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 53331750363153) (lf 16040943843)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 53332287348761) (lf 13651140118577370775602)) (node (node (lf 103914386186389) (lf 15302312036) (lf 103914386186389) (lf 103914386186389)) (lf 69823216705583) (lf 123709890928797) (lf 16980484317)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 13134568226422340206628) (lf 3244315))) (node (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (lf 130304812884133) (lf 14430150867) (lf 7315497005)) (node (node (lf 17044108140563) (lf 2031751) (lf 17044108140563) (lf 17044108140563)) (lf 16711606425) (lf 123709622493337) (lf 17114800375)) (node (node (lf 6375596059) (lf 15302393956) (lf 6375596059) (lf 6375596059)) (lf 12953575585) (lf 69825498701855) (lf 9408965512754617893054)) (node (lf 125905424130181) (lf 128107668906181) (lf 65427854647335) (lf 3424553))) (node (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 121510330785989) (lf 7449960495)) (node (node (lf 1261056276323049480) (lf 12886179868) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 7010609527555859234970) (lf 16846135515) (lf 2056315)) (node (node (lf 53328528744465) (lf 2031695) (lf 53328528744465) (lf 53328528744465)) (lf 1613893) (lf 53332689952801) (lf 3227907)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 9076870068535266164902) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 286725) (lf 286725)) (lf 1384489) (lf 6241755205) (lf 57731273498665)) (node (node (lf 1302673) (lf 3211631) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 7969714099905612644488) (lf 12215189544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9224227823600260169882) (lf 14698569883) (lf 8523833451)) (node (node (lf 123708011454623) (lf 16644735060) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 12986944728738332016672) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (lf 58827831877675) (lf 647239) (lf 1117020816129425576)) (node (node (lf 14026940553) (lf 3391869) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 9076798002144061571270) (lf 1657384043480219696)) (node (node (lf 120409073868947) (lf 16644407340) (lf 120409073868947) (lf 120409073868947)) (lf 103916399599773) (lf 68725718556701) (lf 68727732019261)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 125908377182341) (lf 15772459235) (lf 3227927))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 114912724066449) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 11274616839) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328817618980) (lf 53332287234073) (lf 2056419)) (node (node (lf 6936696433977169445004) (lf 12886425658) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691405471) (lf 139103053652125) (lf 69827243663455)) (node (lf 2751766533) (lf 44535120437257) (lf 125909316706469) (lf 3490077))) (node (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709974640019669132) (lf 14698569875) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 10201096216) (lf 118209782145171) (lf 118209782145171)) (lf 105565331456152) (lf 136904298930329) (lf 17114783927)) (node (node (lf 12819112095) (lf 13423370312) (lf 12819112095) (lf 12819112095)) (lf 1581233) (lf 123710025195735) (lf 17114603713)) (node (lf 1026915284316102788) (lf 8560262138234951729288) (lf 108203214782563297027211302) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 100344827939109294114897932) (lf 7047258185)) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 1144045712696787118)) (node (node (lf 32437539397651) (lf 11274936360) (lf 32437539397651) (lf 32437539397651)) (lf 8389107771) (lf 53332555817045) (lf 8255135803)) (node (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (lf 97926090784102505085681668) (lf 15101321377) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318601250) (lf 1695943) (lf 1925227)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (lf 417827) (lf 9076798002144061472918) (lf 974899)) (node (node (lf 10478164982626875817996) (lf 1597622) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139101174472877) (lf 123709890978005) (lf 1711436586065559612)) (node (lf 11476983971) (lf 1630279) (lf 15772442787) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 22541666164741) (lf 22541666164741)) (lf 97318390292621) (lf 1008921229322190992) (lf 59930565189677)) (node (node (lf 86321931657349) (lf 1572999) (lf 86321931657349) (lf 86321931657349)) (lf 12819292327) (lf 119311441764505) (lf 1859763)) (node (node (lf 8117414157133615890572) (lf 1597632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200686117047) (lf 9298154428528259072156) (lf 14093884496544902529086)) (node (lf 6778363941) (lf 99135754527527676485877768) (lf 1062977070778040516) (lf 3326241))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 51132995625029) (lf 139104127393965)) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638710399019) (lf 1794139) (lf 9372063017957162926262)) (node (node (lf 14966579351) (lf 2031683) (lf 14966579351) (lf 14966579351)) (lf 581699) (lf 140202699579551) (lf 16711950529)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 128108608413863) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (lf 11342766245) (lf 14832738501) (lf 136904835916005)) (node (node (lf 3288473609) (lf 3539313) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 52232775721031) (lf 7449976881)) (node (node (lf 10404369013426501148690) (lf 125355600674856) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094009373) (lf 68725718605853) (lf 16980598971)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 125907840344261) (lf 1859683) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3227987) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 5436448841) (lf 15906726115)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 48934106603593) (lf 811091)) (node (node (lf 88521223397517) (lf 14228570196) (lf 88521223397517) (lf 88521223397517)) (lf 1135012671898730652) (lf 139103053766813) (lf 16980599005)) (node (lf 8338730055520019054755) (lf 98531217821735768159698950) (lf 57731139018789) (lf 3522841))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 130303739125925) (lf 5704933395) (lf 7315693613)) (node (node (lf 702645114753925252) (lf 14362402902) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953510041) (lf 119311441666201) (lf 8523800679)) (node (node (lf 6375612447) (lf 14228652116) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 53332690034719) (lf 17114718431)) (node (lf 125905692565667) (lf 119311039013063) (lf 1062977070777794724) (lf 3326247))) (node (node (node (lf 9887797121270329483268) (lf 3359079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 1531272257522516036) (lf 1957999)) (node (node (lf 1261025489527685128) (lf 138548666662936) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 138001528610971) (lf 104576584825608357357961242) (lf 2040041)) (node (node (lf 18143888220177) (lf 125357748158536) (lf 18143888220177) (lf 18143888220177)) (lf 1630403) (lf 9371950412022486253726) (lf 3162371)) (node (lf 100617059360931) (lf 1794243) (lf 9076870068535266394278) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3424585) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 14832738445) (lf 136904835915945)) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (lf 97318524526761) (lf 103367511405016791359471638) (lf 1657385143260479568)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 11658900734477227884572) (lf 68725987057741) (lf 16846250171)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (lf 125907571875973) (lf 7181492323) (lf 3326223))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 5436416017) (lf 16846282987)) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (lf 169328817618980) (lf 48934106505241) (lf 2056439)) (node (node (lf 121506572230805) (lf 15436529766) (lf 121506572230805) (lf 121506572230805)) (lf 69823216705567) (lf 123709890863261) (lf 16980484285)) (node (lf 6778298403) (lf 8486466157489704943750) (lf 13134550210374361710628) (lf 3326235))) (node (node (node (lf 110511187370117) (lf 3473761) (lf 110511187370117) (lf 110511187370117)) (lf 130303739076749) (lf 14698586323) (lf 68726792429613)) (node (node (lf 47830433718291) (lf 17046757502) (lf 47830433718291) (lf 47830433718291)) (lf 12953395353) (lf 136903762026697) (lf 16712130791)) (node (node (lf 4228112407) (lf 15436611686) (lf 4228112407) (lf 4228112407)) (lf 1581247) (lf 69825364451415) (lf 17114833145)) (node (lf 125905692565637) (lf 128107668971721) (lf 108203214782563847118798918) (lf 3457321))) (node (node (node (lf 95118293049477) (lf 3506535) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 121510330785941) (lf 8523735143)) (node (node (lf 10268893333) (lf 13087506460) (lf 10268893333) (lf 10268893333)) (lf 9224227824150620029098) (lf 14832853147) (lf 8523849851)) (node (node (lf 10625473221738958618640) (lf 2031823) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 46734412161093) (lf 53332555735073) (lf 3252619)) (node (lf 6715398561535624495238) (lf 1679437) (lf 9076870067985174806694) (lf 3359035))))) (node (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 5167947789) (lf 7047274569)) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 1269787) (lf 12886278184) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 16846119067) (lf 8523833435)) (node (node (lf 88521223381137) (lf 138552693194836) (lf 88521223381137) (lf 88521223381137)) (lf 55530236715013) (lf 12986944727638820388896) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (lf 32438747488291) (lf 778319) (lf 1049465172316979368)) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (lf 864788446912512144) (lf 8191327264458147414166) (lf 1007735)) (node (node (lf 981871590655615122) (lf 12483739706) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 68725718491165) (lf 68726792364093)) (node (node (lf 11476967587) (lf 16913465468) (lf 11476967587) (lf 11476967587)) (lf 7822338331541218279556) (lf 15369789603) (lf 3277079))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (lf 90673421184014633310388236) (lf 123709085524113) (lf 7315742821)) (node (node (lf 86321931657363) (lf 1490951) (lf 86321931657363) (lf 86321931657363)) (lf 20670021668) (lf 123709622509781) (lf 2056403)) (node (node (lf 8117414157133615939732) (lf 125356808634426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117051) (lf 9298167940976811344076) (lf 69827243663423)) (node (lf 6778331173) (lf 99135754527527676485877828) (lf 130307766132901) (lf 3522845))) (node (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 139104127590605)) (node (node (lf 118209782210711) (lf 13087473688) (lf 118209782210711) (lf 118209782210711)) (lf 136351657033880) (lf 136903761928345) (lf 16577781975)) (node (node (lf 10671579287) (lf 14362894422) (lf 10671579287) (lf 10671579287)) (lf 1581217) (lf 123710025195679) (lf 16980582625)) (node (lf 1368103) (lf 8560262142083443769480) (lf 128108608643239) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (lf 10920940888539839889416) (lf 14027432133) (lf 7047258153)) (node (node (lf 2214731789) (lf 3457393) (lf 2214731789) (lf 2214731789)) (lf 1450033) (lf 990909030104334484) (lf 1144045712428351662)) (node (node (lf 50031738724379) (lf 116559507521576) (lf 50031738724379) (lf 50031738724379)) (lf 33539064438813) (lf 68725987057755) (lf 17114833147)) (node (node (lf 123705863938193) (lf 16644751446) (lf 123705863938193) (lf 123705863938193)) (lf 97926681079912863791333380) (lf 15101305041) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (lf 96218878664867) (lf 1827023) (lf 7449960547)) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (lf 417811) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 10478164998020239958042) (lf 13423263816) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139101174472861) (lf 123709890977949) (lf 14020088513050138345532)) (node (lf 12013854883) (lf 56630687899719) (lf 8634112179769926238370) (lf 3424537))) (node (node (node (lf 40133852209157) (lf 3473755) (lf 40133852209157) (lf 40133852209157)) (lf 130304007577771) (lf 1728595) (lf 68726792478765)) (node (node (lf 117108525703317) (lf 1597575) (lf 117108525703317) (lf 117108525703317)) (lf 12282290327) (lf 123709622509769) (lf 1728691)) (node (node (lf 2214846491) (lf 13423345736) (lf 2214846491) (lf 2214846491)) (lf 105015911309487) (lf 1826911) (lf 14093884496544902398014)) (node (lf 6778298373) (lf 99135754527527676485861384) (lf 1062977070778040484) (lf 3359011))) (node (node (node (lf 24740957888517) (lf 3457381) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 51133264076869) (lf 1135037413930598604)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124558541550665770) (lf 6376104027) (lf 2040055)) (node (node (lf 8191210140627843104918) (lf 2031811) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 680003) (lf 8265145767599913156766) (lf 139654890193120)) (node (lf 96218610196643) (lf 1679555) (lf 127008828350631) (lf 3522861)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 15906480325) (lf 128108608659657)) (node (node (lf 5435957257) (lf 3359091) (lf 5435957257) (lf 5435957257)) (lf 3288703017) (lf 65426780905495) (lf 7449747505)) (node (node (lf 87421711769747) (lf 126455112319016) (lf 87421711769747) (lf 87421711769747)) (lf 8389107757) (lf 53332555767885) (lf 17114816747)) (node (node (lf 8265006124671624741008) (lf 16644833376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 112713432342661) (lf 6913040483) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 6510223437) (lf 16846266603)) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 48934106603545) (lf 811059)) (node (node (lf 121506840682651) (lf 14362787926) (lf 121506840682651) (lf 121506840682651)) (lf 1135012671898615964) (lf 123709890928845) (lf 139105067180253)) (node (lf 1351717) (lf 127008023060679) (lf 59930162274341) (lf 3162395))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125901) (lf 6107619411) (lf 8389501005)) (node (node (lf 954846693886673028) (lf 15033491552) (lf 954846693886673028) (lf 954846693886673028)) (lf 16711688375) (lf 123709622493385) (lf 8523800663)) (node (node (lf 2080595991) (lf 14362869846) (lf 2080595991) (lf 2080595991)) (lf 140200551866527) (lf 69825498701911) (lf 17114718399)) (node (lf 95119098552453) (lf 128107132035271) (lf 1892455) (lf 3375401))) (node (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 1531274456545771588) (lf 7449960551)) (node (node (lf 1261056276323049494) (lf 139648178307096) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 102816351084699) (lf 14967087323) (lf 2040025)) (node (node (lf 53328528777241) (lf 16644636744) (lf 53328528777241) (lf 53328528777241)) (lf 1728707) (lf 1843297) (lf 3187075)) (node (lf 127005338427555) (lf 1925315) (lf 8781695141208057757862) (lf 3473717)))) (node (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (lf 25841543503907) (lf 15906480269) (lf 136904835899593)) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (lf 106114751783085) (lf 103367511432038939215052822) (lf 1657385143260479536)) (node (node (lf 120407060603027) (lf 12215222316) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 53332555702301) (lf 16846119099)) (node (node (lf 2886000675) (lf 16644866148) (lf 2886000675) (lf 2886000675)) (lf 125908377247941) (lf 6913024035) (lf 3490067))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 6510223377) (lf 16040943787)) (node (node (lf 14161207443) (lf 10200743943) (lf 14161207443) (lf 14161207443)) (lf 169328817618980) (lf 53332287332425) (lf 2023651)) (node (node (lf 121506572230797) (lf 2031798) (lf 121506572230797) (lf 121506572230797)) (lf 1432179320012783646) (lf 139103053717709) (lf 16980353213)) (node (lf 3020234789) (lf 1646665) (lf 13134568224772871192612) (lf 3375389))) (node (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (lf 6936768500368374268044) (lf 14295916691) (lf 59930162339885)) (node (node (lf 47830836387863) (lf 92369177608216) (lf 47830836387863) (lf 47830836387863)) (lf 16711688361) (lf 119311307448473) (lf 16712130775)) (node (node (lf 6375596055) (lf 2031808) (lf 6375596055) (lf 6375596055)) (lf 12953575585) (lf 69825364418591) (lf 17114833089)) (node (lf 774711505958748292) (lf 8560262142083443769540) (lf 108203214782563847118798886) (lf 3506473))) (node (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 117112149942421) (lf 7449927727)) (node (node (lf 10805780631) (lf 13892812828) (lf 10805780631) (lf 10805780631)) (lf 9224227824150620029082) (lf 14967070931) (lf 8389615723)) (node (node (lf 10625756950164884652048) (lf 117661971955796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55530505183301) (lf 12986944728738600517712) (lf 3285391)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 1908841) (lf 3440955))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 7315628109) (lf 7047274537)) (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 990910679573217476) (lf 1144045712696983758)) (node (node (lf 32437673631771) (lf 11274838056) (lf 32437673631771) (lf 32437673631771)) (lf 4094124077) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 55531042086981) (lf 15101321437) (lf 3490053))) (node (node (node (lf 9592613182895642705925) (lf 3244363) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 10994520702001000833058) (lf 909391) (lf 1117020816129196200)) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (lf 1466419) (lf 9076798002144061571222) (lf 974947)) (node (node (lf 981886983952621714) (lf 1573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 1711436586065690716)) (node (node (lf 12013838499) (lf 17047683198) (lf 12013838499) (lf 12013838499)) (lf 8412634141899923931268) (lf 15772475619) (lf 3326231))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (lf 90673421238059478307602444) (lf 1008921229322191048) (lf 8389501035)) (node (node (lf 117108257235091) (lf 1491079) (lf 117108257235091) (lf 117108257235091)) (lf 12282388647) (lf 119311441764553) (lf 2056371)) (node (node (lf 8117414157133615939724) (lf 16644522042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691372719) (lf 8265136760400524181660) (lf 69826438225983)) (node (lf 55528088969221) (lf 99135754491495030974873608) (lf 128108474179749) (lf 3178785))) (node (node (node (lf 7379454317793767399558) (lf 3375461) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1433647) (lf 1744981) (lf 139104127590573)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136352328122520) (lf 9150593986187843240088) (lf 16577781943)) (node (node (lf 12819095707) (lf 15033983072) (lf 12819095707) (lf 12819095707)) (lf 12953460897) (lf 123710025162911) (lf 16980582593)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 135805726957799) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 14832771277) (lf 57731139051561)) (node (node (lf 5435957261) (lf 3482023) (lf 5435957261) (lf 5435957261)) (lf 3288719405) (lf 990910679573102740) (lf 7449976937)) (node (node (lf 50029859659795) (lf 117659019165736) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860077) (lf 53332555816989) (lf 16980599019)) (node (node (lf 123708011454621) (lf 138552827412566) (lf 123708011454621) (lf 123708011454621)) (lf 97926681115943859833552900) (lf 15101206689) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (lf 102816082665643) (lf 1958095) (lf 109412288176133265261609002)) (node (node (lf 10109185075051814371347) (lf 3359103) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 3959840803) (lf 1777753) (lf 1007699)) (node (node (lf 10478164998020038606860) (lf 1491023) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905906333) (lf 139103053766869) (lf 1711436585126035516)) (node (lf 12013887651) (lf 98530627489893313900199942) (lf 1876069) (lf 3473689))) (node (node (node (lf 40134925950981) (lf 3277149) (lf 40134925950981) (lf 40134925950981)) (lf 103915460059301) (lf 5839167571) (lf 8389501029)) (node (node (lf 117108257235077) (lf 13422878792) (lf 117108257235077) (lf 117108257235077)) (lf 9076653868811560468630) (lf 136904298930391) (lf 1126035161941164210)) (node (node (lf 2214846487) (lf 1572943) (lf 2214846487) (lf 2214846487)) (lf 105015911309471) (lf 53332690034775) (lf 14093884496544365527102)) (node (lf 95119098552483) (lf 119310502125765) (lf 1044961022799544484) (lf 3211559))) (node (node (node (lf 42334217805837) (lf 3506533) (lf 42334217805837) (lf 42334217805837)) (lf 4228243499) (lf 12544200349672429731908) (lf 1067481769849749676)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 6241869907) (lf 16712130777)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 811075) (lf 9371954918371161129118) (lf 139654889996480)) (node (lf 127004935774371) (lf 1794253) (lf 131407143297191) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (lf 15637749925) (lf 13758931085) (lf 128108608659625)) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (lf 3288702993) (lf 103367511432038939215151174) (lf 7315726417)) (node (node (lf 102815008792731) (lf 16644374568) (lf 102815008792731) (lf 102815008792731)) (lf 8389107741) (lf 68725987057749) (lf 17114816731)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 125908377215173) (lf 7181475939) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 6510223433) (lf 15906726059)) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 53332287348809) (lf 679987)) (node (node (lf 86322065875085) (lf 15033876576) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 139103322218709) (lf 139105067180221)) (node (lf 2751766563) (lf 7896134315035445444742) (lf 13134568226422340206660) (lf 3195163))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 130304007577765) (lf 102157552558725185994768402) (lf 8389500973)) (node (node (lf 1237015) (lf 2031623) (lf 1237015) (lf 1237015)) (lf 16711606441) (lf 136904298930389) (lf 7986798679)) (node (node (lf 4228112411) (lf 15033958496) (lf 4228112411) (lf 4228112411)) (lf 9371810785588483047582) (lf 53332690001951) (lf 17114587327)) (node (lf 125905692598437) (lf 128106595147913) (lf 61029808365639) (lf 3408169))) (node (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 1531274456747122756) (lf 8523735147)) (node (node (lf 1261056275853262856) (lf 12215091228) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 138001260044443) (lf 14832853203) (lf 16712016089)) (node (node (lf 53328528777233) (lf 138551887888456) (lf 53328528777233) (lf 53328528777233)) (lf 1859779) (lf 53332690051105) (lf 3195139)) (node (lf 127005875298467) (lf 1925339) (lf 9076843046387410583718) (lf 3506485)))) (node (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 8707854109071898083468) (lf 136904835899561)) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (lf 106114751766697) (lf 119311441748167) (lf 1657385143260282928)) (node (node (lf 120409073885339) (lf 12886310956) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 68725987057693) (lf 9372081034554964132026)) (node (node (lf 6644097059) (lf 138553766936676) (lf 6644097059) (lf 6644097059)) (lf 117111747289221) (lf 106993846205060452603936802) (lf 3162391))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 16846250155)) (node (node (lf 12013756563) (lf 10201653272) (lf 12013756563) (lf 12013756563)) (lf 20670021682) (lf 53332287332377) (lf 2023635)) (node (node (lf 121508719730843) (lf 16912924796) (lf 121508719730843) (lf 121508719730843)) (lf 106115691405495) (lf 121510330736797) (lf 1139548160517701820)) (node (lf 24741763391493) (lf 44535120453701) (lf 13134568226422339960868) (lf 3391773))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488486564) (lf 14698602707) (lf 139104127639781)) (node (node (lf 10256777031044682629126) (lf 12215058456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688345) (lf 136903762026649) (lf 16712130743)) (node (node (lf 6375858207) (lf 16913006716) (lf 6375858207) (lf 6375858207)) (lf 1581245) (lf 105784551419033653416149022) (lf 17114800353)) (node (lf 1026915284316102818) (lf 7969930299079227113608) (lf 108203214755541699262988326) (lf 3522857))) (node (node (node (lf 918828891648401540) (lf 3359083) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 121510599237829) (lf 8523735087)) (node (node (lf 10268876937) (lf 16644276252) (lf 10268876937) (lf 10268876937)) (lf 9224227824150619963546) (lf 16846151899) (lf 8389615707)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 42336097181701) (lf 12986944728738600517664) (lf 3326211)) (node (lf 8486322024707362447494) (lf 6241787981) (lf 7047274597) (lf 3244349))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c0da864304c90be617f86c705f124860e2892096a70de421883ab07c12d4627c84fb05f90ea61b883a890e722c44394b4f876a128a5a6c2c10fb6082a5a5c44f08e11fce37d87f2969313dc27a84a2968f104c20783dc93ef19cc4fb4b4586920d1c0444b43839606f44894b418d4e16e259fc2b1063e0bf259ec44f09352cee21b86a2967316842f84b378d561aa45924a87857e1fce3f98a870e552cd606b854d094d2cce0e7823304b92cc611981b2965f046c0a24b2d85520c2c1614b2b80f206140a54773913a1dcc003480d91322032594c4cf094d2c9e4e287d4964b0afc591c9e908e12c86246848f08b213a258fc51f0e5520b641683ea81e70afc3f880f2963b12fc58b4b1b838a18341084b19847a0c0a58bc0f90fe20afa58ac459098e1222589c52f0a0d10e621c83ca96232c1c539872a961f0c2c5204b0d90b21612585c6b10d6a1cb4584c86d0b712c1e28b8470960b1abc2384b038616273a41bc8370792229440c4b0180aa10dc1e64aff85822bf635b847095f715342564a2b858a1f6e51587da95f329cc2384af783ca083a57ac72915e728143514af18c3e173a577c2a3053a0222576c86d0b6d28ee0ba858490db28ec43647ad8f5a226c42c8add89862b72517c4c315951ec651787b095d7193c39447b391361eb23c5c78b0f651e4e3c9808095d326cc40c42bb8552071415d8ae78fe203e2572c5950bb50406362848702021232571c07d04c51e163c287da95c305d428c858508e21a6435985b88fb3226c3ec4adf882e174256ec4370b092b6e1d585f6904f209c1f54ad981f21f6c44787ae93d727ac41b4ad78b7e21a43eb4ad38a322b4a56ac5bb0d6611ca569c4bd070211da568c70d134e1d9c4b04acb82ea2b2a567c37908ed2b362608acb80aa03e2564c6170b992b1e1c985ca958b0e742e841bf837e0842414c84f0efb0fac3be8828958701f41324ac18d8a0e442638486957f194c1224abd90be1ec255dc39b0b9d1e0e3f987f50f061e14453886d0e5a1ab42dc4ab7860e2ada55cc325046e098a55bc2a913b92a762d0861715392ad6308843707952ace2d086e5076a18542fb4a838db618645414ab18b721ab43944aaf8d9e0c0c22d81650249208e21a843d07d601c4411889d0f192a9e2978aa6908322c442041e385620cfc17e41df83be00340f14aad862a0af2402c797110a2012555c0a501112aa61ce8486954f116c2464aa58b420e5c30a85ce83b307641d185ce9547158c22f84a2954306d415e4a9f88b6121a54ec1d10b9922be45788b10fdd2a6e2d185ca95330e34411889d10151dd63ba882307d52a5e07083b509512a5633d85550e9d2a4e2ca85b89523227c3bb4a8f8df61ca2546c2a906162a2e1618a8993a21ca2543c89b114d2a16318868b05120a0c17d4a83876a290c36485f6950305a4280856e94ff113c24c4a7d879202541e247518d6e11ca3a7c7510d4a1d3a53dc70705d929e635586b10e9929de4e082bc94eb07144ce4189830e06244ab4a73914e20e644d883894e311342534a6f8d621caa536c7c30112045c1a782fc8f8708bc3e14a6b872e172a534c4510a2211d2533c67b0d352996361873e94c70ed42564825904a0faa3e1c34d05f51e263c487c294c32494183891c94bf0d4c1aa808894bb1c4c38c876c94b7249c1a8896094b308cc18047a7819a150422c84888f031e9c1f587811059295e33d86a086870d041a14a558aaa1d32529c29b0111294626e80cd0205293e3648488949b145c2c24a4b8be6256a524c9e908e5291e2d085ca8f7f22943df4a458e320c0a521c3b50dca12a2520c7010e5528fe2f78758947b1b6c36e83ba9453091c51487289477223c4544a39872e173a0f6c1cf053607b410c4a378ff20b0251ac01b06e20dcc1f14a33858228c64e085ba86870d0c0444a2f90be22aa516c27b02c60222515c7850fe91f163c587c4945322a43f5c88f0fd5289e35185bf144b2224434c8a510d1288e22d8488942f1b242d28a170915288622784728f6f227c3db47e7914a1f9a50fc7f311361fa250ec5851413282441b4a1b9436245c16f890494370b8416d895c94331b2424344e589ca13744c14a17818e006a435c89b10d5285630f89748f3f22743cf4a138e9228464fe8854941f02041f58793113e2092506c5370911217642f885c941715fc451c8a31413229442b4a0788b212a2502c9cb1111280e34e8749140327f44434877913621da4ffc86713fb22c4457487390e617724fdc1650172039a4fcc5550afd27de2a6874893eb150439f49f392ee1d9c4a64845916a226c42249f188b61b3a3fcc78b0ff127be22c84a293db03dc3f8c7f113d722943d549e9907a1fda4f3c5230e55225644a86b893cb01e413249e3902a1e6e04087810f35278603c808893bf147c2bf49dd837a0af24edc1cb057927660c181930111275e1bc847293ab0aa439689d3857e27464dc88a6907b1e2441e49cf85520afa4e6c26504c2069411f49cb914a228a4e4c4630d9d271e43389c5916221ca3bdc00701021ddc44f87928ef3001c3bd8778938716e44e0c7f5137f223c43649bd914a20da4ddc00707d61de444c882693731e0c3f949b78e021ca24dac11f060126ce45287f0936306340c08088935f069411e83f587ea006a4d6c4350a3a16124d5c397090d) (q (ReplayFast.packedGroup 6 0x128a5edc4bf0a3211c25ecc295123d2f5e3838a5497ab168430985cc97a71c1c5dc4bd18d861b142fb82cd09512f3e30985a109a20ed455985f1008a0b340fc81f714861a2c23083f50c622f361cd85ca9797295449a4bc98be217dc143868a978f0ed42d08ab30be20a1c34581fb0c62068c2e64bc59782237a5e1c32d029521163a48845092d2f0616a88e0944f0a543298437144d2efe285851510592ef62d0879d103a1a8c35086430ce6172c2f88bbb86f20eac1e24a558daa29525dcc6d30cf61d2a5dbc81b11152ed60f2820c97672ad440d88b48cb319645d64bb18c3217ca5d7c75d134d2e360078b8c975b15442ac8a0e975701440bc80f8975301543088210974f1b942fe86110be20ed44ba406b852601ac1234ba588a611c25d1cae907992e863b38b9f8eb625825cec4d112992e6600c8017001e20ca5cac95b09a20ed430c8b948ea71f7c41044a5894a12a43a98b9897371e743d74b998d9217c25cbc435141d2e562f886c909452c360ba8519097e2c345424b93876a0f7a5c8c055156920be00c8017105d29c606b854d14e12e3e02a84c315692e3600c801710952e2e3b38b898eca255a5aec21f0ef52cfe1c1847696531d9c3b2894d12ae14640ba8a2f161b10dc3d98b0c96270a543514a8d8d461f6444544238846278c1d94a6d8c261684522c5cf0b9a1054030490b9216241c3bd40ed82ca02e40764a3d864601e412e496d8d8a12224b3c32313c9259634185a70c81258e1198b6d0031252e15c8b5d002d24ae15c8b510a7e046c00b871b05f923ee22280a891cb1c7428348d5894a129c37283b891a7168c36748d185620d4452248cf85720adc1f948cd823e1c7455c48c185560ab43bc48bf91622d9c1308417091922c620c84150919229638e887f05f9227e08b834f05f12276158835111371c6417d405780ae02a244cc31d053a0a8c44748978b2e2252447c3430112045c17c488d856e0c02440c6c5091517e6366848c8beb17d435e85f890ff048c1f9487986e21232432c951046e003c4a88233046e218e00b883290bf0c8c53648538e022a3200dc8d50035213645f884c909723644254847918e211a419c8cb106520c64698830905f23044174807919e201a3aac71114790fe646883f886e7011c1b9442b85121d521d2c42b07490eee21583ba876f10ac1db43b988560ee21d9c42307650ec621183b0875f108c1d743b386d60eca1d8c36b07610ebe1b583ae87f323341fc401980320fe2007c00f07f1005e00b83f88037259c00d484d91ca006a425c96d0035211e495801a9067252c00d483192ca006a417c8fb0035201e4b1801a87e70fcc00d437386e6006a1bac37500350fb61f6801a86e30dc400d437786ee006a003c807000d1f9640387e48fa7201c3e947cb900e1f2a3ddc8070f751e3e403878e87d7214c1f5408190a60202412c85310611e5644c879488af226422b47d191321f423d1c8990f45204e44c88129013227c4124777913e1dda3c3c89d0f0d1ed644e87b48fbf20243ef47ed90121fb235cc89b0d71206e44d881a8f3322943cc40af90be02ba013c85f004d20ae42f8846903f217c40f440b911e102a40ec88f11191f3644788788f3b223c40e462f916218ba3c8c8b10f21068645881a08d73225c35c462f90fe18ba3ccc8810c5d167e432859e8f2b218c2cf44f3909a13ca3c8c84b09e5115e4198456881720bc20543eb90560faa0d0c7cd034102be3ce80ae81031e6404047878f2202023bfc7950101009e3c38026800f1dfc00347558eaa2b86318868a959712fc57043bf896e0efa411c421104529b61588a6c950b12f4565442f885e2a1250bc377142d2ae619f8b3e95071b745944a3d88b62c4a3e1c4d115051a263318ab88d030ac43e141eb807a07aa22bc36d08ad167e1b7859e871b0da41c64561884e1a022afc4250abd11262128560871f0da41c7438b86d20e2a1d9c03f07650ec601f83b0875f00fc1d7443f884210fa06fc03b01bd0e961b98a3c80c30dc41d2404180820182031c04100c5019e0208066885310a4224444b8852112a223c429088d03a602180e881db010c07640e78086039a0ffc04503fd07f602281fc8adf10bc34441fb808a07ea100c045040110b6216856e88cb0dd423243a786e20e9a343c42f0d0d1a2e217868a8d1b10bc34645ad86ee16b22b9c42d0ae515b6216856c8ae310b42b843bb86e60eea1dbc373076d0ee61b983b881d7010c075406580820192540c42d150127ee02189fa970f2c143954b858dca0ed42f847978f2e0202548c00715221e825c1c52309552e0615682ab03861de25bfc74b0d3a0a443a4869d02be0a64402c805067907c60f8828a8eef1ddc0034b7d8c86097a5bdc23504bd1fee45887fa945b02945164b79828e02cc0a54b778b4a06ca5bac6b50b7128fe51f82ce96e71ad41604895916222525b8c11105e12dbe11982fa96db1c6c17d4b6b846a06ca5b4c54d09452bf657e82be96cf106420d826091b7010c02288db0dc60b3a5b2caf90e552d8e1588b6186462d725afc2b116bb1c6c11b82fa96b7028401b455d8aba156c5074b5996b202021dfc57d077e125a5acc791113a1f1a5abc1d70ba512ae18b8a86894b129435f84aa96ab1bec3954a998dca0ed4255488595320faa402c80501011e5e442879685ff) (ReplayFast.packedGroup 6 0x9d42da820a981f012c0128210981b10d428a857c909f11c420184728a531df4427852898170db41b48472978f1b9430a8bc69803199c39f41538e0e054c60080f49813114428585510f21301e227845315232a4406f4c018e0e05746004bf78f0e1e4c405877708a611c423984030719054e0a881530e992d665ac817c97eb109c212874897db1c1c2ac8c00969b1c1c19c867f0e952b5660285bf070e2022532ca650ba11f4e2bc89190fa6245a565c8b70f9a176a3e9c76712091e0616a89048af315e449f89a505aa257a32cc2d5127d15e632c8579128d1b1e40e87f48c9319ec36987488af30aa4478898312f2235c4b5895d0ed2265425f8579060a0cac19682bf124623fc3fb829502ea146455e8789107a21744d680f5025a11c460181070216113c03780df0c921e022bcc98311e224f44ae8769132a12fc3ae89a70e0e0aa44bd87d30d861b1c35d870f0e221cc45c68579169a0b043fb8789107a2174565828d052a248c56a88ff061205d428c8bf495ab2b0c03e81db03a6052c0a380b310952b2e4c188f1169a2fdc25f8acb15a92d360da81bd0ba2248c20b836304c92b561608b4d0fee079455e8c06959723c40ba88ff159606d42e884170742052c0a380b301a92b2e16087f517da1e144d08ba917f225d22bcc3fb097e25e446b896b133a29d430682c10fee1fd455e883d10ba26fc5d58ad5180630141bc882d0af20a541488acb12462eb43cd88ff00fa05c420f84310b0515e616087f7157a2eac3fa881d0fde27f435d86c7169a07942bc8c0781ea035c5ff4c058c8a165c2dc4c0388a2142c2384bff86b60b3a2bcc1710f3609cc33f86a10af21d3a5fdc6770c8a1a723e9c98311e212fc38382a912f2235c4b5873f0c862fec4ce8a750c1a0b043f787f70fea27f455e883d137e2eac56a85b9070e1a9c35985950b2e1664238850b105a1f4c5ff8291175a1e6c600c33b0e992ffe16087f5103a1a745a68bfd84ea07aa5fdc643130623c425f8707055225ec4bc88d712d62f14333866512462e340de8307052a2adc27587ef0fee1fd403787fb157a20f43f588ff1756091c12180690442087c0a58147020a02cc17780d5067600743c3877f0f1a1de42298a5697f30e4c30a85ca97ef17f430885cb072625d2501c6070cf6280a5fac13108ee161403483790862107a5f9c6d513192fc6043808305492fbe500869c978b1c3c32f873e8cb3196449982d512a5196632c8bc48ea316ec438886f0ff220f43a882c081b30b5449c406f837a0b143fa87eb0fee01ac123824300de01b406c4775848e090c03882230eea1e325f4c2d512752f7606b82ce97670b544a140d98552088410f8223104e20b43bc879b08a6042c06c80ae973325345bcc2d512592d4e4a88b9896530b143f88acc905f003c4174b1d8db21b7c4a04921837a248201cc03b007203da52bc473004610140384863837a2ea232cc76717162e8449388c91292253c4a184bf0e0e0aa432c829505220a6448f88630bfa2c744ac81c505821fbc3fb87f513fa20f44df8ad507020e1c4a6861912b6165433d86d314ad2c7637886df171612fc3b388cb17421d6c3b2861d0c26199c594894d12b60ee447c80550cf61b4c197873f0d8a1c4453889550aaa0eb45d9874894e32f7425448638ece196414a891f05320a4415486df17421c1c5c584bf129e2524464886312b2071430682c10fde1fdc3fa884113fa20f442e89bf15962b5447c837907120e041978a7112aa113c36a855517ae126444a833b01b616643bd4a718ece253415482c10fde27f436f8ba10e0e253c4a488c90eca12442688b1d12b62ee4538833b0efd2c761da83e317a20f74051873f0cd6112a538c5950cf61b4c5f4486397161d9c5bc886311f2113c0ba8a7112a91966379865894af16e43a48645175919661548ba10e0e2e2c25f8767129e2524464865912b2071430682c10fde1fdc3fa89fd157a20f43c289bf103a2eac58d8ad5009201541bc8387129a295c4aa844f0daa2f5c44a847106720cec2cb850b141d295e26883e307ce0ed42188a5712b5196615486df171612fc5d087670cb2255422786d50aaa2fbc431891f060e2adc58e87ef0fee012402a8841107a21744a6849708e62d4c2c1486397161d9c4318b79060a23e415f89e917b52fbe5c58ba10aaa1b5422782a90e0e12fc3b3817511f22de448f8ab70fde2fb442089fd112a256c24b87490b262ef61d586730be12de619788628cb30aa436f8ba10e0e2e2c25f8767129e2524464875b177a29c448f8307156e2c743f787f500aa01444fe881d129a2f3c4ad86070cf61b4c5dc869d0e920ce4324865894e32e2c25f876710c60c1419782bf11f21fdc5948519157a20f442e84d101ea2f6c538857e90c7199c5c584bf0ece25445bc873f11f21b0c38787111652172c2e680350726074c4314bbd85522e843838b8b0eb61d9c0ba88f9177a0afc55b830516f2247a5dec6df0fea2fb44ad8bcf129a184421b8bbc97db1fd440e87ef13fa181c33d86d30d4215e43a44b7992a2199c39f86c30e1e1c442e585cd006a074c419801700fa2de25f5c0b3028d2fa640988c1075e0b042ed87cd0fe92b6656c8b1a97cf165430185b897cb07042dc4be381ae03da5f0c9310032003c00b884697bf21043d44a25944a1a725eec0e5085a))) (q (ReplayFast.packedGroup 6 0xef4264845919562eec2434cab8dbe132422c8cef14e232ac24349d78b261acc4eb85ce9a5b20ac4ad478d8b4217c45e483f10c621e321dbc047076d34ae1bc8643187534a62438489006602c41bb4c45988a11ba569c1cb0ca63442415c6050cf620aa50ec1750a3228745694d2788c2038c25649c7938e176a692c32f123d348e23286ce9147130c21b88a29a43122c2448413074d228e0ba851f0b0a228c397416588ba02c424640b981720592502c64f0a2e1a74502872693ef0ed45c289f70945347e208844a99db1bec3278cec916b12c428b85550df6229c42c88b50e4e15f43488c5c9a3b10541d44d1b9742257a687c2b31a1d34664a987671309345e140823c9a2b193c6884d138ab21d32688c5950bfe16e234ac6fb0aaa344462e86950d2632d2688c8b31172272c42e87270d3215f266fccdf1069343e15a8832930f343c4c3897f097225f24c3c4bf096a261a687c8e911da12c44754d0d86da0da423a416582ca03a2685c0cd09ba123a026c04d01f128362628a0c96eb21ac5ba4d098a46310a683c2b306e530e661c88ed12fe24444c88cc58982183c6624d05801600540f04a0b8a3e282a58fc31712bd23f637d8b1e908b26cc4e582bd0d621cb2417c8fd105d20ae1d686d5096e155441586ad0d662112555c97b0cbe19945c6416182c22aaa681c055098603e2142c281050a06ca56fc41d15bd340623180b30a0d33fe582872699fb071415682c099f7143c2a8857e99f310dc2be4c318b2e30c267bc67b0bb933d607086e90996281a66cc51319b12dce243837916e616ea3b9c77310160e2a518c48706f228c416247d18fa21dfa679c26d04d21772678c1c50b7d02560c5817f0111024e04980950d45024604a80910b05251e5d9894699df116426484888c9b1bf4326872899db17fc671444990a21122675c81d0f5d039e0b580e697672ecc4924ce9836a173a252c3b50949339e3c588ba94231d34508857e99cb116426486dd18fe281c657816b091213d42164bef97de1d2a671cbb90cf62fba670c0cd091d337e4fe8c5c99bb27f45dc4cdb8d7e122a286c50d19b31bfc3954cd78e561ca4203850d104d33563938a0514cd334e2ab854f141d1f363e6883a99a30a545794ccf8a121222666c77f1997230415f4b7596ea0af2549c64f038a2a4a579caf30e5d33262db8cc78d5a1c9a591cb23115a229c3fc883915f92c8e537872b057e1abc5914cc587021d42661c60d038a082a2adc4550ab61b5433d83ad1089330632386fd0e5132fe33f8677141d2e061628b81057d2c4622785171621282e505872a997b10dc3028a66997711dc622cc45079932e61828c5a976f014c21d8cb7176e1a8265bc605075a0f2a65ac727114615f2572c5ff0da619ec5724cb385661b9c0fb82ce996310dc2c14caf8952128c0b58cad8162039a64eca090afd1e365ea8787993a172a038c7870f1a01c2655c03307de0e9a652c703194932a62278496994f11642434ca58e0a283a651ca37104132862978488993f1c143a44b97887a2e5a5f3c1c517cd327601a806099370eb42ed487b886e184435048778ca61a72415c5db10f621dc41588b5092e1abc62e4c99852a2ea264bc7db175132563ef8ba8992722543f74c91874600c42e94c8f8f1628ba646c4590d9d322e0ba80f49913104c2e9485b8f3a216a643c1d303b60fd2642c6cd0911320e38786ce8d731ae44534af98a462be44f34c818616250a63fc6dd099227ba63ec811075d31de13f8c768043008407c87ab136626f4160802508e531ee0e682c08043007c0108a4896df0adc5b74c798572046c17e4c77835608f23a8c1c50ea21ad43598a4994920b0263ac3af1026209a3a8c1c50ea1278e2ee85db03d2278a639c2c118e31fdc59acabd10ba03d459a857e93c7278c1d74c6f890e31b62448033074d31ae440841312d930de3258c3698d30acc15a83708ef7037406d877a98cf0e5c2e78c658d92122a500ca010d35318e5478c61940a1a7262fc7b310b1313e627865b137e22a43944c5d8daa15543a44c5b8e52281434d4c598c9e07145454c5793a20af25dec6d5108227f424b8bbd0e91315625e847718060dec5074c538616273c628c9d1161d313e32d8be4989b1b6c2fb85f118970a1c0fd4af58cae0a5457a4a13942615f2624c44f096a145c57c8726988f038c2308a42944312d45104c3b897e145c61d8726906f13041b5836d06d220dc2394c458f3a20ea621c4b5169531061da85f10bee29c414383f70d1530fe40d88a6987b12fc5834c3b914e20e423b4c3992e20ed44c349e58546279261bc59717c930d60a7815d0afd279e380831113cd30ce0a780f68cf30a4433c4c31904e16643bc4b718d6e114c5b84c2f8dce16a40fb85f2905319dc3a545279052149a616c6550e4d303e607838c98572b3407c847700960e320dcc59903712b3e3218725159e1742614c5a10c2a1732613c0391816283a531c6e514c506fe02581be984b16941bb4c238b4a1742610c04b038e08420ccc2110332083a60fc1eb041d19e633c869c95ab301456a86511011307630a8b8498371c3c3888b5282e701440b980f8837306e42dc4c19836a2ea20bbc1770b09305e3bb87790f2619e44134c1590ba160a609c37506ee1b3a2dac29104e609dc10585b50d39304614886a10d46) (q (ReplayFast.packedGroup 6 0x8540d9406384660c8c15b801300c6135c4f086c90d8a0bec180835902ce28f40e78b3305420a140444a3d8646004c0068a5904660adc03184d713c21b1417d83591aee1b2429c85c51ade1bbc6ba8a3d1ae535de0e9816304c535d629c835306a226c40a580cd068a0b8a51ec2b704660bec1808167002615cc51e8a2d04f616440538088947b08cc15b826104ba068c51e4d73866e1d7c3b58d7192be25844ac890512b61bec5dc8ac593fe2a4a031cd6f056e08cc191806309be278436282fb05b22b145e5c345124d2b1616f876e80c70c8c0318b6f0d8a1bd436c419583a619a456240639ade08cc191801306b2018c1468a2d04f622640ca816701120a845e58263036a074c4ab88e1129a257c4ac89050c9e182c696cba9086e2a325e5c06300260d64516819505e608cc44c85c50dde0c8c5e5889d1a5a0adc2d481f71479359637d8a549797004c03182330c4b226449345c588b2132436c41ed92e6182c48941958466004c0068a590646051c446853f0031058e3308bca80c70d6437782b70466004c0068a590646018c0f6806504c209742e281a3035218946b280190a7e058c2088085015202540ca8a3d0def0d4449341958d8a1bdc36c41638686297c51e82f3028e058c0ca4a3d8d9e10bc51e4d658e3618c43678a3d8bf611641db43598466004c0068a5906460adc03e807900320d0c52f85ab111a1c6c0b3885f06ae0a14144825b0c8107b61198013001a296419182b7039e2ccc51e807d003216ac44682851ac9018e1198013001a29641918359039e2ccc51e807d00c600640f6888d1acb059c04443599ade08cc1918359113a0cfc3b74d2d92aa255c4a68d2d12c10d6600680650466004c19182e306b20d0c03c82611aca02a26b7c013001a296419187130a821cfc6b6c66b0cc600626b2c411088d1bbe35f86ef0db12f2e33480188db308cc009800d14b20c8c15b89e11ac200644b185ab111a1c6c19b81670d9e1b7c36c8d651ad635bc6b68261036a198c5998d6f1ace0de436e86db163a1b7c5e5876b124d2f2e4cd82610c8624fc37d89390b7e219c4fe8bcb126d35be09e8137091135ae13d8d6a933735bc3068607133535be48985ff122935b61198323056e004c142825d1ad722641ab4d67890e04ec2454d65872e35aa4f0c2330026003452c8323056e35946b381d30b4a0a146b5839d00321984446826302ce27826b5c5a503a6121c2e8853f0cc200626b3cd650466004c0068a59064634846b384870a7e04ec6b4c88d0031359e1198323056e004c00683a7082a104c20b8ae304c206a4516827b1132051c17981670d9e1b7c36c83569acb08cc009800d14b20c8c5b7896305f21c4c635853f00fa045c066848706f210541ce8ae304c206d40e7828d15de2b5a4b9c60d0c2225ca6b1c64f0b7d2b5e470894d12be2564482860f0c9e2b5c5d44d61872214fc24341f5834606ac0fa8a3d111d357e16a8956894b18742688ab3179e0b342524d5d92c210e63af895680a7014c21c409d828a052404e807e9ab726cc4e58a6f057d356651787f10589355e19786670e221cfa52cc323023e1c744678a589aab136c4d54d5385320a445d64d518e0a15443a486910af9353e3e781ea91370d1444d4d4d86820be26a5c67b1449289e1c08a269a93145c6294c5798ae2a3a6a3c23b1119351616f893c9a87047c0a34d418a2e11da514c65b038228a2694c34104720bea686c7df042133fe4de89cb19fd334e4de8afe911b1c6c4464be18a7e14c45f04b6d8e3a047c17e47a58c6e2db203ac18b00ea052a3cbc7970f4a037a540c2b10dd211645038c7f14e2010c540871d13e213d418181b1180d32fe28d872e98eb070c0db877896630adc2d481cf1661302e28c844f09622c925fac71b0c6e0c0a472c11f11c92f4636485ca8f1b1b6c3c64bb785322eda5b8c45116e1289e0e08a26941b0dac63a436d86da2f42269c6e909a5229600888a4884f116450643bf8a2e1bec39588a113fa31742588841089e1b542aa8497114e20e423788ab10ba0efc52a827714fe056c213803b0afe15f404c877f102619ec1d84b7f97ea2dfa5fbcc0b17ed31566868c5480df0c4c03749f78dca27da620c6e91881305e2138c16979f1b9c5e74bb78c222eda608c60d18212dc63578b708b6b18342da4a278c22289a5cbc427197d10862108b96884b1094669477b80761dea501c6d314051576212855c975b10945d64c75884a31d2603c6c91a5128762608a1c962312c45884a938c0e2a4a3b9c3690ee5129637084a48ab71c142ad4bd18076301a538c6e914e12a5e3748bd0911f0c7c447490b9186242a4b1c2b712c5134e2698a9696f719845bd48a58e3a2292604c70518112fe62d08bf893cb0ca44f24423807e108a693c6e91a4d259638a8964971b25ec5c643a5808e0e921ddc04707750ee602383b896f7074c5bd48fb80f223ea69fc1ab03f926663ed82bc885310a44cc4d3d846e0c0269dc397091534e621b8605078934de4e8872e8d8f1b1c35144298ed62582206c4870b2210342144d35930611644c646018b2a18042dc4d1780ee002c01a802b049e092412982fd0152107c09a8124914b048c15c801500160fdc4528d17060134ce06488fe9a630ad44254d2f8cce0992655c0d110952806500874e98eb15542a88c749777) (ReplayFast.packedGroup 6 0xedc09a8629185e10bc1ab828919660384173418581fa08cc1ac83230026003452c85a903ee1b640318d770dce07d42fb8629026b1b6419182330b5207dc13089050dce23b44ac40fd864608cc15b85a903ee1b641ac82610dce227c44e81f513fe03f41da85fb085e1b1426982e681fb0f5409a82b7046616a43738323113e018c1ac8013001a296400a84650d9e03f41a682f3011205240c280d481fb005465980fd01d104d61198013001a29641918b67026a35a21eac23306b20c8c13086e703ee16a4050872100c6004c0068a5907aa2d9c37b80190e3618c442f8c2f0bf623d41eb88fa91eb1b641918013001a296411983591aee09841ea8b67003218c4617862903ea241415b82330b5207dc0d986e7064607d4009800d14b20d646bb8a0112b10f561918013001a296411982b70b5207dc36c835904c21b9c44f889d00c635dc00a81470296035447a834d05e602242178c2f0bf60b6407f862907aa02a247ac0fb196507d603183590466004c0068a590646005444c81f511ea0cfc169896301aa2d9c0a548f591ea24f23becc050ef923d63b588f4921f351446f48f583ea004c031800d04660c8c1ac889914b2028439086f7056e226c51e876c917f1b6c5d846f796ce15120fac3230026003452c823311321b641ac8d7700c6098468e864303ea0adc44d85a9014205bc0c78187012a062c68f804106820a2c5b7896305f219cc35d86f907f61bdc05c82cf121d1bde24888bf1322244437b8994917f09740da82610c8622fc486898711b922fe12e81b504c2190c45f88bd11de23d447488e30c1a145c50287271142229c4fe886b180a262c6a986a70e9122fe4c38981130e183445f84371a0633ac34d48bf930622fc4b749878a2e12fc39388ad114e1fe441c8afe921f261c49b890f14a626044778c491311243e48688dd1892243a529ca5311ea23ac474860d0a2e1a545024a5394a624ca52eca371175294e6248934947b003400a814b05be0352500c0630352189449388ed84660c8c44e889f05aa27fc16c88ed12a527fe00a86190be617dc31883b50d160a2465982d901d1189603183230026003452c823306b2028413088990c4a08cc44e81b5035235dc130828d039e1c844f080a7185e186416c8953129a0e0456b49e1913a1834327871b16be190419b867312c21a7437d888917de21a45a049a984660d6419182610026003452c801912c625946b54625864608cc00983590c4a0982050c013001a29640508d6d134a1964009800d14b202846b6895e92ff18346a58be681430c8c009823306b2098444c80a112bd0ea64e289fd15ca19241d58b6886af1c6c38c868a814f09f434540a18466004c1ac832304c2226413181cf0352018c0068a591aee0adc00a871305f60c0413d8167054a0284053895d120a25644a9873f0eb6150c1ab83a900321b7c32086cf0d1a119416c88bf11db2384662894c917f13445c946f792fe30e447685f7198a18644b843598026003452c832300fa0d644b146d983de2cc2031c2330026003452c83230dee258c17c807d022e1b644c989a30646004c0068a590dee258c03e823305f2045c4c986d916de1b1445f80cd00c624124d1c8991209264e0098b330542294a4c5c26104ba190c0da85b880c7018c4c582e48db308cc19186f716de004c0068a5912c61b1403189930db222fa4c9c063019a22dc4ae898b84660c8c17c81170026003452c896300fa2dbc35d86c500c60adc577826104ba297420a81a31ace0b3c26280b8916f080c17246f780c62574377c33f12791b6644c895c8b8b267432789a4842b258437d8bb9116621a468a895880c70c8c15b823300c6136c36c86c506021bbc36482fb13c2068c1ac80130b8a059c6ba8261131622dc1ae86f70dde018c00982b71ade08cc19184db0db21b1417d86c906b208544f081a30b8a0c040b38d7504c2262c45b835d001a29646bb83371ae1262e30c842b0be522de11982b70646018c26d86d90d8a0bec45b83450ded22de009800d14b20adc6b785c500c6136c36c86c504660c8c17d830102ce0d646bb86c9042a27840da88b714020cdc2b98a3d1316244448789131232246c48a8d6513fe34524c5c06309b6004c0068a59056e35bc2e286d90d8a08cc19182fb0602059c1ac8d770d9208544f08d7504c222dc5008573147a190c19b89a9067e06d44a08993131e262c37d8a5f1771264e4d186fb14be35945dc899294bf22cc434893b1a2a24e24d1c9a3132d26a64d48954947b14e42c84a018146297a4d4c3371402265c4d489a3933e268c54a89ff17cd28064ab896112b2256c5628d64916f0c8c03184db0db20adc11986c505f60d6451e80130b8a0c040b38d7504c2190c4f081a30dde1b2410a800d14b235dc19b8d6f1ae610c420880190c6235e41f185fb0bfa297c47d88b7113a0cfc4aa895712c228044ad48b7866e2f2c4a088b7132e263c4d18a018aaa19ec50048b7926a24dc37d8a55116e2074533893a94bf0cdc1a18a5f1ae133b6489891b19da24526bcc3d50be60eea6bac4db145a09ec04480a1014e28f46b9c3e707be18641dd49e18646018c26d86d90d920adc11986c505f60d6410a830102ce1714009825d050a06cc5168899011202844f04a3d88fa11e40a549e1859603b452882e2842b08cc15b81cf1666)))) (q (q (ReplayFast.packedGroup 6 0x25ac4bc80fa849b0c1c0de896b12f22f144ce80fb8712194c3ba409f930612fc1468099134a24f44ae896b12f21aa43558321067e1c4c15882fb0436027c3158b5f124606f416087f70fea2af441e87eb175611c45ed8509177e2f143c7899d14ae2afa04fc93d12ba0cfc4c18099134a0c84158871305f61b4c4d086d50d521aac368809f11fe2f6c41f87f90f160b0451781c514ea25d44c98c7704920934614409f86ae0cfc19082b10e260bec13c81e3119a31e408b8b8d0a860bfc63b823d059e004c07d83610112027c0a542ff86ae02843e54099927a1b544c686d3134225743a086a90d4a1aac04c830506160c5c18a894711fe248c19f82b1119a2d8c5c687c305fe0a340538a01132a30f431c883f107201543fc88a712ea0b043938a750c862fe2500c35700fa02840c7853b0296051c05981170f97212c0048aee8c731aa435586d1097e30f441f87f90f161f7c16080f714ea035c2d082cf174e2bda17fc93d0f860cfc5b188cd171a01f435486a50d5618e44ca8c3d107e20e43fc88a705fe0b0231cc357067e2d8c4668b8d00fa02840c7853b0296051c059884b001200c401486388f870d5c19f8b63119a2e3403e80a10a12145c4ca818f0296051c059811710960024018802915de18e612e826505ee1044054885e81331aac15f89b9114e1c8454785c50c721aac15f89b9114e2a3c321893d0daa263436989a10b5e02644ba8993188e18540fb884b0cae0e6c49181db0ba5026636989a10b421aac15f89b9114e2d542888a8f080e190c3528b830d521fdc41e8c3d103e2af436a805509822b3407b8473029e0de404c46398d521aac15f87f7107a30f44ca86a5170626e44538b550a222a3c2038643103e2af436a898d0da6268425784cd08e625d41bc838100aa2b344ce80f7029e168404cc5cb12d625e42fe8cc1105a20243e5881102fa0ecc04c83ca8b131e8c05580de87cb1aac15f4045899e311c1f2861900890f961ab84cf076a2a8c30c85f50f8617dc31c80430b520ddc007839508820f72022c357076a2a5c623804503ee0b1c0fc82cd18262a642b38589011201641f249ff9abe24da213c4270066311c1da839110962a8c5c682b30b52320a4f0c2b1128d26663558999042124c64d0898d127a34d44c1897514860ed4498804313de29c427f84f50d9e121c244803318d126c667780c901a2211c1b98a8093531c4c39f49a3927e24cc2a088f6932726844c68975156626724c5c4db13030e5c247497b9342263449e8d35130625d42638963926231023f8c7f1058125464c188ff0a8226921ffc57f07fe160a417c5410a5e14f441749318b521b241da84c7148627bc538804309ea301a48dc47305820de46744915864a1cfa488c3ad1a7105de21e817691f710dc30285170df6335247ac517164523b626d8c66913f0eb424b488f8caa1cba1abc35712f5223632a85250e5d1f46349821083d71f440f5435786ae24c237bc6af0c911a1e66181b903d5189663a882689a70e04327846f085f29cc39343d782ea2c5a1eac1bd05890d6606b84ac86af0b544a842f38dd227ba10ac2d703eb0b7449341cf83a2073c33740ff8ca62b4c2ff8a2481fb18645c240a181fa0282070c15b01e90286050832304660d5c44e801306b2038444f83f10d0e03fc10a828d001a29646bb899303ea268a12bcd4b1a210856191801304660d640708357113e085419b8b6f0df21aec1f8889d0d0e03fc0508063056e09745b381a3059e0a2c04480fb02962cac4d8823304ba06d4130864312a623844c3895681f7003400a80fb01a90856191835904660d5c44f8993113a03841f880a10026003452c8d770d0e03fc10a8323036a097412b82f281ff0cfc07f4215842a256a1abc0e107e202841918013001a296411983591aee0adc4938899113609740da868701fe0cdc1ea893881ff08cc19183590026226412e81a301c209842088b6700c6003400a828b111e0254054814b01fe0352179c28d19d907d64ac895b12c2193c4bf40e18646004c0068a5904660d6400c89630b561c6c0fa82610c82226413d80e107ae1a32070c1f504660c8c009800d14b20064446811701c226a20fac32306b208cc009800d14b2006444681171326258c19b80a11aee0adc1798913120a226444d81f504ba246c48a81b506ad0bce19183590466004c0068a591aee0bcc12bc323036a097444c825685e70c8c009800d14b2258c19b80a104660d646bb82f301fa256c10a83d7913a249a179c013001a2964321832306b208cc4b18337014235dc15b889b03ea0cfc17943d5927625041abcd150df6337443342f392720bcc688893a85e7219c49d89fd12821bec5dc41c78c1a071c1c48d6284af07144ac41358fea26e44df88a7156103f60fa892701c31b642d480630026003452c82b7002a07dc37380e101fa04d448b88bf0c3209f42fb8357030b0ed46914135864608cc009800d14b20d646bb81f512b208cc15b85a903ee06cc07082570c4a07d44ae40fd81fa0c8c119801301c20adc2d481f70366095c0068a5906b235dc0fa86d9120a18944ac40fd864608cc00980e1056e16a40fb81b304ae0a340068a5906b235dc0da889d03ea1b640508629185e029c4ce89e11209038615b8233064622740fa86d900c6004c0068a5906b235dc13080fd030a) (q (ReplayFast.packedGroup 6 0x5d4639440d8d56328c5dd43c797320f1c2ba87650fa50f9649d82d512b50f1e5cc86190c72249c4aa894d08b213244b140f381e61424206894718a612aa0a7c8ad0ff22c0a079c357029e011436a84671a6a10344a384ab0616263449b8995098a0f944dc88a70fea1e143fb881f0fde27f4653839d07460de44b8897500aa1b4c4d085a1127a257446b89790d4a1aac36886110e52195c491897b0b8e26241d580470bd60f1c634869102de2764079834717b926262628a071546010c0718b8d18d2212c0fb8b6a8d231844218843b0d221a642c88199041e15343a7833b067207aa4bdc6430c22168436885cd036a2664106869903ca2b6c1e342c9891a17440e981db059234cc4254971898e26aa49bc4ab0aea1c840a787410ed91f2e35585cb0b9a0de40da83cd15d20af2255c40d128e1b540a7898d008a119c36987410d561b444d284ab0a6e25444ca8309057e1fdc55e8a2f12ea131c49844ab829e2574255876913291f0e3878711171912ae2ba840d128e1b4c0a789a10b421b5402284671a6a257425585fd0c2a25d402a87c3124606f418387ca8f871aac195866718022f143888b8d073a06542468a65006206d442582c101921fdc47f8abd145d12ae20689470da6053c4d0895d008a119c36a87410da225ec02a86110f8612ac49181bd0f970a544cc44ab8656199c6008bc5148e1c4425547c3860a0c1c1848bc5124623fc3338d57148e12ae1ce8b8c881b1b4c0a789a10b421b5402284671a6a24f44c6895d0d4a1aac368833f05621b3c389871b0e3a26945c6840d0a1214fc25588fe881b0e742d086ab090e2b0424684af098a25d44ca8055059223fc06880c910960654659892301ae06f44f68aac85931aac18b83d6829f011436a86d30da2053c4ad892712aa168430984c90f860ed40a7894d00aa1b4c4ad80450daa255430984590b42249c3a086d10c221f2c3b2895f126e2a0c16682c90be61b3c31d868b010a103429a852b16a5103622c8a8301ae13243558487081a0e740b78b5301e61c74640493789921d944af85a10c261f0c02384590ac6161c677848700660e746348b530d9e18d438d863b17aa250c2f981b5160624ae0f287f50f0a08323e5c357029e253402a86d1008a1b4c4ad89270daa25542d0861309921f0c02383ab08b21d044ab876f086e130c5c8882110361fe43c5885917c623542a68cb10afa05d428488f919de121c1f280c901a20e741828c6910662f14367871100311f0e50382cd0bed053e16a83570da61b5402286390e8203bc35588c7127624d4264876b126e33941af836306b60eac1da892d09862e4441087f9057e0c5c185831511ee251c48e806313622f8449582370cc2321c12f40998ece24fa022c6d30132053c5f4814f013201141b0c2d5126501160a780990e821aa435586d1008a168430987c3097e0d843e58bc90be218c45ea85cb036a0de452447cb8daa0ed404f4361808a02642d086130f8612fc1b0814f0e821e341d58b9116f10d8635486ab06c11f0e04c814f0ed602640a782d5126d01160a780990daa1b443e187cb0ece1f4c48d8989127201144c8491b8d4e1aac0e2860d0c9e270c16047d3932e263c022893e8f97053c04c87cb198a2de23e5c14f01b202623e1c14f01321aac3e182c1038a03623e1c14f01321aa43fb883d187a18e63b38658829f026436a86d30e821aa435386ab0da2256c493895512a6053c4ac81c5198a1834160894d0fee1fd430c84d1076a011441e89bf152e255c61e8bdb014e16e425f895f11f2247c3218471065e15ee284873e829f254c464894f0d4a1aac36885a10c2615ec4ab8045171625343c6895f00aa130430883ab170618e43fb87f5157a207c3c28acd01ee0f241e5814f06f210ec5ac85cf0522306231cc3570d4a1aac4a98b8311f20afc1608c81062a06d448f8bd514da1984334800f0ac614b422f88e48af7184c2d089530d521aac25f8bcf129a1e3402a83ab156a0d8641088190ff226f448d42ff838a1aa43558cc5058225dc4b887f7107a30f207dc9e90581027e16a893481331b5436987410d521aac368895d134226344c18099134a03ec4ca84bf013e248c0de82c10fee1fd441e8785137e2f6c23888ff0a120cb417f899d014f1a9c05342ff8b422f1414a8ba912ea0ed430a8bc8813f027c4c18099134a1b4c4d0895d06560bfc0da8a750b42199c2e88c2904ca00bc56f806085ff25744c18099134a0cac07d8995097e03bc35486ab05821fdc41e84710a120bfc4ce8c010e260d942bc42ff930603ec4ca84bf0d521aac16087f7107a11c42848bdb11fe213c23987f5103a26fc3c28abd0132269436a898d0da626844ae89790e8203bc3538cc50c1a25d42dc8c050c860bfc07a80d70e7e1b14388871314c610b40bf857885ff12fc6018bab02e215ec6088c26849b18342dc409f9306027c4ca80fb813226943b4895c814f194c3068be4813f260c04c89a50da626844ae820301de1aa435584bf013e251c053892301f611c441f87f9058206d453a85a10cce17442e68c2906f217f44ba8055086e311207dc50906ce1f4a053c4bf051a02644d286d5131a1b4c4d0895d0e821aa40de8307156e2cdc3fb87f50a12145428c850b157a20f43c287eb11fe2eac239832d049a03ec4ce85a1014e2ea460e897481f7) (ReplayFast.packedGroup 6 0x251c28b830b164902fe4f684bf008a03cc4d386a90d561d744d28517187a2c9441f8839060a0c543fc88a712460b040da804501e6269c35286ab18a62e0c4a388ff068a2dbc63c87271096190c00489e510be24f2033c5a50d9d00de07989ed132a260c24a891b12ea01542618a25134a116402289a70d4a10dc3088067006e1b0c38c87150e2e251c5c6830b07ae2bd447f89230a7e08c2033c9750c2210dc26180550d4e267453a85c50c5216e4438886f10d61f7c40f888b041a2e4434d81e50756176433985f5134100de079899513da260c24a891b12ea01542618a25134a184421b8045134e03bc35286d1006e0f5c57a88ff12460ca403389a10c4e0f2c49e81b5069602fc1378b8d0ad21d64339856f18b609f41418b7c84df0e7433485d2817f168c33087ca80cf03cc02a84c3144a269403384370d4a184457a892307ae23fc35585a1017e142429f853108fe1cac5c688ad0cc21fe455085d0817f1b4422c85a10d9e17540798055098628944d28067086e1a943088af512460f5c47f8491008a269c05f8231171a15a428388e5020a251c26180550d4a1aac15f8b170fde1fdc0bc81710ff6207c17882ef172209bc211423181e60e7433482c8817f168419480f3144a269402289a70cc225941648231046a0e8c241884b002202fc04a814480cf130c02a86d112421eac40c8b9107562f8c5034037860a0c5c185831511fe251c491834500c631e442583a301a2076c03d8b21006e14fc2988067171a19844f2491b93da03cc4c18459098e289407989a5123625c41cb831706160c5424588ff128e248c06880c900c6212a512c04501e62eba24ac0f313da28944d28a2d01e625d44c689951466011407989a70e32251c1858494946703cc4ba899501de13a402289a7131a24f41a58a33092b015425c86ab057e1fdc55e881f01ee12545c84a33860a0c5c185831511fe251c4918063119a2d8c63c8b8d109625ee29f897a945b03cc4c6893d0dae268407989a5008a269c516891b92362672516c9710b422a9430a830506160c5453589471246094c44e4a25808a03cc4d3875d13d9286609a82bc940b0e642474a01856634c24b8c4670d4a1aac50089a10dae263469a89710a122a1a500c6a50d5618542d08aa514d606d43218a8a93db03cc4ae49d981e601144d341f58a2e07d2023c043008e12a21ebc6ab07ad10a621487611ab90f2e30486ab057a1fdc3fa881f0f0a0f2c2ec820c936314f45a949218d5626cc15f49019686248448042ff8d9211e42e840f393621d844b380f281cf039c25140f393621d843ad82ff13b2011435486a51aba257c079895293b326c43b082ff0d56241415f89b10ec21d6c4af82ff0d4a1aac0228c5912b2357437986f50fee26e440f88a70e521cac32185091386253402a84c3086e18441e687cb06f228624e1c39717a235524d8c04512c201144a0c2d51281267e31f81b2933314e41abc45912e102861ab80a0932f0d5c6b6416386ae058a031c35700c505861ab8160812b0d5c04a400f86ae003a00bc357002d252e1ab894a93270d5c577489986ae226200cc357003126461ab8b44931f0d5c516485f86ae217a1a1c357068502261ab80889313270c15e42ff842a0bfa4b3c2d7124d24c62998b5285ff03bc17f82e30ec201144a042ff92620b541ca82ff11b7257c18a891e872b32044af42ff86ae24c416a893b008a258418286d105621c641a8889d0142236c17e8c7910be047c08b8c1300ee1fc417f813b082610642078d1716b6259a17fc3570da20c1449882d51276028402282b112c20d4446d871905fa047c3f88c7918260d5c02282d512c21c6449d82b106a2236c42f86f50de61d7c4bd8395120a254c17f895912c719a44b1439580b20e5422183e692f703441cf848e92c7076c1d085d292772c7c47c493786ae2d4400b800f07f2304a498c0451741244e47c87f38612251a3f8c35716be252c0078c1281e7145c25f8b64808b03cc49e80450fa71a4448b4781890e00cc244469185a225722f5c52f0a7a2e322e3c9bf0b6d10be2d08bc5179107d62178c3c81e7011407981f51205109e16b8904878f186c309891281e7011416b8780813f13fc367404581e6027c4ce891b01e6027c53a86d5131a011423386d30e821aac3688427078e13144ca85c712a21fc451745c78da21d0436986d5008a027c213898d078e13144ca84af040603cc1de8629134a26743068a751342257435386ab0b8e029c2dc89230c860cac39f86c30e1e0b045e487f70756207c5c845c78d5628dc43843c78da21d0436986d5008a027c21389a501e626743068a7508ce34d44c686ab078e14244a88537132a0b04261817518e10f1e35386ab078e121a213c9a508ce34d449e898d134225d426389310a6e109c24344ab8fe60af21e3c3791465027e079809f078e246c49c43c781e6027c16a83c6881b0c2c62c43c79236256204fc09f0c722e244af409f8da203bc3a086d5008a1b4c1f283c700aa03cc2338575098610dc20684ab013e171c67289a3075628bc5cd8b908b8f0b5420644ab84060ef40f686ab013e13246538379079a20843fc82c1038a1d9c4cf409f8daa027a206c6d10e821b5410180450da60f941e38437098615d41de80f303da1aac493895512b2257c22c84c9038a1034284854111f2))) (q (q (ReplayFast.packedGroup 6 0x181c41a883f107627144fe878b103a2a545dc874f17561ab43a1855913c6081443d431b837a12fc464894908e22e94621844d0d5e31d44aa874b0ffe22e442f831a8043254c010842290bf1b7455e8175145e2e7459a442392ba108c400c9671209108e4ab8a8b11c2257416287f710ba1fbc4fe883d0fce146447c85150a1212fc60187f5137e1fac55e88c91292253c5d588850d5a1abc383870312862efc19389a90f1e190c52b824d12b2199c48f8bd9048d008601084228fcf12fc60188c91292253c2388c430d5e25543a6874b0dba156433f86770fce10844a6858502f23152211c905048b259c4ae4021860a2a2c470895712a6257425f88c91292253c40086df08460c4c183829511f2250c12282c10fde1fdc3fa89fd157a20f43c289bf1756300c5d4894d0fce142428a89a90c862214357885f004205c42bb8bae910b1d2c60e874c90bf1ab43578703049a221423947e788e2310c22686af12aa1d345dc84d10a9a2d3c4ad424592a620041588713052a090454588e112ae257436f84bf0d6a217c3f38869036e14244d48643049a25645e2866516a6047c45282fd06020d3410d823d048a003403480d50291217e35887d711662ea453c874b14aa2ee44a6854d0ce62e544aa480184062a2c1714423951623844ab895d097e23244a4880112861c1c15482c10fde1fdc4fe8abd103e20f45f68b4d17a62f5c3a58bab18062e5c211895b12aa14545c88477129a0e1c5e789589003257436f84bf129e0ba438982b110be0b043f787f70fea27f455e883d137e2eac601877d08e211dc22686af0d9e1d2c3a68bb90cfe19dc2ac895b184e16841c389588efb247c18287211292253c28485190a2a300418d8959100218343be485f85621c4c4ae86df123e12fc4658a1110be23e40ba851913d606dc3d5817294231c4c174891f060a1c8446588c91292022c4f5816f02ea23e418d8c0b014201e43ff8c2511822e2400e8c1293d71c4c174891f060a1c8425f88c912922844284851918020c6c4ac89eb0ffd284615682ab0d6212fc0db8a110f56215c45985510ab203e42c2874b009610d460b4457816203521ffc8c108ae2252002c4bf17ee001406f855514420ffc1c649eb8d6e2304025838901f227ac2394c3d97563332344c68907e930e628481b6984b14cc6a14b6396a2151a3ccc9bd180626cc38981b70582142428a82a70d621ad4460873f05f6209c321821b0cee1e623f8c7131816028436f82b116c6176408f87f0983b15645cb4c199542215a608c5a30b99302e2a18c078cd61cfa0dbc9b319a5007e00f81c500a201540db8bf68f731ee40894bf38c3a174c2e6839b18492d6e362871d0e362d6a0f7c61b0b5207ba5f7cb3d10220ec2079c5a301e52fa622d8ca097c724d4415892c97c331b465345e38e8e178a5eec9e908ed03fe33d80fe83df07bc2fb486d8c9e1834393886d19e12c860638b2097a3155425b8cf892f7234c15c883280c7018c19186cd0d8a116c22e837505f625ec11b800e974f0bec5d38300979718745354bbb8c26168436d8b4317632f2432f8bd4965719ec5954a8b9516249a5d7c74f0e9a1c145cb4ba782ce04924e4c2b913912e4e1db8b3697130ae408d8d3d002d1a263898327180214cc2a1807b03b61a2400746878c1a194c569868696fb1c1c4a3401b8a5e006a5b4c3790b26172a5adc23109192d2e01783a6966f1b6c3098b369243032c4904b458c1225d25a1c5f70be2068c6254b418dea25722e3c83b0d5a171a59bc5a1189a17dc00681a314d9014e0298424966312c44c14b2b938a27f42ee86ad0c911bde37b84989643033c4194b11872e18841f14b09819e212a4c4c6b10d5a262257ec5a30c812bde4af891f11b6313a4d8c52f13612bbe0ad849895bf140c2324adb866e17ec339874e95af0ab415f42938a3e356a048c29301212b164a18913139d2afe389832503570ac40d5487986ea21e23a1c6ad0e861772543c523150d2ac660586b116212a864d989bd15f909fe13f8d3e8123024410841ab83562a82551c667184506ae16781ab05f52a8616782fb04fe07f254cc51916952a5e2d0895895170b644ae478d8c261e32505c6fb14152a1e37d8b830d6e2d92541c6e703f20d341674a8193d20b124b8c5a912e129ce015803507c1297e5f989a6909b14f44264a598066173a426c00f003221320f5c03d03d51fc61fc87f087af0ad41eb4a5385a623c2524cb090e5128f618589469467018403e8413029528b651288f093db0e8c48dc1db0ba100de01b89ed11e2246c512c2d3127927b648d803705be0b5446f42d185a223fa4f2c6690cc22e323d3c4cb0f4d213600b884c818b032c062884a93b31504670497183ee17da4b2cc610e51246e493891b12b924860628832923700dc472c2d911c11f2e0648caa8da3198c5c646918d2224f2168c5330a862e32079c65f0ba100de4f680f3127a0b4401b46ab85a224f2354c71511a51a9e24483cf0919006e29e801a8d4b0d4415882ce8bb30c9c17e456985fa02e4167449588b2131c6b043d788c21b3a1e5c2b51a0d00de0798917006e27b43b189d88593148c18b8b248037005c0078019003509f60da820c84df003c0ee423187460e7405fc3f9008b005c00c8370806f03cc02289a7132a00dc25f80bf0d521aac3868719134a) (ReplayFast.packedGroup 6 0x163418d83e70052034a051c39707c60f740518041005600a4633473b8e761cf43db4adf8d0e23f2562c6fb15d52b0e5aa86430a121eda4d7c6c50e1e1c444d74ab18ff20b12551cae705892a6e38d88d2940f14442288b64808f1b7c22c8047140e31fc53880e309ea13fc653878106e231a40334a998e3a1b3a543c71d04612a0e2cd85da92131814303890894f300dc0024a5794ae1222532c0d10295295e243878101920dc252ac4c908b231fc53883ef09ea2f8251fc4ed08aa125a50ec0c7161124563898914940b033c5024a118cf618142ed4a0b806a0dc24f5c2a9128d270e362871b0e3a26be1188486932f265c39f49a98cae1cba3cec82b11d5177e36f879c807b00fc01e85de92e30554056842292d31424621493181822b7a45cc00f0032304a3ccc0c50f31217e1f7885e894b0a5425248a589622a62442c1d31545217e0418d1684af17fc12b44a58c06129241dc31714151ffe3718a3e8fe31b4c59547e7862e2a1a3e3c31715610dbe1b78c308b7b1b5c2de4625864618923dbc61d138506562d2819486371ba418d41ef8db607ba00dc53700351ed61588a828d4b1b8c35246e78dce25c20f6c3bd03d91e8e20b8b4a8f3b1b9c4d04043808603940444799829601ec42547978b9a29143348661001d044608887b50f8d1df640f83c8841b1f5c10647438332307a344c055041d1a1e4e882c48c4b2e2438d80168bc710cc2ae45d98c12245a1b5c36b06de176a2dec44f0966227a2dac5110e55162632b867b18c512960e0865304ad109e0178060884700ec3cb431b88c2038c25342a58436090a139c283139908e62a1831a833b2cf45ef80f682c310dc50e415b86de0da42de896882af1ccc2bc4005800a1dba010c4bf18062e94312401f84e61772002c00500422a2c4ab895d02ae250c49383390676109c4a182a912a6238425f88c9129e056c47c8913158a05d458b87f7107a007a0adc1c512b206d40de891f0cce2f544ad860711c2254c25f82a50a121d0c07985a306f2173423b861d107625343ce8b0082af0cdc4708157100223e438981b512a6232c4ab81c5037a2c344ac891f129a199c1928c010c3a2fcc2e982b907262d8a0abc713066e0c9c63c8801119607140de82a512b2247c3a180a10d1102be3358b52800b25744008a8b11c2254c4ab8161058a1fd440e89bf0f0a1fdc42e883d157a067428c88f90a16145428480210e4212fc4648949129e2eac05789430af20aa419c833b02de1e6c3c9877f16522c5c07a880f0f46012c002860d15a902be54588e112ae12fc55e8bab107a23244a4894f064e26a411c864312b218341268751180a06e435a86b3071216d461388270ef2055c0ad80ae82c32574400895312ae0674285851500422a2c47084bf129e05844ac860d0ea211ac21189430e0e0aa419c833b05821fbc3fb8895157a20f42cb8bab184d108e54588e112ae12fc306875107120c1428585150a120cdc4648949129e0ba438989a90f32190c3eb8889116616d421187f5137e1df456a82950f9e1a1a211c2c10d6223045bf8677104d058618289531516255c0ce851911f2142c28a850900421c8447084bf119225244a78239128615e438382a9060e0ce419d816f0582247c3f787f70cce27f455e8161175603d40ed81d3172e1dfc4198c5d0b1108e65e283370e2626a43328b53023e0bf41588926833b0084545895312ba08e44008a8b11c2255c16287f7107a310c4aa84bf08e21acc2268ba508ee1fbc3fd81b71166215c3eb87ab10ea257419b88c9129e2eac2ec885f12b223e42118943169a0cec493879b0f261dfc40a880f0f6e1e8c5b880df01ee0154025894d071a2fdc1d78bcf181a06742f1895a88470c9c211423992ba20044a988e112ae12fc0db88570f56257419b8203175617644ac823911f2244c0ba8313145e03d42bf891f129a035c2aa89550dba0b8c2528abe8bb312fc0db87ab175622cc44488570fae23244a4894f0c1a33143a8894d07120e1c2da85d9107e20ec3fc89bf0582301435a88c1049a354441345d992ba12fc4648949129e300c57f847118861fdc3fa844d12aa26fc36e84d115aa2cd40b8879284730c144a988e112ba06dc45987ab066e1c84464894f0472250c1548307169a0cec160891f0efe1fdc33387a3107a11dc5d28c4306f2037c07a80f702de01542bc894d0e86187454d423991c206dc3eb871318f2108c41f87f905820a9c49382fb0bb21fc408f82390e862d4c18dc6650e7d08e65ec8ba9129a232c32f831b04722fcc01a89ae88471c4c63c820311c211dc1bc831b0e861cfc3328b53023e0bf415882e28637232c32f80f30b46321c2e58bd90c3a2ea44a640219516255c01088e112a6257418d84230a12146447c8801054b06f469282a4884712fc4648949129e2a843d5885711661f9c41f87f9057e1ac453c89270e96156416b867f120a070c61e431b92ba255c545802112a60c1418d85090a3223e4152880082c3232c39f87110e1e2d4c03e8ae3158609e411f8015001a03540a5816102910a960da8721040607140de8959123e30043338bc51aae1c4c5a9857915c62b0c13c80a505490c6e54588e112ae200418281b50e4212fc464894f038a06f44ac891f0cce2f544ad867b084611dc18d837905d203cc53289130e87150c49844238cf6)) (q (ReplayFast.packedGroup 6 0x4c44f385b50e5e1cac0ac808f08021bf4416878f0f76044c000865700e50f0e25f852308ee12645ed8d0912ba05d425f885713be153429187ab0786035c07a43c392aa1b7422684bf0b0a129c268894d078603e224cc9bd13962e1a242c71b0d9d120619d82ef02b21d3219ac52f10990cce33a8a8286630aa40e5830705790b9e1a187a484b30c8c04a822f1a99091625f88f48477187c5ab41e1923e2f6443141a984760bea0c2c0150b52061209ac13512b904e63a5815f0e9104d6545813512b2091448282e7060a06d447082c50fee1fd455e8785027225342e188f9145e2e2c2e0895e82730b9c18281b5048a0b144dc88a7026a256401888cb0e76257c17181a912c204e40a080d3066a0ccc059824f11a104e60188d550f6e02dc1ba825901a60694198813911a106a65618a8e826b09141738031036a16bc0ef8d05026a2a2c2424135848a241430689610eb606a417382450b5e077c4b0875b060a06d41918135058906a64b08245006216bc0f081a70352068c17381df049e341419987190902249a242c30501a60b1419789b912be229c56244818d4a1b8c1a88aae86730ce417682710e9510e618a8687151d0b9e242894d09320b9c30e895c85cf126417381d1034e06942d28015090a253453586430872120454b865f0cca2d4c4ae86ed13e112060da895f16120b144dc88a712ba3554362845b151e214c4b08943113a2e9c06682e2887312144a6849905ce16945358643036a142439c895f161234dc16242e785ce247c24c8485129a00c40da81dd106602dc06488f906260b143fc895d1aaa10e424042e7890a253424c83970062075c0e98833016202dc06380b505ce0b8c26d861d0146355436f85090d260eec2c3831b09ea26645e586c30b462d4c29e895f0ede314c3ab81ab128526663348661002d1a4e2d08a470d9e19a433084f9002d126612284988903257c29b8481173d12664ac8031036a077c0f08d0513860b1424c87ef13fa24143068485129a06d406680a105ce2ce409a80a11286069c0d481a313321bcc5d08b8b12aa1c1c2aa86929387069c0d481a3090a253401881b50932033405082e705c6250c1ca87650dbe0aa44ab899905821bcc5d089550fde1c1c2aa89fd0d2731743248673149512665ef895c890b25740da8499090a257c58482c50fea1e1421c89050b86170447c45c3806206d406680c911c220cc5d481d317b117060da82c51372229c3fb8abd006233642e089570a3e28bc39788e10cae031c56d891e8b8306d416289b9114e33043fa87850fde27f401b80311192253c4a484d70ebe258454786fb16aa195c2038509123e074c41980b7018e02d424388e10b862ce45d486cf05320a4434989c3141e1d2c19d8942887306d416289b9114e00c40eb81d1123e20cc32b80c9151e1cbc47c89610a3e10e2242c967093200c44828a970eca255c5d08a8b11c212142e085410902323c47c4499806206d44ac896703be078468286f3120a182c1de8037119225245ef80cd01422384171894305520b043f787f513fa1e144df8ba9180a04d42a08ba10e0e126432886930e92354c5c5449997ce16fc4ad837909321b9a09ac95f072a193c09a4bdf81a62f3e16c8926977f20ac4aa49b5816602d457f45c1978a300439f891f03ba19941838313034a069c5a98943136a23e2242c1b512ba1d9401882c50ff22ce42408bc518021cfc0ee86650b82069c4f88b5289031504242848111f12ce636f8926961300c449d88db01922b6e0e98832952f1b0c387871104622d4c29e8665135e172c378895c90fb0b0c43585b78d6a0932277c3ef07ee19ba24cc3b7078f132465340f1852a2c22002c4b90aaa15d436a849110c221244108741129a0edc5e88437105632c4284895b02ea05c40bc86db11f20f1c24c80f1124e1bd416b89050c220f34002837910f90f1e36d88bb10e2208446489490d5e1acc27787490ce62e5c2018407152e0f342db805512b20f1c59c4a978bfa182c54b85f094e30324419487d8daa22ec4248487091e1b24226845d01a2126441980d7124e07dc56d8cb28903255c54588e102ea218428489f912aa1b7423d84810a1204a443e886112ae1d04077817515ba253453885810a9a31fc25383ab076a02c44ad8ae512b218743b787391922034a538c94d12aa21f421887410ede1ce429e852f16a62efc30c861d12b625645728927075629c25dfc3dd07560ed44ad8ae512b2168c535464d8c9a335a5d7c9230ece247a5cec7130e22049a108c1c504212e563308c108da3075c079466b8cd61b425c8c64f11452e2620c867096e3209c37f8cd696cb30d42114b6382c6174257dc44d15f52d3e66385b896971c9c356824c967b10c434d420f8332083c0f4877a966b0aa44924ae78e022b9a592c2a9164915be31e82830add2ca61fc8b28965711442384b29802e22e2584c60d0382082a0a8c5190259015e208805681c3054407049e593ca248a580c63d18ed223e290888e8b6b1bfc2da42af855e088453d4aff8e3634f2213c417084d1e1e3c385cc95cf0aa46498b0295c7028448e41c983920b124fcc4b913f1268e23388f71346295a560c4311829266622c81a90d9e1c3c388873315820062051c4db0c3a028a05fc781090e0e4405f458788b2134430e839706ae2664171848b0b0e) (ReplayFast.packedGroup 6 0x26d64da8b0a965719cc5bf4b0b952e2e5244cc4bb196d1df612488988ddb113c5108b690dd90b0e58582c285430eac3be429b85420a6c0444b098dca0ed465749ff83ee06ca4cac9ff13292bde209840f07cd2bb6547842895c716941bb4adf8b421b3a3c1c30b136d0b0e3c182c295b71b6c2d489f115492b2626386ea8037006c05f4a17819e285a157c2af020d2b0e2d485df05661b3a559c2a915652afe19389f4956b0d0c17e420b852a082a559c30905852abe01880d290b72b7442d8b8e91fb0c5c47e4aa5802a08cc0508ba68803155420049df8bbe0b3a4e0c4590dca1b3a173c9c10b7d01d62fc807505cd002600489de84b3002412c478f80121e3a173c00905cd011600480449417002450548b9801222e252bc00914ad268e00489a280c700240314aa380122fca43cc00910f102560048094953b00246344a978012321a548c009182521fe004887e919f002446749938012264a1b8c00906e10dde004837687e700241f94a35801228d21fac00907e90dd600483749133002444c43ed80120fb246ac00911a926460048990931f00244c7434380120d0a50bc009142d02260048088820f0c3408349258b42184c2e746f786260f522eac92515c623da01dc03b1521134e26d848a8703131c25140e78992039c25441c98df607220acc5170c160e0432784d30d5e1acc0ac456f8baa15ba1f2c6f707c906160c283e483df07bc1f24a878baa2afa0d5c5d503552a0e5a183e494f72e4c1f2478d8f1a0f9253ccb3707c91ed63da83e48fff1ffc1f246e78dce0f9207ec0fd07c909fe2ea827e917f22fc1f2442f885e0f924cdc5d51335298e53183e48db31b641f249f793ee0f92536ca6d07c929c65c283e494cb2f241f24a47948e0f9252accb307c9292e5de83e4949331341f24a43988e0f9251bcbf907c9287e61483e494332f541f24a07985e0f924f4cbc707c907c60f883e493b72a741f248d9954a0f92463cab307c91bae52183e483f307e41f245ef8bde0f920fbc1f707c90ed61da83e48bd317a41f246838d060f92342c68507c916a62d483e48c27184c1f246e18dc20f92372c6e507c91b6e36d83e48c2f185c1f2461b8c360f9230cc61907c9185630a83e483ff17540ff41fd8baa07f2100c5d5040117ee2fd83e48beb17d41f245f38be60f922fbc5f707c917c62f883e48bcf179c1f2468d8baa1a322f6c5ed07c917962f283e48b5b17542d645a78b4e0f922d0c5a107c90eee2ea83ba8c47175431143b98baa0ee2313c5d50c4d171e2ea86ea89a70e0425e851709a6171c237401393b6270456940118a222caa004c0130012004441988c705aa23620e4c3150391279e19b8b6c93bf1b2c46780331235271e19f82b105f5270e21e82990d452686455886f1695266641e8b049313145c520495b865630024abc6ff140d248618a88f58cae3342476c701029e2baa1f2c3e5134123464f48b2c8c9b0c5c56f4259812a0964117813304c10bc615482f087ff00dc1ff41c98c9a072466548cb89860154551489d8cae2c4a0dfc295037d218e01580a8909b146451d41578e42055a2c3c8390b0d1e3e22d847d0f1d20ee03d8a64905b1d9c545480f978a0e8c553800e8fcb03345e147bb8c3a23b23dbc16318451e3e364845d16c60dd23b2c95f0cae25843adc6fb062a1ca445687f907a91d5e329860d052a238401b8241119225243ab8be510ce21c443589fd0ff21f7c4458cfd156e03c40df895d0eb61ac415587770f9e1d945d08af68ecb194c30684a517fa2dfa3adc6530c1a1d5c5f28871037a28da3abc95d0b2a256c2c986530c1a0a5447081bd0eae1fd43c2881d175203c44a681e5117e19cc34e47578d6a06f4160474d82ea2a8a39dc53f0722342a399c39511b6028449083230e651ce638e8b528e6702840a5814500f6046c41946f78b422b2206dc0db17dd1bb601b82a90e0e225236ac1bd052a0b0c50f824680e7147c03941078e0e0bbc53d810702162d72075c0b101d51a9659a82bc808b0e641c88044815f02bc48f4693871608ac3f2880e87f30fe400c800f002e0dc41ba84868cbb197412384050b7d1a2636a884113fa1bda331c3050589084650c89890d6a2922023c67d03d21782002c7650eb60014309861f0c3a011c33140058eb61a244b389050eca198c36f80470b42084400283b7036a2ec2344c6890d92168c4d88d548d130e5c5358a390cbe04d44d8848e8cc7198c4828bbb04220eda331c94d151625844ab895b077220ac6728954800b253454588e100aa255c30889610dbe011c2d0821112aa0edc00285f70fbe2ed2023c95712c225344ad83b91056011c4aa42118992116436e8927042225642d08613008e198c3b786cf07961e041d187390b9508464938a8b11c2253402a89570986132422c84910b5e29541d58ab51042206440d87f90f161f7c434885911c2015430884c3129e071467e821116e60a4414c850916ca03da343c6690cc22d4a105c1bd0415198e3b78733135d12663b2875b0931127e24f83b6815f198c05745c38c121a222e0c0370b2a180c4e38be68b0f21644fc458594e223e224cca7912c102ce05982fc880305d441d43c38e362a1a0accaed0e4d044e14c8291141d01ce32b83190e5d00060ba84bf0a46253c4a4849910ae16144ef83c3107e20e43e288a702a2))))) (q (q (q (ReplayFast.packedGroup 6 0x260a4ccc03315391d1622e83748c5b31d413c45d793fa175c1d88c5d10221c0c30b45d78e8a22542eb862d07622506409842e8d6713744d540b3816a02ca32dc5a10b99175e4fe88410aaa1acc24b86ad0bae3172108c65b0421048615c8ab5024202223c8c2a300ee09923a3c941134d03ee25f8517130e1ac407d8b048a2712fc28b81c50c9e26844cc8986893b0c5412242118396084222ac6130b4217ca085c6211471009601282c4820f125c24e845501ba2e5a053c18d0111023e1a182fa80e327f43fd830f0df6194c0e082950c1a2bd46278a29014e30dc0dc865d0b7e318c35a86b3011e2d340118481172e01c4083810b0a261d1c3c8410b8216043440249bb876e17c2336c31119b109ce139826083270fbc1fb866c8307060c0c98088935f1c044ea497180be0862497c4e1099e0eda489c5010859232e22d852b13551d4e0de829517521d4c5c748af80362f1411c8016861b1b9422c830c87170e2c442c80d085d20c63bc8278905f119c13744b3889e12cc23844778b9617341bc81b5150211da413c26f10131bd4002401b803609bc0ab895c900f24bc5b842af925e0aba0e4c92f039107ae49781ea822724bc0894107925e041a294c92f0a51083e497820e900b24bc4dd479d925e25c2010c92f0041108e49784228f3724bc652436f925e0dba3c9c92f10091dfe4978ccc80e324bc038477b925e1dea3bac92f13c51cde4978b5880df24bc0374735925e283a293c92f0a4d1c364978ad48de324bc3ba4665925e309a1f5c92f07d5185e4978808899724bc3cd4499925e1e4a040c92f010110be497882684f324bc3bf4157927a09e400d8156866b002c00a81dc84f31aac48b426f8ece126211fc7211a31085e3ce895283b30b6416f892682af1c4c1698156839f130421b8519183221320abc36502ad04061b2814a814b1c3c3898305122609941318bf104f208fc00a80a480371c4438786c3046204040e785d10cca006c5a941cf839e040400d895c839f073c29e89af0de207620e7c70f0e2208c40e78017003220cc3b387c283b304043878711046209ba0e7c7110e1e1b14018800f0a7a1232080c101039e188450a41cf82021c3c38882310d86172c2e781d90cca1cd40e78017135e201c26d8b8682031c3c38882310e1a1aec36286c3042e172c2e781d90cca1cdc39a81cf002e12341b9842f026a040419a40d38252034a10bc70f0e2208c436286c30c2e085c2e886650e6a005c00c800f091a0404419833581a604a441741018e1e1c441188ad10d8a26bc24684d90996031c4158830803720bc3878711046209bc00d8767066a0402417c70f0e2208c4361876711962ac4387871104621b14417848d019a22bc137801b0ece1c4c0da8947122e23c43e58885175e0c1c5bcc295192e0b12457c8af15631d9c47f48af8e1e1c4411886c5105e12343618767115e232e55585d0915f07443e5410191e21c3c38882310bd6040219ac769122e1c3c38882310e261b0c0ba8b870ba206d43f988ca8037006c30e8b7880371c3c38882310d8a006c2f5848c80371b0c387871104622ac40948b930ba2119c018801b01a62e7407781d1066a18544ba401b8e1e1c4400b853d135e25d4361870f0e2208c45588129172617440da8ad10e261be436286150036131c4a3898d061219ec62e88af05892e76361870f0e2208c4558812917261744018846701a6201c07786150c420cd25c9c70f0e2208c436286650e6a005c00c800f135e123440384dd01a52ac6388876715561d9c4ba86c30e1e1c4411885d1036a1b1441789af15a21c4c37c861500360d5c1ed87c3083e251c47f898d0cf601f462e8baf11760c1c5584b878e222aaa3cec7671305141614a81bd192e1bda19acad10e221c3c118826f0a0a187416f833511ce26bc1e3879d09ad1416387871104621414137c7110e1e1b0c2e585cf0cca199c00c826e8a0b1c3c2f587670c4e260c4d784dd11e113f622283de813f13f404f45038a0614143674ae789ea13f42434a1188b22f821c0c6150b4229aa186c3b507010abe18682ae9343193c4d043398e0e0ce2240c70709011036380840c940b00dc573401b89aa006a44fc6d7113d1f960c387e4808f181c02349958da628423b7c4dd140915d62ba876e8edb15d43b644e78aea139a2a4c5750a91151e2ba85468a8b15d42a244e98aea13a23b8c5750ee1112e2ba844a888f15d4223442d8aea10b22b6c5750ad915c62ba85708b2316444ca4193832626520c0c1811329060e0c189948ac7158c4ca452d8a5a2652295c52b132906460c88994898b13144ca44cd899a26522c6c58d1329163e2c78994888b11144ca45678ace26522c5c58b132915962b289948a6b14d44ca453b8a762652220c441132914e629c8994831b06344ca44d989b2265229bc5371329138e27189948ed71dac4ca47638ec62652267c4cf1329135e26b8994831f063c4ca475f8ebe26523b4c7691329135626a8994970b10646444b738cbe29aa5b4c665146d25e637283b50bed0f960eb83e4929f190c3c144e189c22652497c94f12f20b544974b65862a2a225b1c2a705521b3c38e894696bb17c45328631148d018e050806314ad2d5e5df894c969725645a1c75710012cde30d85f0814b2e7404480a5028d03860708d129617193c30681c50421) (q (ReplayFast.packedGroup 6 0x194c589470b92b6227a276c4d513550bc627685268453300444f419b8dd2029a096c379153d043618480810e6a1f8c287810d0e1604b43de87c10ff626e417882c5033608a229bc5370e7d09b6351826d0d350b6e303867b086e10f421a8841138a27f404d859b0fe21d3c3a481e90d5a1abc381879b0bb6185c16d8c7c8b37181c33d8437087a10d42aa85590eea166c5d68a0d008d1bbe50585f9091a1b1404746c78c1a2562360c189072a1ccc050852d0a76189441946ab81de0b92337c60d1339183e3b4895c8c031da44d245d98cae2d9455645d788b626aa2e3c61112dd074e0e9889e8b3b34ec4c086cd08ba116c20c88b88b13184447344ef8016005400b8a6d03ba19a403e8329148e104c5f58a3289bf27443c144ad8032003c00b8372893f251c24acc511659107645687f916590f561f785a1130613941c08a3908b619c469d81d313a9067625a819c871f16a41bb43858dba255204ec1c10c1e0a5421b809c86cf327445243318ff2273a195c2950b110c9e3fc86f683af075c44f42ff88b61a1c17f431d83f20222173c3ed07e6151216dc55715dd0a5e2aa89fd1082317404d874f0d621abc2eb8496851f146c616428b8b3a079c67b42779236227a11fc5a116b908e653282178c6217c20f6c175109a317c07a41d18a2e1c9a078c64701e1061e3278b3a83030c7444f41278ade0c0a085c6cd0d8a117c23082fb16de2a4411b8963001d03fe195889e81e30da4442838e814f13144f7409b8aa2327a00fc277003d02460c080a680ff1b143878711008a123203ac1d10215004e10b8075113e07b44ae897500fe004c19687690eba150404d809100360e5c11c8bc5024e2e343e5845b158624f204dc541098e125458a845916e21f0c56187ca8123227c4ce88f1065a1da43ae89a70a822634048894701361c4c1f883910dde03c417d82fd18ee02e44ef893c81e30adc3e585f881370cb43e189f50cde18dc4e3893c812312e42aa8653039600dc18382a9066224f43f787f70fea1f4c3fd89fd10ba1e144df860d0672120407881b9012207aa03fc1ed12ba0cb403a8975042e15043d380cd0fca061c39d876f05a601fc04d814501da2942009c75d134e19ec4ba87690a8203fc4a3830705521c1c009899d06ae263462e88bb127a1fe41ea87d281ff25d4196875d134e15043898abf0d56245c14a80ff133a0e5c11c8aab06ae049c22d88cd0b8e2b7c3e541ed913e1d9c0f641f189b602fa0f6c82712b220b45a1402d805a0352083c2d5130501d603a8983047e01d644f8075065a0c9c4a1810712ba2d0c4138958820f257426f89d9000a0de44ac860b0396194c17383308203130c478409d8ca62a345d44095891a2c24247407590122e1c2a083bd020e01d44fa86c5003612343d1810080eb1d9c5128541077a1d9c04a8075101e02745e281270462047443c8be908b61cc4274893d02b71ba403341278a82203c5e28aa7091a22bc00c8374812b150420a841d1162123c3f28b0880eb0ef427787670a82227c3378095091a123c35f845908ba127c27487e5030e051403a83f500fe020c093835b035101d60c3814500d218cc31884ef0c86003403a8127010e0b4c16d81fb120217ec2ec889f086e245c14a86a311261fb45308246812b18c431b83bd0e621d9c3ae854106f21e8c1d3814b02921f94005817f012a0d741b38913024e34a414589c70d821b3464281e513f610dc25784e9095a0eac1dc81f103da0f1441087df0416245a083c8090ece0324068884b10122e1c44f810702b60a3c4fa8947056e2674555835b16d90a3e389801b1289056e183899d02b6006c21b89f50c862d040de82950d8e0b120adc6111681041e3ae8107128e182c19887f5103a194c21b8b4a820f072c2d78197019a00dc3898abf056e190c21b860b173a1fbc3fb87f510822af44df881d02b62e9c30086a30d360df41c285a913820a5c14788d7134e23c44c684c3020d2e760e582c10d6a16e4435888b16971a8c14a8b418fa624f2404c89f168225740668b4b101225725a0cb870a822e745cf8b4109112e9e0e585be973f0de42a083bd0e42227c362845908b627d45cf89550c8625643d184b70c16072c2df814b10de05bc42e8cb10aaa346c4ae4b9d8a822e725cfc239178a2d4a5cecb41091d2e1e3b48b86972710ec3514b8797162572584c45909d106a638d82b7035128ee28f8a3a923b2c241da891d0dca2d2458a4b7188b22c245f4891c96b314040b4856c923b1b9448e4a6b8b42236453581b50c86315a58cc459098a1222465c4d511952c163418758922705a44894adf8b4a0adc3674ad593f62352567c1b5159d2ac600d8ade923b1164263891c937718a44dd42b38f062dfa033c2b300cd1dee446877a91370ac41af889a8ef70c5c66c83c19702330421741078cee157408383c10ef603da4b2c0e90172021c58c492386ae1424629410b8b4a042a242c5df090924761da86eb124627ba242c5a70909227e44f891c924705ac216491f8c26291a44fc92305aa247a24dc6fd0cea2592224c4bb075a28fc24d889f0c2e03742244a9f8a5e2a7a187c44f096215545254071861e2b1445088ad114e1fb44358070950326344158974943b0cac6974a158ac6141a200c4b90801267e2d5899f0d9d283e2d3864093c715543f849d5943a) (ReplayFast.packedGroup 6 0x181c34b876b0db607642d080130e8e1374475868f0d6709bc479469785aa27a2347c5170df617f42588555061e2154450857d0d2e074226ec6070ed612fc3a380130bfa00dc26e86fb093a35244f7824507aa251c3d6830506f20e4c1cd80a11a8230ec1b888350d1e0ae431289fd13ce1d2a26ec2d509b917662aa844f097e00dc3f787f710822b5455e883d14fe1c145d5884f11f11376137893e87ab168448f85cf0c8606d44c341c98d962f34500408591e212fc64540138c0e247455d87470bfa004c0e4808508822e3430685a7133a23641c089e516e606d4321843913490726465866e810b0f540e48abb0026135448e85fd040618344ce839711b20e044f283e7066a00ac4258041140e021457043d5923a24f20e4c91d127a2474169895c80271d1c48e8013134a24e455d85fd0c1a26741cb88d9070208fc0da864307560ed452f898d03921b1431a83d511e2137438e8853128d137625c85550c86235c4b589e5062a2904424849687ab0e0423384dd07aa227c5c641c98e8e247455d860d133a17f449c8397047e0ed44c68381002626944ae86b313ca28b42d086fb11ae25ac2ec86cf089a2b543f788a10391176615385d88f97069c3e5899a8d670e0446c85a1134a0fbc1fb845b0ce21b3c0ed82a7119e28f453540139272247455d84670bfa18344ce83970b4223641c0801b16e6199c55585eb0026116c55386b30d9e266e05a8aae9273247430385df1279247655d820303b224741d286db0146266a48ec5fd157607643a382030c0e1834564876b05aa1d9c48e89390b420e0426986430cb21bec18a8a87151e1adc45088df126a2b562aa84b9149524760ec84db08b22472269c3970146168446c838103a6076c33486610e8a0dcc2568d5509a602d427c89f09593136c4ac8005070215d446585390d0d2afe308894c9577120c3088b98955319844d544838c2225d204fc0e308b2140c04f80c309060c6a552c20312111e6e372879a8a6714cc3d64a9987360dc254bc2b1153114c629887ac8a0f158c56a8506951b14d4554464b83f217ca13bc39b04ed062600a80e914a9031619181890189165e2cb864b0b7117660de85d8950f06f4536c6fb0bb126de4a689b712bd298614d81d504b9295e22c84c71a7520ee1cb88cb0f6d1d963fc8ab28a731d9448243c183121eb21c2c7ef11420f02031c39500c624ea13dc94d10560e12066c0cd0f5905e63d6874514ad024632a8cbe80c714e4050832300c6295c3a280d100f620ec2478091006a09ea07cc3290f59024e0bc809301f108a600d822894b30c4c00987ac81e3228c5c8865501e1294629c87ac94831adc3578a3395120afa50ec2a90e021762116c9cb078107ce0f9822d16ed26de14a8657136d0b0e18b85230585244625b89108ef70c5c4d9877a941b063c3d649b78c222cea497c947038a2aca188c311148123fe18889b68f5b1eb447f48f981ba2e5c14b425f8642271a047c181184608cc15b83c3011e0a8c12f42818d8a0a0244bc9ab0e891e3622c8ac8878316d444783c08e131c2444b475f8ebe138426b892f0f1923de14887368f5b23e416a88f68f33130c3d680f8818b02840628b2f0f3127d614c842488cb0fdc23284848f6f074c3db49ef862e0912424c84910861fe44e581c88c13182464d45ab8ef205c413c42358b5608d432045878b0e310a4f6c61d157527663278cc888f72b7462f8d028503116c23d895a84f70a0413d825c92cb1b2405b8a5906e9058e0b185cc913f105420c84868d831b0444f42ff85fe227a120c24112c9004e12080128217042c44f49cd943a227a4dacc07113d09ce139889e935727b444f47918f22227a052c0a5113d269e4da889e932f2b6c44f4993954a227a14dc29b113d1df63be889e866b090419a43e587ca227a4b1cb61113d1e3e3c7889e8db31b6444f40098012227a12cc259113d20ee41d889e92c309045c4423b8476227a343c687113d078612081e092b7265c44f47c18f82227a335c66b113d1b46368889e92972e5444f494595fe227a48dc24116011e5e3cb889e8f331e6444f4915922a227a489ca87113d1896312889e91b7090446d40a18142227a480c963113d058e0b1889e919b2dec44f48b996de227a42fc85f113d06560ca889e9163090463b48af952e227a442c24117b12196432889e9107252c44f48779326227a414cb67113d203e599889e90132d7c44f46818d02227a03cc079113d01de03b889e84ab095444f425184a2227a116c22d113d0926124889e8497092c44f429d853a227a11bc237113d08d611a889e8ce30904338425b84b6227a330c661113d094e129889e80f701ec44f42338466227a197c32f113d0a7e14f889e83bb09040ee423d848208f23f2c9cd113d098e131889e84c3098444f407d80fa227a334c669113d077e12081de84bf097c44f426584ca227a333c667113d0c96192889e83ab075444f41db83b6227a127c24f113d0a8e151889e86530ca444f43238646227a3e0c5ab16d5158634d86170e6a220c0498cb70ac108be117889e86cf14642aa836684bb097444f4097887a1a8404b85808f7b1c0c41447478e8e2582031c89f0a72018a3dbc7b7113d1e9e32186670f4e1a723bdc9cb0ef51e9e14a889e8f370ed4532477583ca17d23b7cbc111e11d3e14a88768e77))) (q (q (ReplayFast.packedGroup 6 0x1eb208cc1190f59045e08b87ac822b04543d6413382661eb208ec11d0f59046e08d87ac8acb1d043b6454b8e8215d2294c7410e3d10b63a0842c8a4f1d042b844ef8e821a32273c7410d1513963ac874689bf1d8c3a344dd8d061d1a1a9c3530e8d0d561aa874689a715ac3a34345868a1d1a1a5c34b0e8d0d461a8874689371d743a344858ec21d1a241c7170e8d11be38a874688cb1b8c3a344638e321d1a224c6d708910b6e36982da88ab1b4c2cd409f856a027a222c6c1127510e6323849a88231b6c2694293862e0a4a031c8db00c50cae303832a86cf12c41b341ed897e07b2206c2b7132d101e18589ae81cf1b7407343d58e6624ea1e8c2a908190f3e36b860884f709ec58e408f83a6023a1c5c3690715061e30581868693183439d43478c1a1d3a145c6d30515058e0e9816284230c541084335897e2132194c71d1391063e38d818e83e7074c0f94323856e264a163c2b109090a6e2608b3e84b31c3c12c42838b462aa212fc01b0e15096e36d845484b3197c57e424f83ae2bc2116c9b30459090666086b114de1ca432a85268307060c587423f8d9211f42e840e58dd203942b384a6834b14f44da40138026120c30383970b421b841c088d9034a0fdc22d87170d9e08f42468aa70a1225844d281db18a6233c4a3423d834e119c4ea87ca834b120c30383810026236411e81a5036a2aac4d289e5143a25741208946847b120c303838113ca23642fe820303ba00ac018823d072e13541f3858d130108f610180130906181c370838111b206d44f281dd006208fc36286cd14ae0cd455589a508ce28744a3823d09ca167431b87710483226c49e423d934a06d450e89470026181c24185fd12ba0d14127867104821044539823d0ffe24f211ec56d16b2021c11e8302849f1b845828b5917e908fe55589a513ca0e5c24689610d5228744f0893c8473020c14d807703aa0992111c3230f5907262bb82f0831f08dc507418988be2a5a0c2c6b90e51060e3c184070a4d052e5b687ac818b145c2848523018a1eb2037c14b0f59004e009866f0026183406c806e81431834477406f8d8e004e037818303b22afc3b58589002601bc0c185c7154a16843a385fd0406061437d8d49093a27bc12283d5128e1eb41828379014230ec3218a190f0e282c3be83ef07e20964277418580de060c30889f28307120c037c46500de24f20abc657087103a626f8b0280df181c2ef846512ba168400985fd02ae03a411c83ab00dd03a626e85df0cb6291c0e48a0b0dce281c0c4868b07ee18ec0c2406f88ca055c2fe860709ba177c009895d0b421d1c0748a070be6212c00e839b0b9e076c01582d300de18dc458406f8b42173c0da86431306263422788d712d623c425a8439134a006c55584eb0306022c037825f128d01be14a82a9060e2c9455b806f0daa10243fa87eb0de1060e32185a10b9e06d421c89a516d207e42ef899101120b1c0c1844b09ce0f9a0c1c1831556159428182cd02d903a62fe86070b42177c11c864308ca055c009898309ba26342278a5f12ba235c4b583bd0e8e17bc318868b010e0d1c141818f0b9e06d40c4884b03b60a5416988f101d212d44ef87b5054e251c1608307164a1fbc3fa89b90bb21b5420488410fd6229c51f8243151e01bc111852883130d1c04382d30311063e1cd8a9d0b922ddc4254157856a11942fe860709ba26342ef8013130625742d08747047e118c2818a970d9e251c0ab84f9134a1a3c529844f11ae25ac25a8af90f5a063c5b1830b140a2c0c54383850fee0ca441e814713ae096c376423f88ca005400585fd0c0e1684101823f072628dc1e785ce847f11942fe860709ba2634009895d002e08fc0ab871b0c6a26944a3865b148e06d41bc82d3130623c44688a20847f17f430385a1002e0d2415a846509ba26342ef895d00261d1c10186cf126202dc11f8aab148e196c1bc846f066a093c385825106ca1da40a185468693177c0fc86850be508fe3a3860708ca17f44d28017047e287c4a586430eb508fe23286070b4217f426e823f002a002c1018349148e0f3e0ee89e4869325743a385df131a004c4c189a50d1e060c15a86cf126202dc2a580bd04060f3c1e8810311e212d4312423f856a11942fe860709ba263452f85df002625742d08747040617c42fb867303f208fc532837907260fdc318863d0c76196c36781b5126211bc4d286fb088a15342b98749069222ec18187f9165a251a222c95d0e8e177c0098983134a1a3c0c182b50d9e02f42c88445132205b4044446f9306113c2ef85a1066a03fc38589c70ed214244a384b10aaa11bc3838a4b106916462ef82b50d9e02dc009898312ba1d1c10189a50d1e060c2a58591095e189619a87e70f5a0ca40a2454b934a004c4ae85090a962ae429ccc53128d13762ef85a1076a29c437384dd1096280423086cf0c761e6a26ec3b5073608fa232c6070bfa080c36d8465076a13444f4823f0dce290c54c446583b2137447088c91292004c4a986070e8e17f41018955096a1a5c5c5895f05c614e43f387ad08ca250c1ca8b03070a1fdc4dc883d114e253c37644658b420ac4424834d059622fc345846507e20fdc312484986462db44b186870e0b28dc5a9469789ba255400989530c0e1b6c2d087470d1e209c4af44dd89ba004c1b044dd8406) (ReplayFast.packedGroup 6 0x16f4488837b00a500ee01d892683332c9c1074189937a33fc56781b68077257c01d854b03122392029c3ad0c0e21d440c8333008e014a0c4c967120a145c00686070312253421b89210dbe001c4ac84671a9209144a1830508c60ac41a886cf02061bcc085403b92be06244a68967120a0034303800712b200dc4a488c905b210a4470867b0df601540d884c10fce089c1828395061604e4129828901ee035c13f83371772338c45d88b30e4a1f7c4de84b305362e940cc803a84ff0ac436f8189001a001c4ac896708ce20240d582cf0e3a09fc37981630f2e2d4c17c81db02360fb2144c4c10df61ea43d587af13fa26f43c2881d17522b3c5bf4139850a1ea44fe8138850b130402a8c331599094e14882990f261cdc5dc8ce71599089e26087e70df619ec01b8385045a255c59189fd0f561f5c44485210e921d2c566815f03fe0a6447b41ff8c0e170c21c86a103d210ec39a418992ce24140068189105e257c46d832b124e0b64470849d085106260038959104e249c0c4894312be1c041ca82a9000e256430e81ff036a17343218a3283ff001c4ac895f03120e544a1861d044e07fc1bc85cb0c86214a113c64710a507fe59687010552003401b89490fde1fdc4dc87fb13fa20f4453888f0b6a262430b82d910a210a4470867b09021d240d9ca210abd062600389590c3a00340d982b916720ca434381890e3608dc367864101820c0c14484ef14b506ce113800712b20b2c30e800d12ce07e4419871d119e08cc0e981b30b9e17341bc86430cce257c58f852316721b3c281844d060611d4142883903fe229c5478350844f001c4ac82cb0c3a088c11381f90e3a047c4678301046620ca113c223000e256430e82b9023625140c48b39065106263438ac716a50036493800d000e256430986db104e089c58f839511b60c144af85a108ce0ac40c4894d097a10dc129868702c61e5c48f878706f2109c50584130236051c0b78a4d14123502129c2b107de1c7408f8a970f0e0c0427b825304aa08cc4b281488313168430986db031207e438e811f060208cc41982cb83b627b20fcc68702c609dc41941898b420ca408d8687128a1c12006c00712b2184c36d8827044e2c7c1ca88db060a1684233875f03f200340c4868702c6247c1658a191486282a165c1630f2e1e1c50584270826046c18d858b028d0036003895908ce259c1138613104e2c7c46d85a105c6003422283c103b60f54296879683f3001c4ac846712ce089c4138b1f0b4207e4171800d14f507e60038959044e0c14413839508522c7c46d82b103f20b2c1a6825b0856139c50c88af04df046c4a241f9800e256430986db104e089c1ca82b111b60c142d084671012040c38e868716a6247c1c983b70be217dc0fc84e68207040c367422784de001c4ac8227036a24941bc86130cb6190c413895f08522a3c4538839059a25542278bcf11c212d423942cd800e256430986db104e257c11381b50cb6190c1378429151e22b43fc8967120a06f434385a108be2d8c15f426f800e2564413895f048a032a113c949000e2564413895f058a26e44538cc1111e16d42178813179e2384122896705c61fdc41e881f120a1bd42148a8f02ae190c48f8a1906f2074c5058a2112aa0ecc521894d157e015426083c8820724c417e40ed96162412003c00701972f3c470405b9616257a006c6190782138c4b3830511b61114006805b019601ec524810302860ed4076400788ce15c4233826f12ce24142898721038a18344a488c906ea0e241c3800712aa12d406d8cfd05820b1458186b10d6a0aac46088db049a1f84433886f10d620f44458011100a19e4113862f0cee10a206dc4b5198a071430680370fde1fdc3fa8841107a26fc0088be7049a1c3406d836e800f0dd41bc80ef12ce0b8c36f8905198a253428984e1038a18340038be7049a18641da85930d6a0f8c2fb82c1009224aa003c49106ea0e24077896705c624140e28513198a253401b89491192219c438886b138a27f43fc888b19fa0b0458186b10556001c40a83af059a18342308ae50851118636480fd165610a21bac0ef12ce0b8c482860d038a144c3908cc5129a00dc4a488c90ea233c425a886710e221bc4358955138a1fe441e888b19fa0b041628b0314d21ac435a86b705560c1446d839508ea148416686c90d8a118422f832306ea00744608007100a1f8440a8679044e0ebc31783330ce603f2166c9fd0dbe138430684290de60ea45bf83b50dd619cc16685f48ae3193c137c26f12bd111646d84448adb2904502456b8b9e174c36186870a5a28522b3c3ad14421f344ca44498236047c3438aa285030eb442089c5066611220d8c1e111b606f451541af84de150437a81af0ac225b4057873e835f034406481351066099412e81b1035e0a043988b390d9d158613786f517d1151e1368560825304a42a3454982521522092c1290249050e0a187ac828f051c3d6414982921eb20a2c1450f590cbe19787ac831b06343d6453b8a761eb2296c52d0f5905fe0bf87ac80f301e43d6407b80f61eb209dc13b0f59032e06587ac81a303443d6414182821eb20c5c18b0f5915062a087ac863f0c7c3d6432d865a1eb2064c0c90f5901f603e87ac8a7f14fc3d645438a861eb208fc11f0f5904fe09f87ac826f04dc3d6413d827a)) (q (ReplayFast.packedGroup 6 0x17fc01b88c9120a2f9c433886b13fa229c44581e70df619ec15941e7920a00144af864f17ce21ac4538783124e250c58e85ff0b5e00044a982d9031a2c2c108830508c60b8c1588351033a20240d582fd0b5a323405c41af914610a20cec22304660c8c08f8300825b1bd4000895310661d140648d2082573254449412781a21612084c46306a21392052c67d102e206c4e2888b0bc209a4350402396b21392002c00112a62e840528b8b000a136c2648b56800b02940008953000a008c4ac40a59716029440040af88b2227c50840a597421b6c379882712b200044a982030c1a0714052894d105a2384171810912861c1c05783050e7a198c3f781270d92113422c8ad512a9049e000895309b61b6c4138959024e164c51840af974204244a18707104e2564052882d0eae1b6c379820305c623840008953129a136c306803702561fbc3fb87f513fa21744df80af025a14242a089b102ea169c4fc895508b227da096c19d0e7d02be32180af025a33c20cec6c30d8a049a095c9430552209c4ac81c50581042641389591742029441687570db6080c171800112a6253426d8713064a10340848915015e116c2b08a970f020ddc0598a431a020d3c293410985620c9400089530a8214bc4d882c71012251422e834f02490296052882d11c1029621b83bd104e25640e2860d174200044a989491192015409584c3014a06740d881e7035e0a345d487dd0fb2207c44583cd0d4616c408441e78002254c37a807b00fa1e8c60d8c6f153e256c3a241b1898601540e2860d02ea28bc56c847b0f561ecc28e886910b230146a98cb0833b0c146ac832e825702745c540a58a121504024c17508f5008e400800112a607142ca85ff1192067402487bf136621a4497824d15a616ec38983250c8619441bc86f5171606940528a9f16a614245e788e119fa05d4160847b054e0aac4a28773020a008c095419d8bfe16540848be710d6222c43887f910ce27f44e281c5006e25244648b8b174219ec533845505821ac43a440a5838a080c2ca85ff0002254c39f86c518362b4437a8489090e28c420b84a50149042600089530a82071410186430ca60cbc39f86c518361bd4244807d1462029609a80a48093012433d8ba0809322243eb8875038a00dc2ca85ff0002254c4a488c90bb617741d581e703d2249c0ce82d90c86191432888e103621a8458d8c21175210c40248051129a136c1ef8379072216ec60d8871137e1fe467e866305821de440285370d621adc13c81090aa6143c27941b1924e0b64470819d0ca219143218889068e22cc42b894911921a645d081b1122a2e2c28481751aa616020d8c0370b2a25244648943125e0aa43838bd30fde2254324833b09e2044a0cec8891166071401b85ff11922f9c43887f915660b043588b7f174106364af82d7120a2c7c58541278002254c26d8489090e26641c88c1b0d9d010e254803b82d610b2010c00112a6136c00283970c3a001c0108bcb147204d4247848b09ee10642a440218002254c26d800512be001c28f861d072e1af436186c90d96168c6328487026a152c5c28c5316a6250c57384fb124e00361a8812709c9001e30e800112a60e5c26d88cb000e0f741dd835714ae14d409a8b530b46173a003c00112a6232c30e839709b611045a985a3147204d42c6848e80032524464803712ce241400686070076164c35e86c900422534417895f00021384214867b0df6001c3f3877b10ea22cc2ed86490756153424984a312a9001e4b38905001a00844a6882f12be000401d800712b210a409c86fb0cf6138430e85a50c0e010c1dd818d06ee0e6c0ed807b07c60f745518029086216342c78643197201ba0c6c04312aa259c482800d105e257c000803b085204e433d86cb0d86164c5e7844f0df600dc47082e3140a250c111811b0d020bf419b834f0e960224459818d00f226f44b48146808700844a6882f12be000401d86bd08521bec006867b09c21b242c98967120a181c01b8043179e0b8c071831b095215341d58acb0e91010e4b38905001a20bc4af80010852010c09cc8db0655010e010894d000e256401d85a506ee0e6c000882f12be18742d186c90b2624040ed8b53154615ac321811f12860e542b6400192ce001c4ac803b0d7a00844a6882f12be169436586c3001a04e44aa854b00022f3c47082e3093a35241228943060a1a041a881fd059e0bf417d80e30086047c224886506ee110c42f4001905e257c58f8001019504e6417895f0f8e20bc4af8517000e256401d86bd027220e44538b0f128622d424885a50d961b0c0068967179e238424e8223124e1a041a881fd0ad104e6258844f105e2c1c4af4021819620bc4af800d077a0ee401d86c90d7a164c4b38905006e2524464805509820084214867b0df61f9c113830b0271008626080550c0e25244648517086e09143cc817100421abc37e86ff0e46311467f837b1112044c59d4021886e145c2608037129223240ce854d036226f44e581b719fe191c14780208363130402a83bd0772252446487ab036203dc1ac8954833b145c2be8cb510ae19543238199937a00840db41398272255426784a90946035c2a680f719ce1d2209cc67b0272130402a8607075a159c1e78bb7033a094c1c181988077001c4ac8827007506c625e88431032) (ReplayFast.packedGroup 6 0x17441bc89271a1e234c22c895500430eb425d83c8802b14ac5114007979e259c48281e712b20084003894d0c0a00542758131001a00144af89491192238402987ef0fea26e44fe8785103a229c660842900cf1bec33d86491772057c08981fe80a700dc16282bf17021ad42178cc1087219d4450820510e5009641088190ff2272c3bd8241057d008600a8021129a259c012402183ce256437a800112a6008429885d6804b00044a980251642031c0934025877a09ec1dc8437120a00144af800112a6005422d8135026200340f38959006e1bd44a488c90b4a0094033837915ce17442438c7f0c8614244aa8729096e272c0298cb480cf0054000895308b60ef413d81e712b216945b189050c0e04c45458437120a2384261805517460afa00ac00112a604d4098800d03ce2564002895f1292232400a862b0b46033c06680c901a22384419806702560de41cb894d0c0a10dc4b38905098601541e6882110321fe44e58b81100d04ae470800515e2173c3db89050c3a26dc0de888502562532033c00112a6033c06880c91066033447081e712b200542d1813502620034002895f006e1bd44a4800714a2253430280670ba22bc43db8487194e190c48281e1089a255409c81bd0faa1f5c140884480cf079c4ac8007129a18140008953019e03440648833002a18ac09a800d000a257c4a4847d124e1b7c6878067133e2a6c23781e512862c0c3f787f105e2314a067c1e712b200540008953026a033c379894a819f05344a68bcf11c2141440040158002254c09a81e712b21bd45a98231028205344a680150d0e08fc2e8823b151a285c063c00512be147c482804911c100560a0814d129a00044a98135002a031c06788e0829b079c0108958818f00144af86570262079c4ac86f50002254c28288a3120a2a343648af0802b00144af8657028204c40f389590dea00044a980150e8a20cc54680c711c20084451894c802b050400a81d901a505060008953026a079c4ac86f5019a0324068853f11c220cc65385a5032a0eec57880a3120a253411387db03c104c60f38959000a00044a98b1f072a236c09880c901a220cc0ca81408263001446d8395163e0c140f389590dea00044a98185025e04fc5a982310a7e123a006c1e712b21bd4002800112a60fec098800d060a2c7c1ca88db030a04bc5a9813f85061c6c191874512f504be2988a22801b259c482812f029a00144af865502e210243038af30e5e229c40d88ad0ff2249c1628607029a04c400681e712b200044a981b5040e1eec4a683b912220f344aa84c319ea2382097c9050c0e079c4ac8007129a04fc4e98005025e257a0b8c14d001a00144af865502e2102c454872e82e324143038171029a04c4002895f0caa0fec0f389590dea00044a985090a4a123c244896d144632141d1874516a61a1c0ce8235128619cc3808c5a82e304c4002895f0caa079c4ac800112a6259c48281bd110a05c42848409124e262c12382d9129a1fa447087d903c1061635f8d3b091209ec5284171829a00144af860711e905360f38959086610d40a64131924e0b64098800511b6259c48281bd03ce25644af88e1058a1fd44dc8785114e0784048814d800e2532098c3fb000a00044a98131163e0e5406480d11066050615b819d0e361ce2098c6f3026104fe3588433000a257c32a84290cf6316a098c967120a181c0008953026a00144af865507f6079c4ac8037129223244a5812f16a6228445688a91156116c4fe87f9103a217449386df05b20afc58182c511c21ac45b1894303861b0c09884290cf62dfa098c6070caa146c21a8a6715e61a6c1368351053219cc272877f0a9a05c42c0412f8caa024457640f1800a00044a98b1f072a03241e188cf033a20ca006c00512be19541f481e712b21bd4000895306f2100c202800d0b261ad4356812f026a2bc42e785d1120a18744a6837f02621a1c22d848709f214c42958b1f01e209ec47086cf019e343c493413191b61b52097c00512be19541fd86f50002254c247848b08b62d4c06588db0e5a22b43fc812f036a06f45788904825f0014556895e81971174134400d801a032a012c00512be1be43808adf128500362028403000a257c32a83e9129223240068b1f080e0094456888c804b1fe43e28ad7004a0afc0978131118205343dc400d88060de4002895f0caa079c4ac86f50002254c00689b9114e04fc243848b0a620324068872f1066236c3db413f9372229c2018379000a257c32a83fb03ce2564000895308b62d4c39788db0f6e0a0c3a2400d87fa100c1bc800512be19540f389590dea00044a9822714a2083c1828141027e1cbc440848b19b622ac366844d08b221740c28955097215f4493854d0aaa0032113c6f5000a00044a9848f090e04d406886c915e21e3c48281bd11b60b12107c3fd08060de4002895f0caa0fec0f389590dea00044a98a510a622d4c10788810916336c366844d08ba11644aa84b9030a094c37d82270e5e236c134c8af05fd089e25c88ab10ba15f42a6822684a700144af8655030a0ff42018cb50a9a1554113c92702130d44084856f05f50616002895f006e250c1ca870105520612107c00512be00044a980c901a204ec58188331a8e250a0f3c96703cd017e1f183dd00be112a0fec5850911079e002895f0c9e)))) (q (q (ReplayFast.packedGroup 6 0x247a019c00112a6003437a848b08b2255422d848f0a123194017802b129a00144af89491192294429f8437096e2d4c3158063050600cc4ac89430c9e182c3808b0f15e632d462d88a711521a542ab854f0ce6206c435881d0a8e0df4067403380c600044a9800d0dea122c22d848f0a7e2d4c366822300662512031c00112a6003437a848b08b6123c29f8b53000a257c528802b08b20edc4aa850918ca00bc4a680070db6195c39788a91156207442e89b717a2241426e8b368067003400089530dea123c09e81170916116c29f8b53000a257c0178283046e29840768958805f00ac4a6800d000e1b6c37a800512be00044a9830500c62c7c1ca88db005e2204247848b18ca04bc20685090a7e1b3422c874516a6219418082fb12aa0edc141807b02ce25645308905038a268442e8bd109ba02942fd402f800a0e5458f8305001a001c37a800112a600bc06880c9090e20cc29f85310276351c5a9402b801a001c37a80050002254c019802b060a018c58f839511b6152c29f853110ca118c5a9840d0b4e137445f80a5024e122a052c4630d9a1d1418082fb00f6059c53080ca805700cc284800112a6001c30c800d0db600144af86f51292232405288810916319422e845b01ce25641c0892503f2190c2ce8631036a1cbc31588bf092a21144568213034622243fc87ed120a07744ee8885003a00ac15588c104860f9c3f08431045609c434f40a58002254c003800d000a257c02dc135124a0292019c00112a6001c006800512be1bd42478487026a24944ac804d005f1b141828b1f072a236c206801581a21d12006c0070dea00140008953001a00540228399005e288c0198305163e0e5446d80c90e3a103441940338002254c00a800512be0e5c052402f800a00044a98015072e256400680450a6206344934015801a0de4002895f0002254c4a6801512b2193c305802f0a12104c5a98531163e031c397402f801a1bd40008953005e00cc1cf8a2316a500be4a6801512b2182c002895f0c9e1e8c1bc80070dea00044a983a7082a00bc098805b0b52293c0968b21018e238456281ae82631bd4002800112a60c1458f839511b604b4119819d04c604d4635405b929a256430580070db600144af800112a604ac4a1805b120a084436c87450d9e031c562846280b7001402d412b855225344ac860b000a257c327880101e3071453b8cf0805f00544ac800512be193c37a800112a6321405a8833056e250c1ca870115122c0a00ac00d000e1b6c002895f0dea00044a985a107460e74118845b16c60054511802f0c8619c407882bf1372229c54787830906250c46789f0802b003400089530462001c36d85a1074600144af850909f227c44678130801b001c36d80050002254c1fb85a7001a00541d18397025611e43678139060a0e5446d813e82730a9c2848007000a257c09c84dd0c6212ac0da8a188273142400386130b4e1b6c002895f0be606b441982b90263314c4a1412b800e184c2d386db0002254c01786310be217cc1db89c119de02d40d68832805f001c30986db0dea00044a98a19026a12246778745076e276c3738a82802b0054284802e81cf0014026895e819f00144af864f000e1b6c4a683b70c1617c4678861b1209032e1a9835103f5031e002895f0c9e229c4358cf11001005600a802f805e00144af80a592b201365858800805f00341f880070dea00140008953060a2c7c1ca88db081a08dc01783990e8a07f2017c3a718de1e8c06880350d9a01bc12e898f05f500564ac8379001a001c2d386db0dea00144af800112a611e43678015060a018c1ca88db081a0ae411b8a0b10660e64017894d04ba182c1468187111221a44e589d8802b00044a980070b4e1b6c00684790d9e00541638926802b00144af89590c9e250c380872d115a1fe41538959057a0714400400d800a257c37c871b0c6a11bc4a18395055200344ac89d315d50036002895f000e1bd40008953143206d409a84ab0a1225b2003c00512be00dc37a800112a6252446481e712b200340988007002a18ac02686c50df21c6c4b6888108de34ec4a1850906f22d544a683b90552228445386050ff627f440d83390c9215344938c7f12aa0eb42ae82d914fa12ec4704015800e079c4ac86f5000a257c0008953002a123c2458c650a12116c5a985350a7e10640a685cb129a17f430f8437120a24840ca8896802b001c00681e712b200dc37a800112a625244648379072e08c44a683b9144604bc00a86050a1213d421b8c7f12aa0eb448884b7102e206c05289c510b20ccc0bb84250af90136098800d03ce2564002895f0002254c4a488c9179e23844b38905018e032c1cb894d0772033c4aa89270dbe0132065c0070262079c4ac86f5000a257c0008953091e122c28489a90195013625d83ad00aa181c315803706f20e8c54e802111a6205c4108819089a1d1442087f90f161dec24b81971ab62b5c0e48a3f009a2012067cbcf000e079c4ac86f50002254c36e84590952122c46980bb0746039a063c0cf018d039e68780e6819f22b43ef87f9179e259c4708905167204c40f389590002254c0da82bd054e234c22e8459115e0eec0f080a31299031e453881b115a1f7c5e7896711c2241459c860703ce25642d183f7000e00044a987bb129a01540f086870506) (q (ReplayFast.packedGroup 6 0x324068884680872d2402184a28103015c06c8a1b00d21bec0f089071186243446e864f03a212fc01b88a1115a22a407d8c3b03ea27f43c5881d039a06ec2d9838708a2114c0708093100a242c3de826b17f501a600381e100d2245a038c22f05f101b61b2802a807b03642ca80570cf6344412b886710d627144fe888b15ca0dac01e8cf30136299c1d78435087a0752035cbe90f02034a01cc03901b2079c040403980e20204036800701b2043c23382df007210dc1a4888b00d60274479406b81b218340e0865300d5043e036808101b2001c01c8a2706c100e603680391731031e16a8006810307fc036407183be01b60f781ac80d729640634039800e036401c8207007218e4003403980720ef406c865300ae25ac46b81ad0df60c6457588ad114e22a43f6886b103a01ac2338b4103820a54306807103720d1c5148243186e16fc32e867f00da1a4a035c1ad00ae1bec06c803906322bac454881d114e21ac45687ed1142235c4b583bd0ca6260c5a081c1052a18340388af500d6071c0dc8347048619742cb867f04561f843f18779104a02041f5810f181210fa0d6c03906262d0414a80d903822694003865303f21fa4121821b035a24f4107803912d6235c06c865303820c4c14a81f90fd2091c036824300d61ff402b82a91566087c11082af0fea0cec3c281eb198506b614a80d90382194c18981f90fd2090c10d8007127a06b4107c94706421c4c4e341f9937221f201cc03901b2001c0fc8207862a0b5416e8b0b120507e601c81ef81b2079c5a041cb8ed2077c4d240398072072c0efc76b000d072e00380390c0104ee538813b12f2072614384e68073001c31c803880d31d9c48c403981b2072c01c846700ae001c32989a512a20cb452c8b4104060a5430684a503be031c3f48243048e086c034893d039204f606880c914020e3c4ff884a820b131c521813c807307bc0fc81051a3207e402b81ef01b2072c01b8653097e081c252875106d20e1c10782c10d621ad4126886710e221bc43589fd0f1620f444580e1175600e46018b97068d081e0f781f903fe041602b80d90396001c329896b11ae26944c1832d097e081c5a082950ea20e241c3893d041e0b141608cfd00b60a9c35a82ab067e1c4c17e824d020a219c4358c0911162fec402420f8396194c3fb87f5107a1e144df881d1806082c0dc83470e1a09d46a7420781b2015c2528b4083f303640fc860d03ff001c0fec2dd03f6240a0fcc0d90c1a2d020f7c1fd0d6623c20eac811102a185c26587030ab219220e4c36500dd06b606c81cb17ce1d94438405783f2015c18b800701b22c2c0fd8193927a061616e890282d704cc17c414181a2212a02bc1ff00ae080c07780d903f2072400381850a260f444a3848502d6118c07c82e513060ac40f18141035a039c08d8b8d0316212c068813080af001c06c81f90c9e081c107894706ca001c10881c902d6118c00380f9053e0b740c982fd01ce0bec08d811f00f208dc4258b8d00ae08e20c9c00703920a7c0b580f903f21c8415c884b00f60754132825d032608dc17a81ef171908462428916841f03640fc830b11d9081e1a2834b128e2cd418589d30f0508164e58869169d07fe00381fd090a23c20fec00705be2892092c4d3024907ee16a87d2812f2e9404b85ab0afd07e60038485093626920f7c419028d04b60bf812c8393001c24281c883cf0c5458541c9835e07244d28315161603620e4c1c903c3001c16e8b408393245c2428006835f126c00341ad86a2047c17e4197823e2e320c6c9170a0a25d20c3c1c50c1a193c161418589be001a0bbc2a5029904ae169800681cf088c09580e7011105c603e814682d7118c09c4167862e148c2608b22829b0d1418f82fa82830d44404413f8446050c17e841b00f6233c2a240d992b203644ce407780f201bc0a1811f02361514414807704660b9a006c117001904f62a08459162a00ec068871115860fca09dc6330c6229c209cc2b7033900ae08f802b028e0d0c09ac25505f104c629f807d00dd04be55a8117011104b60c580888257118c1aa812681cf118c1a980e6824f088c08b82fc80ef01dc20c840f10c60992076c1db0cd21e4202cc059088602a2073c22f05f5033e01b833909021dfa065c73f0e1e1f92063c9b916e9029637b8b4080c7120c2378b8c80b70c1c4a3404d8732003c1f08029154d00ee3c6803b061900ce08f81e2805f02e43aa816b0a4d00163b38004805701e40a3400d828e092c17c400792ba00060008953000a257c003800d005e016c017802b129a0034003800512be1bd4000895312922324440848f09161424366845908b625541db80330e8a07bc4828abf009a10dc25b80c711ea14fc3db819d16a625644a1862b0c9e1c040958af3196a0df414889f4809b00ac003800112a6003437a848b08b20edc019874503de241422d848f18ca00bc002895f0a6a2d4c0268b0b12b1013636d8062806700ac0008953001a1bd42458459076e116c632848f000e1b6c01980c70a6a2d4c052800512be00bc02640c78002254c00686f5091611644aa845b091e1424017802b129a001c002895f129223242a48437096e0fec20c891f12b2193c3058b910e5e238445388a911560b84435881d10ba241413681770afa07146028424814b2564031c613042e) (ReplayFast.packedGroup 6 0x1c44297802f0e7e190c049892f128e1fdc3fa830905520aec42e89bf01e2012c4d68c050715024e01c800701fe1c44297873f0c86116c56183f707de00742ef80d900fe07141588a9703c62ffc2c9887f0bda1794126804d00d72b04437403b8bbe015c002801d08b21e3401d83b5098e010c071806a80ff07ec003405980ae001c002801d01b224f402c81c50c9a026202cc1ff127900160038005008b25ac16a8928800b00e400e805701b2016404980af01b60014154803705aa235c3e9860d14ea011403f8d1112fe219c4388291053227144fe87f905162fb463d8cfd106101fe01b82a900ae007452e8bed01b2191432880570cf61834383801d169a192404d8d53175a108435080511a1a224a022c039012602bc16a80db0fa629d406c860d0a82235c01b80050552015c3838059003a03bc01f80450c8619ac39884eb08b62b0c07d8489154e0de467880f110ce21c443589fd0ff21f7c4458bed169a31ec67e80a113861ddc13c859907fe12445eb8c5d09d20bac33986a707b21dd40d04045815e177c01c809305aa1f4c10180db0a8203e439f86c30d8a1c3c38887c300fa032c05f807f008a03ec243841f03ee0f6c1e985f6819700e404980af05aa03e406d85410e7e1f0c03e87d304060014174801d00ae041431483630e7e1c3c36185df04e6192c06540af81261d9c49e40058a8203e44a38713000a245409c866b01f600ac08f835d026a0522049c093003a015c16a85648127064c49f80f5012603f2055c0f902fe062c43b8343011208bc0b58260812700e407c80d907a2251c2ea809301561424057817f031621dc0448343045e0be4099811b0dde0972057c039021e051403784db023601ec3d18879015e123207ec05904061aaa07ac03f126502ae06c81c50155016602c890e81b71c8401f8d191305031603c834281431f3c24c805105321d0a02cc2d30edd00fe003805905aa0164002803f127d01a619f891280b3007406c80a100b205844ba803f00d218340ba851900ae161c4c6893d0dd212fc07788d712d607140db88750f56215c042833519f615fc06b815d0a9a115453183b5089a03145ed870d107e1e843fc8cfd01bd031625f887110de1e2c41e885d01ea11c42bf80d715f50166050801d08ce00fc034803900ae001c4d2893d097e03bc06c8a75198a25d4019894705520b043fb8abd175600dc3f789fd02a620f4306875100b20e1c23585090a1615e40bf818b0112099c384866480b3007401f806901b2183449e80a1097e269402b8007007200dc0e28cc50ea206dc4ba83870f5622cc5d58033128e0aa40a98b4d05821fdc3fa883d137e300c6028664806703fc38981910272078c158833f0066046c08b812f1012212c43b8079031601645c640a191e202065128006807f007406c803f0a26036401f8081038a007428b80570df6031405081590c9e21b447381d1040a0de445088a7111221ac549824d0db618642c9830f11d6134407e83b50ce62cf41ee40c583b2020600e80570e42159201fc4670102007601f8007003a1dac4c1401d800e007416f8039003a001c0a080db14ea1da44d280c50155050602b894701b629d406c8b87134a0c2c0a08b2c817f015c31489bb076e02fa06dca1b003b001c3b581ad1682007453a80ab80ae1bec06c864f0e4e22b445387f910d616dc160401d80ae00fc003893d03820ba45a088d712d623c40d686fb0e42061c506803901f2036428485110a4206ec53a8037198a25d405584af096a11b423485c50c1a2634678886710e221ac4fe87f911160b045bf86b50cf6036c521801d01a902ae5a081c100ae29d40d685210a220ba446b896b0df61c8406c85c50c1a1d441c4846b01b6165405540db81b2183402b85b910d6222c433803713fa225415582ad100a19dc5bf40ab81b200e40e08187007e001c07c8a0d0a1206ec4788b4114ea06b449e860d0ea20e241bc87210b8a0cfc0068cc512ea148428882b111ae25ac35a836f058202ac06d80d5131a01ec0188029099a0ed40a3825d09fa08bc17b812e801b03e40068876838306b439085c501d106ee037814500fa01ec08d811f171a06ec4254187800e03640d681c105ba0b540c38902838306b406c8187168106b60e58006832f045c0a341918e261a0201fc03f000d03360b981530e6902fe0e485f6807f06b401c80d9007e13640c882df038e294407c80cd021e18041e88946815f1b1422d8322807f071c506803901f2294401f84d5039607041858947021e034406480af067e202405f8139006603ec09bc74503e102be01c81d4807f071c01b81ad12e6015c0e586fb01b2193c0e0830b128e07340578a930cf6219c43585c113fa222c01f8b7e815f00e407c833f1012283452881ad04060b5431480af0262065c0a240af807203e419f880900ae03ec1198a55140e1b9c17c84e7076e128409b80af053a09820e6c1cb035a07041858947038e080c01c81cd01a203240eac5d5108d073650680f914a2043c26b82e4838f072c18b81c181b206b458581ca83771c6c191411593be045418e41b985322e4a0d6c1e1035a2412087c96d0272043a05fc6c50e3a02fa0d6c1e10ed6245a074c0e9128d05064e88ac4821f01bc247814500f6046c1b840fb81920502070c139101e1c7438d807d1719027658189468127))) (q (q (ReplayFast.packedGroup 6 0x120411b86a4805f00bc16e86db02fe06b40c0840d14920dcc19484ac805f03340ed816a804705fc36d80010ed606b40ea818b03ea07e40f881b503a62a0c06c8a0b0e8a0edc37a8023138205744a3893f0c9a12540648cce804702d405d82b9190a23544a3850909ea152424a89a2803300bc0d7802f127a2694478895d0032137c5a081bd062a0d2c00985df035a00e432182951a5a28744ba8947032a0ac423189c10046012444988ad0d3a01cc339814d116217ca024c463037a1fe43f686f702ed008e23184dd00462fd201ccb41037a004c0ea89750cae0a546964019805e257426f88f1127a257401785df035a006432181fb007203a200ccb410026177c0d681d503ea25d45008055098610dc00c86cf00c6118c04e8115128e06d404f830b1ab1006622d8745022a07dc0e987c1003100be4b5893d0bbe119c017876f168225740c98975007e29640de8b78807f1c840ff81eb0c0200f42848048807b006c2a0832d0e7d00be4d28b41005e00ee0de8156805f24f45a0801311e2235c4d285df035a08c4017864303f6116c0e6803916c625d44a3830b0f06228445688a90ff627f43fc881d165a06e40e180ce805f26944ae893d11e208c45a080130df600dc2ef8467035a07540fa89751402015401d84af0976263469a89c1005e06d40e9884b02ca0c6c4a3854d1606214c3f787f513fa1e143e88748805f25745a0801311ae00dc0d680af005e251c18582a91606314c3f787f5137214243fd89fd0f0a229c4b68b4d09021e0c66080a10caa185c2758cd9026a18fc09e403b91e224f45a081d512ea01540d681f5140226944ae823111ae00dc2ef803f036a074c3a2884b02ca251c59684950fde1fdc4dc850913fa2af4453803d01f600ea0b2c6cf1682004c46b8039067e06040ae88830a6a12340b280fb059e1dec0f2820c807f23c449e8b4103aa25d402a81ad03ea28044d2895d0462004c46b8037005e251c01f877b16061eac45989b9114e00f201fc1ad015e0de40fa8a5100760324581803f05421fda118cb410026235c01b85df035a08c432181fb0072251c1858783114222b445489fd0ff220745a68bed165a08de56b89c30c5908c65a0801312ba177c0d681d503ea25d450084c300aa10dc04e81b503a61d14367864d013f03ec04f848d02c20de44a383cd15d22cb204fc50909f214fc24a8b8d0e36251a04ec1d512ea10dc5a08013035a02bc1bc83cd10421fe404e802f835a02bc06c80bf03ea28042ef8039005e2e32022c2b508b2027c0718d27008a030a117c0cd01a2025201fc5df035a02bc1b881f303ee00fa04fc3f30a62032404f8094832701640ea8193021e116c553823d03bd08ae0de8c9884530c7c08f8146800b2b8c00240ed81da00120c4c1890009089e546800484470a0c002415b82b60012110c2770009087e12c80048437093c00240138026001210bc4110009084e52b8004842320ec00241f383e600120edc1db0009083e368800483af075c0024207915e0012102c7a7000907fe333800483f7279400241f987ca00120fac9ab0009058e0b1800483a7074c00241f1923e00120f7c4ed000907ae12f800483cf08a4002410b8216001203ac075000907864e6800483bf2ac400241d5870200120e8c9230009006e00d8004839b232c00241cb88ee00120e4c25b0009071e4d38004838b2e1400241c196d200120d8ca79000906b62d08004834b291c0024009801200120d0ca1f0009065630a8004832723640024191930200120c7c8c70009062e50c8004830f1edc002417f8c2600120b5c925000905a651b800482c32d6c002415d878600120acc94b0009054e3c380048147028c0024149962200120a0ca45000903ce0798004826b08c4002413386ae0012095c9010009048e4668004822b0654002410f9556001200ec01d1855043600e8c0e820f00743ca4105803a167a07fc661000903f62e7800481eb0e6c00240f1803a0e32077c3a10009036e334800481b30e7400240cd87460012065c5cb000902fe2e68004815f174400240938ba60012047c5a5000901fe2d1800480d70e4c0024059872e001202bc6210009013630e8004808b05a4216403f8f82139c2fd403d969a0c4447f866d0a4a191c066403b963203e4506814500de02e403d80791322295443c82b5022900e622d8a96805f00142d089ab011e063c1e187450bce1b3a00ec5af000b001c0228007007e01640838059000e0b5402c807f00ae001400e80d911ae04ac47881b112ea00bc02c807f040600e402b80070076269407f8623003a235c00280d902ea00f44c683bb09721554057833f0e26078c40488b9034a17ac5c6873f02460fcc321804d00d62f9a01ec3bd00ae007406c807f0c06071401b80050922116437484c7007a190c0498947125e1c1c1d487ee8077016403f80d9038a001400e864d00ad00be003805905aa001c02c8a5311ae01642ef80d90072015c03f81c5000a0074077864d134a06c44ba803b131a12e42aa80af012600bc33540af80b201fc06c860d00ae007401c800502ea071401b892f128e1fbc3fb87f506120aa415d87fb13fa21744df805106722fb44d68c050219024e01c800701fe0ac419f8713122a202445c81a5126d00be0778057003a001401c800700fe03640e2803b0c1a03fc0ba803f09d6) (ReplayFast.packedGroup 6 0x2c49f80030ed6121418b8023077e24d2008c011018e000a008c003000200d4008876a806b0b7c0014011800600042428019000600d4008800b009223cc4bb8039036224641d587528093127446f4011806a000c00c800105ba06c41d5800b009223cc46e858911ce145c37d84bd086e314c4a3801103b605ac0c583790c8602ec1e24049927e000c00086fb1a92251c00881db02d634ac0c5401181f2000c0bf8011016a036c03e83ed03e202ac08d8413028d00d601a800b11be127449f4039842a000a01ac003000205fc0d68087018a03e400580111766352449f401785ba000a008c00302fe06b400882b9056e0dc41b980348023000c36d81ad002209bc19480168023000c0bf81ad00221c6c38e8163095a0dc401ac21b1491004600186db02722a42005c0191265000e005860f0005002e4ae893d05a6002c49e87d3052a06f400c8203130606b447884bf00220c4c0c686f70a3205d43a681950fee1fd40e5805100962af43c4883d0fd6190c042815117b62294121815506da08743ce40118032260c47884bf127a1f4c0058003052a06f400d832d002225d411580390fae190c2bd81b68023000c196849b001624f401a805b002100d600d82b1016d00460ca8019130623c425f893d0fa6002c0de81ad058a1fbc3fb883d180600440e58c43006a2632008c841077a000c00d80370032260c4b585090a2a1cfc01a898d0aaa018c654400b8006183c4ae8a25000624f43e98019130623c40058049161a25d2005c019130623c425f893d000607ac28481ff001600cc4f58010801707ac1688019130612fc284893d0fa625d40058611086e015410380f306f232ea008c1ad032a068406581b506f22f74160400392ba26940018011144a0c5449e87d3037a25d45bc88f080232574512808109be24f43e9800312ea23c402a80191306130404089a50df6024c19b833f1322251c04582a90616273c58b87ef0fee1fec55e883d05da0bbc14280f7002202b405085230592342414d8423044a0db2050c11102f9024e001897511e200644c184c1134a1f9c4d280191306000c4ba88f1098224f43e98081006e25ac46b800d128e0aa418589cf0fde1fdc3fa89b90ff627f455e883d0f0a229c142801118a60ce43c185210c8e184430b80a0801b283407c813b101207ec5c6853b00fa051c006813d037502064ae8a25134a00644c18517000625d449e87d311e225740608055128e0cfc0c088090102118c3cc816702de04ec0308b8c8103257449e89a50182251c19f818110120ac43e9800312ea23c402a8019130612f428b85df035a09143f3813b03f62e34055807d03121eac3eb80f701ae295416781e5010203bc209813506e1020606580af0bfa09f2030c181067e0ac434081e3024e04bc08d887700ee03b406a40038102269404980cf0d8a01844ae80a5128e137c00c8b031372229c3fb883d0fde27f41858701055201844788195077a00dc4c1896b151e191c32a80ff0b6a10bc1f5898d101a113c510889501e2000c0824093934a024c067c93d0fa606f4030895d02ae137a049c93d003225740ca8983035a031450080930a4614e40c080b6812706b449e85df032a031450086cf089a01844ae8093128e281426f893d0fa6006458189b9114e1fd43c287ef13fa1fec18582a911e200dc4c1896b11ae2a3c24085b5111e330419c8643085e044c39a81a1020e01440da819f0411031607a81db01f9030600c8d491305024e07c813b033a078c0fd811b0126212a030c0c500c21b1406040c591e2006424e8982818300644c180a5017b35244a340a5927a177c0d68a97058e07ec0b48b8c80c306b449e8019032a260c28b806111e212fc4ae85df0d9e1134583883f0ff22c0c4a380b7063e02940c040b7867e06b42ef86cf032a00644e3810314e2063c48d810a80c3280415880f5128e032c3218406809307040ca85df003206b40ff876903d6069411080cf153a077a005c32d03ce150c29981ff018a177c00c800b056a005c03081df01e602f406080b717fe0d940a185e90091003e095800e827f0ad410380ae827b0994018811b01a9024e07a81db012504ee158833f063e052a09ac11b028d02d600c81ad016904a61518343001903fe0d684cd13ed033e27b8128818b006c062873e819b0c4c0e740c5803206b40d2841302a502ee61f8726816b074c0a0409f81f21c7408f813f018a050a04ec1c50a89021e06d816880d701ac0494023806a008a031c297076219dc4a0404984a2087a01ac1ad032a04ea011c6e5035a06541da8a830341006600c81d9004500be2a0832f03cd008e4ae893d05a6006600c800100461d9c00c40238032000416a80190002121400c8001004600bc32182dd00921bec18a8729115a1fe40318035128d018e55b89028093196400040398c2234b201ac17f000206b401a835f06b606a43d282a7057229b41fa81b5019a03f201ac67101b205ac0da8156805f008c00c86db02fe06b40ea818b03e200d410a81dd1506068c0d383b703921bd422c89c102ba18ec29484e709f213fc5118087195a129a011c01902fe1b6c00081ad0046036c07f82dd042e00e4017815d0e3a05ac2568a828073008c49f8b35128e000416e86430ed600dc3c1830b114222b445488c5125224b448187fb13fa1fe440e86110672)) (q (ReplayFast.packedGroup 6 0x32a00ac08f03a602fa008c0010dd211641dc822f012a21e406c8a9d008a038c693800b0a02030a004c657062a316a001c0090ece000a004ca2500121da400140098006126c0048011002a2634478898302ea0d9a00ac00100220024001801b065a24f446b896b131a1f4c4c18b310aaa113c33d8015002606f439f850908e206dc41a885705b615f200ac001000619ec227803303d6251c284870719be11c2008c0090006124449e86e90ede1f4c4c182030022005c19a8015064e218200bc0010a3205d425f896b11ae0b6c21a87a9106a215400e8085174a202c61a879f01bd00560008519097e0cd40f6885701ae2a8403487f28023000425f87d312d6235c001801b065a19ec3038011037a0a54009873f0a1206dc43a87d710ae2224145820b037e1a840f482db08aa20d404b401380021f4c303810f040a04ec449805b0662251a008c00100061ba400d81ff03d614cc2a182d1001608840088a0107ea07cc277823480231ba400d83d680130004001893d0012235c4b5898d11e21f4c2aa84b9002205d400989f90b06142416d81eb0fde1bda009c0010c0e12e42aa867b10aa21844fe89e30d121e2c54a8c5d03d203740b987070f25004600087d3005e00f414a8643021e280c09d8b7c8013016400d84590266084c37484c70a5e14f4021800b095a1b3c07980310795000e004876b134a289400484df000200440048003077a1b4c37d801311ae25ac4788983062e2d5445088ad138a27f43fc8bb90c922d040af8607002e2e0c5c086b51006007c19e40138022000c29189828023002426f800100260eec0048b41039a000c37d80150a1214d40084015800213540e6805903de064422e80d300520f7c22083f904460c641954013801213540e6800308b2089c26f86fb026614245a08011862e1cac62988ad0ff21bdc5c68947127a060400c400980120b7c008865900110046001800900260c5c16a80108027000418b80370a3e004c1d581fd090a2d546ad88ad10ea1fe415f86b50c0e19ec2ed401385ba028a004ca25134a0024001869111e2263425c8401127a00041a584650a3e0a4c62987ab128e322c23180d706be06aa004c9a50006002418b88f1048a260a004c0031682002437b89b9114e01ca004c0010006084c49e86e91682004c4b588d7026607444a382b1067e06045a8854907f60024231810905fa02cc09240098002147c18b8d5b116600dc47e867b115a026c3fc80528007000c16f80030ed6000c00484848023237c12289328013000c32c80010012000c00883bb002a000418a86fb0cf6195c39488a113fa3174475849d12f90056026805909b6028c0a4805f00ea01741f783f10a7e04da008c001062a0d7c16e835b00220cac46e849d1219004602c83c704260744051853f0a6203440648947095a06a41b9400980060b5449f836500060b541ad80030022012402889470406015c0008003002203e402680090776012c00a8b470a8a2d4436580c5119d0056001801101f2013400a81c70056003c06a8883023605c2015c02d0e3a02ca00ac077028a01bc08d811f00f600140b1804114690026001801101f2013436e810b0056002401a8015094e13d42a2842d15ee04ac0418040802b013401c400981f20be4119810b002a129c00484a8805727ec08b811f085a129a004c0f900c2071c00484ad085a01f40cb400981f200ac28084ff00120bf2030c14500de046c03d837280af1bd400140519a9224ca025c0f910ee04a408b803505f203ac124816d09ea0272024c00305aa06140014039816232b406a808301ea00a4095844b07cd00d607c8143013e01f42a24015828e051403d84568023013402c84db002a028c008805e802b000402c804d07760e941e382130a7e14c406880c90016058c1b94003944a000400189a5002a0c545a0832b09bd0056478896b11ae0ef400a8983168222dc006894709be005e0008b031372229c3fb883d06160aa430380370df6314c1c2822d0a2214843fd89fd0fae12043248cc1022610bc30b880d10a204340d9400d867e003200ac05909aa2944108848f002a121a001ca25002e000c05e89a4802f000c00b89a5093a23c2016c11f063e08a40168144802f0c7c0018467002e0cfc09d880903f62e3405580610aca118a00bc2e5063e015c14f81d7002203840ac8b8d0e3a047c00b834100e1005e0008057040225c410c812100ba212a001c003130500460eb805701b601aa001c691002e26943e98003002206f418a801311e225ac16287f513721e143f5881d114e195c14a889d037e33042868823048d000e3e980fb0426000c18a81bd006a142429f8531171a127c00087d3067e1c6c011832b08c900d63e98003037a03ec1098059006a28744a3400381f6016407c80030a1214fc29881fb171a01fc11183f5015e04fc13781b5093d00d619f848d02c21afc011c001063e078c05c81aa80330cfc40440178d220b92008c08f00b203e40e98187015e14c4321806d01d1002e36186cb00fe2ca2001c48d0d7e12342fc86c90d8a116c3a281f50446036c59440018006000400187670006000400182d5001600d400c800300220b740d883ab0ed6005c01188f312ee24645c78b9b1509008e001876b006a0c5c12288de802f004400c898512de23a4486851f02ea216a005c011002e) (ReplayFast.packedGroup 5 0x7000a121400282df00021dac00240018002000c30284370cf6002400280370ece003c47188bd11e623a437d800d097a145c47d82dd1426191c46e85590aa2354c30b842f10f61f244438889112226f44e5885d174a23f4526800b18ea05ec0278383011a009a007c0050006002416a800f01320012007c0010986001430284370cf600dc37d800d05ba240c02a8933106e145c47d8a130c8e231400084c30cf6354c0cc888910f5000e00282d5000624b2004c00505aa00040018005077200245f1400d80021bec14786551152207465e400b800219ec4e289fd0516026c40240098dba11642648043195e1222002c00909be28940048601000223c449e87d3000625d44b588d7001200ec002898302ce1304006894706162c0c629822d12ae26e429087d7111222cc4538cc100cd0016000867b0df623c400189750fa601545a2803712d6235c1dc80050ef621d440c88b30e9215340cd898d075a12ec0088898800b0004506846700061f4c101862711e225d402a8b4512d6235c07c800b131a12ec2ad800f019203ec068800503a603f40b18379027600844a3830b0049003e0078a5108ce25ac03781bb028a01e403d89471402004c5c6862b02b2060c0da841c8027047408c83f303e60222005c0f90006131422c800b01ca21da008cbb70666011c2f1400f8256045409880c907d9002e00083b9098a116452882270f0205e409183f90ac6029c17986bb0a0d0026512800909360004478800312ea181400489a5127a1f4c0058657052a06f4696400b8002000c4ba843711e204043e9800f0406189c4b588d70016251c154830b002222ac3fb809119822b5c15e8c75100d004600088f11a92260c4ba84370202003c101862700aa181440f83cd06f2053c3c18b0f0c86142400a80fb0129003e14988571475002e00080f908ca0d2c0018463056204ec0d58681101222e4011812701ce003c071812d10ee01e403283ed088e02a2004ca25000219ec004800312ea12f42b2801b11e2002c066832d127a1f4c009822b037a1cfc61c87d68017000c4ba846700162c345a0400b800207ac0ff800305a2150c03f81530c4e0a7c0eb820f084e0782004c983127a0b4c0008009003624f400188f112ea2d04101882b007e263469a818d02b6150400840099306000449e80030772002467a8a808013000400186910c4e242449e89a511e225d45a0882b1a6a002447e87b1145d0026000867b0df6000c4ba8437001220ac4c6800b0c8607ec62d813b1479002e00086e907720054008853f0a62002c021401181f60042005c00b08fe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h27 h32 h56 h58 h60 h92 h122 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u37 Z1909 37),Z2650⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3803,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2156,Z2832⟩,⟨⟨(R u92 Z588 92),Z3980,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1498,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,Z1726,(R Z2459 u64 64),Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R u37 (R u7 Z1962 7) 37),Z2689⟩,⟨⟨(R u71 Z366 71),Z3873,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2205,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z637,Z4011,Z637,Z637⟩,Z1530,Z2346,Z3158⟩,⟨⟨Z833,(R Z4159 u60 60),Z833,Z833⟩,Z1757,(R u121 Z2516 121),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,Z2048,Z2748⟩,⟨⟨(R u65 Z431 65),Z3898,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z2238,(R u121 Z2938 121)⟩,⟨⟨Z697,(R Z4049 u27 27),Z697,Z697⟩,Z1581,Z2374,Z3211⟩,⟨Z877,Z1822,Z2574,Z3454⟩⟩,⟨⟨⟨Z188,Z3764,Z188,Z188⟩,Z1126,(R u121 Z2106 121),Z2786⟩,⟨⟨Z529,(R Z3945 u32 32),Z529,Z529⟩,(R u92 Z1440 92),Z2266,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z733 71),(R Z4078 u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u92 Z1649 92),Z2406,(R u128 Z3297 128)⟩,⟨(R Z914 u90 90),Z1867,Z2619,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z991 u28 28),(R u37 Z1914 37),Z2657⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3827,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R Z2166 u122 122),(R Z2855 u120 120)⟩,⟨⟨Z603,Z3987,Z603,Z603⟩,(R u26 Z1506 26),Z2329,(R u57 Z3123 57)⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,Z1732,(R u128 Z2469 128),Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R Z2699 u120 120)⟩,⟨⟨Z386,Z3877,Z386,Z386⟩,(R u57 (R u26 Z1242 26) 57),Z2220,(R u57 Z2921 57)⟩,⟨⟨Z652,(R Z4036 u27 27),Z652,Z652⟩,Z1540,Z2353,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z847 65),Z4167,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1763,(R u121 Z2529 121),Z3432⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z1103,(R Z2060 u120 120),(R u56 Z2757 56)⟩,⟨⟨Z473,(R Z3909 u32 32),Z473,Z473⟩,(R u92 Z1370 92),Z2252,(R u121 Z2942 121)⟩,⟨⟨Z703,(R Z4065 u32 32),Z703,Z703⟩,Z1585,Z2379,(R Z3232 u64 64)⟩,⟨(R u26 Z881 26),Z1842,Z2586,Z3470⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,(R u7 Z1135 7),Z2118,Z2798⟩,⟨⟨Z541,Z3951,Z541,Z541⟩,Z1447,Z2274,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z746 71),Z4091,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2420,(R u128 Z3306 128)⟩,⟨Z924,(R u37 Z1875 37),Z2627,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z996 u28 28),(R u101 Z1934 101),(R u56 Z2666 56)⟩,⟨⟨(R u7 Z339 7),Z3831,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1189 56),Z2170,(R u56 Z2862 56)⟩,⟨⟨(R Z621 u5 5),Z3992,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1510,Z2335,(R u121 Z3137 121)⟩,⟨⟨Z803,Z4147,Z803,Z803⟩,Z1749,Z2483,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1053,Z2011,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1274 121),Z2224,(R u57 Z2925 57)⟩,⟨⟨(R Z678 u10 10),(R Z4040 u27 27),(R Z678 u10 10),(R Z678 u10 10)⟩,(R Z1548 u90 90),Z2362,(R u128 Z3186 128)⟩,⟨(R u65 Z856 65),Z1788,Z2547,Z3437⟩⟩,⟨⟨⟨Z158,Z3752,Z158,Z158⟩,Z1108,(R u57 Z2070 57),(R u56 Z2765 56)⟩,⟨⟨Z484,Z3920,Z484,Z484⟩,(R u92 Z1425 92),Z2257,Z2999⟩,⟨⟨(R u7 Z713 7),(R Z4069 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1592,Z2385,(R Z3236 u64 64)⟩,⟨Z894,Z1848,(R Z2592 u122 122),Z3501⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3783,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R (R Z2140 u10 10) u58 58),(R Z2803 u120 120)⟩,⟨⟨Z551,(R Z3957 u60 60),Z551,Z551⟩,Z1472,(R u37 Z2287 37),(R u128 Z3095 128)⟩,⟨⟨Z765,Z4107,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),Z2433,(R u128 (R Z3316 u120 120) 128)⟩,⟨Z950,(R u101 Z1892 101),Z2641,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,(R u101 Z1939 101),Z2681⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1201 56),Z2193,(R u56 Z2875 56)⟩,⟨⟨Z629,Z3997,Z629,Z629⟩,Z1520,Z2342,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z814 1),Z4152,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1753,(R u57 Z2497 57),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1064,Z2029,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),Z2230,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z684,(R Z4044 u27 27),Z684,Z684⟩,Z1568,Z2368,(R u128 Z3198 128)⟩,⟨Z868,Z1814,(R Z2563 u58 58),Z3445⟩⟩,⟨⟨⟨Z180,Z3760,Z180,Z180⟩,Z1120,(R u121 Z2093 121),(R u56 Z2769 56)⟩,⟨⟨Z494,(R Z3934 u60 60),Z494,Z494⟩,(R u92 Z1430 92),Z2262,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z720 7),(R Z4073 u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u92 Z1638 92),Z2392,Z3263⟩,⟨Z906,Z1858,Z2614,Z3510⟩⟩,⟨⟨⟨Z287,Z3789,Z287,Z287⟩,(R u71 Z1158 71),Z2148,(R u56 Z2810 56)⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z3965 u32 32),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1494,(R u101 Z2310 101),Z3105⟩,⟨⟨Z776,(R Z4126 u60 60),Z776,Z776⟩,Z1712,Z2444,Z3321⟩,⟨Z961,(R u101 (R Z1904 u69 69) 101),Z2645,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u37 Z1910 37),Z2651⟩,⟨⟨(R u71 Z320 71),Z3820,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2158,Z2843⟩,⟨⟨Z594,(R Z3982 u27 27),Z594,Z594⟩,Z1499,(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨⟨Z794,(R Z4137 u60 60),Z794,Z794⟩,Z1727,(R Z2460 u64 64),Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3874,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,Z2217,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z644,(R Z4014 u60 60),Z644,Z644⟩,Z1534,Z2348,Z3167⟩,⟨⟨(R u65 Z840 65),Z4160,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1758,(R u121 Z2519 121),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1098,Z2050,Z2753⟩,⟨⟨Z436,Z3899,Z436,Z436⟩,(R (R u26 (R Z1313 u10 10) 26) u58 58),Z2241,(R u121 Z2939 121)⟩,⟨⟨Z699,(R Z4050 u32 32),Z699,Z699⟩,Z1582,Z2375,Z3225⟩,⟨(R u26 Z878 26),Z1831,Z2577,Z3456⟩⟩,⟨⟨⟨Z189,Z3769,Z189,Z189⟩,Z1127,(R u121 Z2109 121),Z2788⟩,⟨⟨Z535,Z3946,Z535,Z535⟩,(R u92 (R Z1441 u90 90) 92),Z2268,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z739 71),Z4080,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u128 (R u92 Z1650 92) 128),Z2409,(R u128 Z3300 128)⟩,⟨(R Z916 u90 90),Z1868,Z2620,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z992 u28 28),Z1931,(R u56 Z2659 56)⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,Z1177,(R Z2167 u122 122),(R Z2856 u120 120)⟩,⟨⟨Z605,Z3988,Z605,Z605⟩,(R u26 Z1507 26),Z2330,(R u57 Z3124 57)⟩,⟨⟨Z798,Z4142,Z798,Z798⟩,Z1734,(R u128 Z2471 128),Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),Z2700⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,(R u57 (R u26 Z1244 26) 57),Z2221,(R u57 Z2922 57)⟩,⟨⟨(R Z674 u10 10),(R Z4037 u27 27),(R Z674 u10 10),(R Z674 u10 10)⟩,Z1541,Z2356,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z849 65),Z1765,(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨Z155,Z3733,Z155,Z155⟩,Z1105,(R Z2061 u120 120),Z2760⟩,⟨⟨Z477,(R Z3910 u32 32),Z477,Z477⟩,(R u92 Z1372 92),Z2253,(R u121 Z2943 121)⟩,⟨⟨Z704,(R Z4066 u32 32),Z704,Z704⟩,Z1586,Z2380,(R Z3233 u64 64)⟩,⟨(R u26 Z882 26),Z1843,(R Z2588 u122 122),Z3475⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,(R u7 Z1137 7),Z2122,Z2799⟩,⟨⟨Z543,Z3952,Z543,Z543⟩,Z1449,Z2276,Z3050⟩,⟨⟨(R u71 Z749 71),(R Z4097 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2427,(R u128 Z3309 128)⟩,⟨(R Z943 u27 27),(R u37 (R Z1888 u5 5) 37),Z2630,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z998 92),(R u101 Z1936 101),Z2675⟩,⟨⟨(R u7 Z340 7),Z3832,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,Z2175,(R u56 Z2863 56)⟩,⟨⟨(R Z625 u5 5),Z3993,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u26 Z1517 26),Z2339,(R u121 Z3138 121)⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,Z1750,Z2488,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,(R u56 Z2023 56),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1276 121),Z2225,(R u57 Z2926 57)⟩,⟨⟨Z680,(R Z4041 u27 27),Z680,Z680⟩,(R Z1549 u90 90),Z2365,(R u128 Z3187 128)⟩,⟨Z859,Z1791,Z2557,Z3439⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z1109,(R u57 Z2074 57),(R u56 Z2766 56)⟩,⟨⟨(R Z487 u90 90),Z3924,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u92 Z1426 92),Z2258,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z714 7),(R Z4070 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1594,Z2386,(R u128 Z3245 128)⟩,⟨Z897,Z1849,(R Z2593 u122 122),Z3506⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3784,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),(R (R Z2141 u10 10) u58 58),Z2806⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3958,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1489,Z2299,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z769,Z4108,Z769,Z769⟩,(R u101 (R u65 Z1698 65) 101),Z2434,Z3317⟩,⟨Z954,(R u101 Z1898 101),Z2642,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3654,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R u101 Z1940 101),Z2682⟩,⟨⟨(R u71 Z361 71),Z3861,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1209,Z2194,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z631,Z3998,Z631,Z631⟩,(R Z1524 u32 32),Z2343,(R u121 Z3149 121)⟩,⟨⟨(R u1 Z817 1),Z4153,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1754,(R u57 Z2499 57),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u56 Z2030 56),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u26 (R Z1309 u10 10) 26) u28 28),Z2232,(R u121 Z2935 121)⟩,⟨⟨Z685,(R Z4045 u27 27),Z685,Z685⟩,Z1569,Z2370,(R u128 Z3199 128)⟩,⟨(R u26 Z873 26),Z1817,(R Z2565 u58 58),Z3449⟩⟩,⟨⟨⟨Z182,Z3761,Z182,Z182⟩,Z1121,(R u121 Z2096 121),Z2771⟩,⟨⟨Z497,Z3938,Z497,Z497⟩,(R u92 Z1437 92),Z2263,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z722 7),(R Z4074 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u128 (R u92 Z1639 92) 128),Z2394,(R u128 Z3291 128)⟩,⟨Z909,Z1861,Z2615,Z3512⟩⟩,⟨⟨⟨Z290,Z3791,Z290,Z290⟩,(R u71 Z1163 71),Z2150,(R u56 Z2811 56)⟩,⟨⟨(R u92 Z575 92),Z3967,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1495,(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨(R Z779 u32 32),(R Z4127 u60 60),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1723,Z2450,Z3322⟩,⟨Z964,Z1905,Z2646,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,(R u37 Z1912 37),(R u56 Z2653 56)⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2161,Z2845⟩,⟨⟨Z599,(R Z3984 u32 32),Z599,Z599⟩,Z1500,(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z795,Z4138,Z795,Z795⟩,Z1728,(R Z2461 u64 64),Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1034,(R u37 (R u7 Z1973 7) 37),(R Z2696 u120 120)⟩,⟨⟨(R u71 Z368 71),Z3875,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1233 u120 120),Z2218,(R u57 Z2919 57)⟩,⟨⟨(R Z647 u69 69),(R Z4034 u27 27),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1535,Z2349,Z3178⟩,⟨⟨(R u65 Z843 65),(R Z4165 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1760,(R u121 Z2523 121),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1099,Z2055,(R u56 Z2754 56)⟩,⟨⟨Z467,(R Z3905 u27 27),Z467,Z467⟩,(R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58),Z2250,(R u121 Z2940 121)⟩,⟨⟨Z701,Z4059,Z701,Z701⟩,Z1583,Z2376,Z3226⟩,⟨(R u26 Z879 26),Z1839,Z2580,Z3458⟩⟩,⟨⟨⟨Z191,Z3773,Z191,Z191⟩,Z1128,Z2112,Z2796⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,(R u92 (R Z1444 u90 90) 92),Z2269,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z742 71),Z4088,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u128 (R u92 Z1651 92) 128),Z2412,(R u128 Z3302 128)⟩,⟨Z917,Z1869,Z2624,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z994 u28 28),(R u101 Z1932 101),(R u56 Z2660 56)⟩,⟨⟨(R u7 Z336 7),Z3829,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1182,(R Z2168 u122 122),(R Z2857 u120 120)⟩,⟨⟨Z609,Z3990,Z609,Z609⟩,Z1508,Z2332,(R u121 Z3132 121)⟩,⟨⟨Z799,(R Z4144 u60 60),Z799,Z799⟩,Z1735,(R u128 Z2475 128),Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z398 1),Z3879,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u26 Z1245 26) 57),Z2222,(R u57 Z2923 57)⟩,⟨⟨(R Z675 u10 10),(R Z4038 u27 27),(R Z675 u10 10),(R Z675 u10 10)⟩,Z1542,Z2359,(R Z3183 u58 58)⟩,⟨(R u65 Z851 65),Z1773,Z2537,Z3434⟩⟩,⟨⟨⟨Z156,Z3738,Z156,Z156⟩,Z1106,Z2064,Z2762⟩,⟨⟨Z479,Z3914,Z479,Z479⟩,(R u92 Z1375 92),Z2254,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z707 7),(R Z4067 u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1590,Z2382,(R Z3234 u64 64)⟩,⟨(R u26 Z884 26),Z1844,(R Z2589 u122 122),Z3477⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,(R u7 Z1139 7),Z2128,(R Z2800 u120 120)⟩,⟨⟨Z545,Z3953,Z545,Z545⟩,Z1469,(R u37 Z2278 37),(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨Z754,(R Z4098 u60 60),Z754,Z754⟩,(R u37 (R u1 Z1677 1) 37),Z2430,(R u128 (R Z3311 u120 120) 128)⟩,⟨Z944,(R u101 Z1890 101),Z2636,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1001 92),(R u101 Z1937 101),Z2676⟩,⟨⟨(R u7 Z341 7),Z3833,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1195 56),Z2190,(R u56 Z2869 56)⟩,⟨⟨Z626,Z3994,Z626,Z626⟩,(R u26 Z1518 26),Z2340,(R u121 Z3142 121)⟩,⟨⟨Z809,(R Z4150 u60 60),Z809,Z809⟩,Z1751,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,(R u56 Z2025 56),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1277 121),Z2227,(R u57 Z2927 57)⟩,⟨⟨Z682,(R Z4042 u27 27),Z682,Z682⟩,(R Z1552 u90 90),Z2366,Z3192⟩,⟨Z864,Z1799,Z2560,Z3441⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,Z1112,(R u57 Z2076 57),(R u56 Z2767 56)⟩,⟨⟨(R Z490 u90 90),Z3926,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 Z1427 92),Z2260,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z716 7),(R Z4071 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1595,Z2388,(R u128 Z3246 128)⟩,⟨Z902,Z1850,Z2594,Z3508⟩⟩,⟨⟨⟨Z284,Z3786,Z284,Z284⟩,(R u7 Z1148 7),(R (R Z2142 u10 10) u58 58),(R u56 Z2807 56)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z3959,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1490,(R u101 Z2304 101),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z771,(R Z4111 u60 60),Z771,Z771⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3318⟩,⟨Z956,(R u101 Z1899 101),Z2643,Z3568⟩⟩⟩,⟨⟨⟨⟨Z35,Z3656,Z35,Z35⟩,Z1024,(R u101 Z1941 101),Z2687⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1210,Z2195,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z632,(R Z4000 u27 27),Z632,Z632⟩,Z1528,Z2344,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z823 1),(R Z4155 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1755,(R u57 Z2503 57),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R u56 Z2031 56),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z428 65),Z3895,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2234,(R u121 Z2936 121)⟩,⟨⟨Z687,(R (R Z4047 u27 27) u60 60),Z687,Z687⟩,(R (R Z1574 u27 27) u32 32),Z2372,(R u128 Z3200 128)⟩,⟨(R u26 Z875 26),Z1818,(R Z2566 u58 58),Z3451⟩⟩,⟨⟨⟨Z183,Z3762,Z183,Z183⟩,Z1123,(R u121 Z2100 121),Z2772⟩,⟨⟨Z500,Z3940,Z500,Z500⟩,(R u92 Z1438 92),Z2264,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4076 u32 32) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u128 Z1642 128),Z2401,(R u128 Z3294 128)⟩,⟨(R Z911 u90 90),Z1865,Z2616,Z3514⟩⟩,⟨⟨⟨Z293,Z3792,Z293,Z293⟩,(R u71 Z1165 71),Z2152,(R u56 Z2813 56)⟩,⟨⟨(R u92 Z578 92),Z3970,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1496,(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨⟨(R Z782 u32 32),Z4132,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1724,(R Z2456 u64 64),Z3324⟩,⟨Z966,(R u37 Z1906 37),Z2647,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R u37 Z1913 37),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z330 71),Z3826,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R Z2164 u122 122),(R Z2853 u120 120)⟩,⟨⟨Z602,Z3985,Z602,Z602⟩,(R u26 Z1505 26),Z2325,(R u57 Z3118 57)⟩,⟨⟨Z796,Z4140,Z796,Z796⟩,Z1729,(R u128 Z2464 128),Z3336⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3665,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1974 7) 37),(R Z2698 u120 120)⟩,⟨⟨(R u71 Z370 71),Z3876,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1235,Z2219,(R u57 Z2920 57)⟩,⟨⟨(R Z651 u69 69),(R (R Z4035 u27 27) u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1536,Z2351,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z845 65),(R Z4166 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1761,(R u121 Z2525 121),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1102,(R Z2058 u120 120),(R u56 Z2755 56)⟩,⟨⟨Z470,(R Z3906 u27 27),Z470,Z470⟩,(R u92 Z1369 92),Z2251,(R u121 Z2941 121)⟩,⟨⟨Z702,(R Z4062 u60 60),Z702,Z702⟩,Z1584,Z2377,Z3231⟩,⟨Z880,Z1841,Z2583,Z3469⟩⟩,⟨⟨⟨Z192,Z3775,Z192,Z192⟩,Z1129,Z2117,Z2797⟩,⟨⟨Z540,Z3948,Z540,Z540⟩,(R u92 (R Z1446 u90 90) 92),Z2272,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z745 71),Z4090,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u128 Z1652 128),Z2415,(R u128 Z3303 128)⟩,⟨Z921,Z1870,Z2625,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z995 u28 28),(R u101 Z1933 101),Z2663⟩,⟨⟨(R u7 Z338 7),Z3830,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1186 56),(R Z2169 u122 122),(R u56 Z2860 56)⟩,⟨⟨Z612,Z3991,Z612,Z612⟩,Z1509,Z2333,(R u121 Z3136 121)⟩,⟨⟨Z800,Z4145,Z800,Z800⟩,Z1737,(R u128 Z2481 128),Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z2722⟩,⟨⟨(R Z410 u10 10),Z3880,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u57 Z1253 57),Z2223,(R u57 Z2924 57)⟩,⟨⟨(R Z677 u10 10),(R Z4039 u27 27),(R Z677 u10 10),(R Z677 u10 10)⟩,Z1546,Z2361,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z854 65),Z1787,Z2541,Z3436⟩⟩,⟨⟨⟨Z157,Z3746,Z157,Z157⟩,Z1107,(R u57 Z2067 57),(R u56 Z2764 56)⟩,⟨⟨Z481,Z3916,Z481,Z481⟩,Z1393,Z2255,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z710 7),(R Z4068 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1591,Z2383,(R Z3235 u64 64)⟩,⟨Z891,Z1846,(R Z2591 u122 122),Z3500⟩⟩,⟨⟨⟨Z267,Z3782,Z267,Z267⟩,(R u7 Z1143 7),(R Z2138 u58 58),(R Z2802 u120 120)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,Z1470,(R u37 Z2281 37),(R u92 Z3088 92)⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,(R u37 (R u1 Z1678 1) 37),Z2432,(R u128 (R Z3314 u120 120) 128)⟩,⟨Z947,(R u101 Z1891 101),Z2639,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1011 92),(R u101 Z1938 101),Z2677⟩,⟨⟨(R u7 Z342 7),Z3837,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1198 56),Z2191,(R u56 Z2871 56)⟩,⟨⟨Z628,(R Z3996 u60 60),Z628,Z628⟩,(R u26 Z1519 26),Z2341,(R u121 Z3143 121)⟩,⟨⟨Z811,Z4151,Z811,Z811⟩,Z1752,(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,Z1058,(R u56 Z2028 56),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1279 121),Z2228,(R u57 Z2928 57)⟩,⟨⟨Z683,(R Z4043 u27 27),Z683,Z683⟩,Z1553,Z2367,Z3193⟩,⟨(R u26 Z866 26),Z1813,(R Z2562 u58 58),Z3443⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,Z1115,Z2086,(R u56 Z2768 56)⟩,⟨⟨Z493,(R Z3933 u60 60),Z493,Z493⟩,(R u92 Z1429 92),Z2261,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z719 7),(R Z4072 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1604,Z2389,(R u128 Z3247 128)⟩,⟨Z903,Z1854,Z2606,Z3509⟩⟩,⟨⟨⟨Z285,Z3787,Z285,Z285⟩,(R u7 Z1149 7),(R (R Z2143 u10 10) u58 58),(R u56 Z2808 56)⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z3963 u27 27),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,Z1493,(R u101 Z2307 101),(R u92 Z3098 92)⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,(R u101 (R u65 Z1704 65) 101),Z2439,Z3319⟩,⟨Z958,(R u101 Z1901 101),Z2644,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,Z1957,Z2688⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1219,Z2198,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z635,(R Z4002 u32 32),Z635,Z635⟩,Z1529,Z2345,Z3155⟩,⟨⟨(R u1 Z827 1),Z4156,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1756,Z2511,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),Z2033,(R u101 Z2746 101)⟩,⟨⟨(R u65 Z430 65),Z3896,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58),Z2236,(R u121 Z2937 121)⟩,⟨⟨Z688,(R Z4048 u27 27),Z688,Z688⟩,Z1580,Z2373,(R Z3209 u122 122)⟩,⟨Z876,Z1819,(R Z2567 u58 58),Z3452⟩⟩,⟨⟨⟨Z186,Z3763,Z186,Z186⟩,Z1124,(R u121 Z2102 121),Z2784⟩,⟨⟨(R Z519 u27 27),(R Z3943 u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 Z1439 92),Z2265,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z725 7),(R Z4077 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u128 (R u92 Z1645 92) 128),Z2404,(R u128 Z3296 128)⟩,⟨(R Z912 u90 90),Z1866,Z2618,Z3515⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3801,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),Z2154,(R u56 Z2815 56)⟩,⟨⟨(R u92 Z586 92),(R Z3977 u60 60),(R u92 Z586 92),(R u92 Z586 92)⟩,Z1497,(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,Z1725,(R Z2458 u64 64),Z3327⟩,⟨Z968,(R u37 Z1907 37),(R u56 Z2648 56),Z3601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
