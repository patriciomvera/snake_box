import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288670247) (lf 14295867589) (lf 17114718443)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 15101206673) (lf 17114816731)) (node (node (lf 120407194837147) (lf 15302516836) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 12839366271999406669900) (lf 3408169)) (node (lf 2617548835) (lf 106115557073053) (lf 125909316706469) (lf 3391859))) (node (node (node (lf 9463472261) (lf 1695900) (lf 9463472261) (lf 9463472261)) (lf 102815948431523) (lf 14027382921) (lf 1007715)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 6241820693) (lf 1720444884832075838)) (node (node (lf 121508719730829) (lf 138552827412566) (lf 121508719730829) (lf 121508719730829)) (lf 106115288703145) (lf 139103053652125) (lf 3359031)) (node (lf 29139809902597) (lf 69823350956063) (lf 1108016365720846502) (lf 3441023))) (node (node (node (lf 84122371432581) (lf 13892911144) (lf 84122371432581) (lf 84122371432581)) (lf 97318390292645) (lf 1925325) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 12885549120) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 999917328870719638) (lf 3195139)) (node (lf 12819112095) (lf 105015911211163) (lf 140202833862871) (lf 3178821)) (node (lf 125905424130181) (lf 140200551866543) (lf 15906726059) (lf 12482723847))) (node (node (node (lf 918828891648401540) (lf 116559775957036) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 13758931085) (lf 16577781975)) (node (node (lf 1677910037) (lf 15033983072) (lf 1677910037) (lf 1677910037)) (lf 1387137825643986964) (lf 6376087579) (lf 3260687)) (node (lf 88521357631641) (lf 68723570860077) (lf 15101321377) (lf 3318163)) (node (lf 96218610196643) (lf 12953575601) (lf 130307900350637) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 101716168335497) (lf 14295801989) (lf 17114718383)) (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 5704933395) (lf 9372081034554964132026)) (node (node (lf 102815008776339) (lf 16913129596) (lf 102815008776339) (lf 102815008776339)) (lf 7010591510958326464662) (lf 139103053766869) (lf 3309867)) (node (lf 11208532131) (lf 139100905906333) (lf 1062975421309026468) (lf 3449251))) (node (node (node (lf 13221601413) (lf 15302099044) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 13960265864) (lf 679987)) (node (node (lf 945853788618670227) (lf 13087752250) (lf 945853788618670227) (lf 945853788618670227)) (lf 11879686289) (lf 120960574963908) (lf 9408965512754617893054)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 864792845495992488) (lf 9298154428528259072156) (lf 3506487)) (node (lf 55528894275589) (lf 69823216672815) (lf 9076870067985174806694) (lf 10200743943))) (node (node (node (lf 92919001391241) (lf 125355600674856) (lf 92919001391241) (lf 92919001391241)) (lf 95119232770189) (lf 1925315) (lf 1728691)) (node (node (lf 100615985504407) (lf 123158187999296) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 6510272597) (lf 3293443)) (node (lf 14966579355) (lf 7010609527555859234970) (lf 8265145767599913156766) (lf 3195211)) (node (lf 125906229436549) (lf 9371810785588751548590) (lf 9224444023324234498218) (lf 1597575))) (node (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (lf 7449485359) (lf 647239) (lf 8523849851)) (node (node (lf 101715631349911) (lf 15436636262) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571364) (lf 14832853147) (lf 3162391)) (node (lf 123705863954585) (lf 68723570810925) (lf 1859683) (lf 3391845)) (node (lf 127005338443943) (lf 12953460897) (lf 15906676909) (lf 17046757502)))) (node (node (node (node (lf 1597587) (lf 11544002604) (lf 1597587) (lf 1597587)) (lf 828759099802173576) (lf 125907840311429) (lf 140203773452463)) (node (node (lf 11879456909) (lf 13087719478) (lf 11879456909) (lf 11879456909)) (lf 11215841098488869093392) (lf 14295916691) (lf 1711436586065559612)) (node (node (lf 981886983952621714) (lf 123159530176596) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651826838) (lf 139103322218709) (lf 3260721)) (node (lf 11476983971) (lf 35738356244535) (lf 1892455) (lf 3391869))) (node (node (node (lf 73735) (lf 94569274638376) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 876621) (lf 2007267)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 134155184283844) (lf 2089153)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 69825498701855) (lf 3440955)) (node (lf 99517413499043) (lf 106115691405471) (lf 827433) (lf 11274616839))) (node (node (node (lf 6198790635083801870468) (lf 98967589650476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915728511117) (lf 6241755205) (lf 16980549813)) (node (node (lf 118208171532435) (lf 139650862661696) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 794709) (lf 3449251)) (node (lf 8191210140627843104918) (lf 9224218816401005428890) (lf 6510338141) (lf 3342667)) (node (lf 8412526037914533249156) (lf 9371806279240076607646) (lf 68726792429645) (lf 14228185172))) (node (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 1695943) (lf 8523833451)) (node (node (lf 101165808427158) (lf 17047249022) (lf 101165808427158) (lf 101165808427158)) (lf 1098981675319574692) (lf 16846119067) (lf 3195163)) (node (lf 106113677893777) (lf 103916399665325) (lf 15772475619) (lf 3178861)) (node (lf 127005875364007) (lf 811075) (lf 139104127590605) (lf 98966247473176)))) (node (node (node (node (lf 2483200005) (lf 12886179904) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 15503909063) (lf 1958065)) (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (lf 106114751783081) (lf 1744981) (lf 16980484317)) (node (node (lf 121506572230797) (lf 139652204838996) (lf 121506572230797) (lf 121506572230797)) (lf 101717107974297) (lf 139103322218653) (lf 3424565)) (node (lf 29139809902627) (lf 35738356211759) (lf 13208364209366475784230) (lf 3539325))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (lf 59926403964965) (lf 12175328519692063703106) (lf 2023651)) (node (node (lf 30238247673875) (lf 138550948364346) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 12617996332616565440534) (lf 16980385985)) (node (lf 2080595991) (lf 105016045559987) (lf 105785658223678075989245982) (lf 3408193)) (node (lf 95119098552453) (lf 140200686117023) (lf 7315742763) (lf 12080021511))) (node (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 14832771277) (lf 1135041811574325428)) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 6376104027) (lf 3383707)) (node (lf 35736342700049) (lf 35738222026797) (lf 12986944728738600452128) (lf 3244381)) (node (lf 30239724216359) (lf 1441187619047702560) (lf 15906726117) (lf 15033491552))) (node (node (node (lf 1433759) (lf 12080242740) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1712333) (lf 16980599019)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 1396149973036711958) (lf 68725718605909) (lf 3293473)) (node (lf 123705863905425) (lf 139100906021037) (lf 7315693667) (lf 3309935)) (node (lf 8486322024707295297670) (lf 1859779) (lf 1957999) (lf 10201096216))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 15369609413) (lf 16040943791)) (node (node (lf 2214731789) (lf 125356405981236) (lf 2214731789) (lf 2214731789)) (lf 8781505959783715651750) (lf 1712273) (lf 17114816699)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 101717107859607) (lf 12839492372788973043788) (lf 3457321)) (node (lf 2885984291) (lf 103915996946589) (lf 130307497435301) (lf 3424627))) (node (node (node (lf 11074084997) (lf 14228357204) (lf 11074084997) (lf 11074084997)) (lf 129204227498147) (lf 13960265924) (lf 1007699)) (node (node (lf 1812111379) (lf 139650191573046) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 5704818709) (lf 1720444884831944766)) (node (node (lf 846764701413228684) (lf 139652339056726) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115288703129) (lf 9298167940976811344076) (lf 3408183)) (node (lf 55528894308389) (lf 69823216705591) (lf 1071983720075411622) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 116559507521576) (lf 92919001325701) (lf 92919001325701)) (lf 103915728511147) (lf 1794255) (lf 2056371)) (node (node (lf 87421443301523) (lf 13893107776) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 1108007568553951382) (lf 3227907)) (node (lf 14966595743) (lf 138001528610971) (lf 123710025162911) (lf 3227973)) (node (lf 99517413499013) (lf 140200551866527) (lf 16040943843) (lf 12483354682))) (node (node (node (lf 647185) (lf 117659287601196) (lf 647185) (lf 647185)) (lf 1433647) (lf 15906611405) (lf 16577781943)) (node (node (lf 2214797335) (lf 15301640259) (lf 2214797335) (lf 2214797335)) (lf 1387141674136010772) (lf 14967087323) (lf 3293455)) (node (lf 106113677910173) (lf 35738221977645) (lf 15101305041) (lf 3408225)) (node (lf 100616656707747) (lf 12953575585) (lf 139104127639725) (lf 16912449543)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 15369543813) (lf 140203773485287)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 35737416605737) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 120407194820755) (lf 17046683727) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651925158) (lf 121510733455517) (lf 3522861)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 1099004218327990436) (lf 3187075))) (node (node (node (lf 13221798021) (lf 15436316774) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 13960249480) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 12482895930) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 134155184283858) (lf 2089213)) (node (node (lf 990895282651873420) (lf 139653010145376) (lf 990895282651873420) (lf 990895282651873420)) (lf 864792845495992472) (lf 9298167940976408625308) (lf 3522871)) (node (lf 95119098552483) (lf 69823216672799) (lf 843877) (lf 10201653272))) (node (node (node (lf 10268844169) (lf 126455112319016) (lf 10268844169) (lf 10268844169)) (lf 130303739125925) (lf 1925339) (lf 9224480056518695862450)) (node (node (lf 118208171548823) (lf 125357211287616) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 712789) (lf 3326211)) (node (lf 12819095703) (lf 9224227824150620029098) (lf 9371954918371161129118) (lf 3244363)) (node (lf 6641602578041397330052) (lf 9371810785588751548574) (lf 1941613) (lf 1105999))) (node (node (node (lf 647215) (lf 138550008840236) (lf 647215) (lf 647215)) (lf 7449468971) (lf 778319) (lf 8389615723)) (node (node (lf 101715094462601) (lf 16912449603) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759972) (lf 14967070931) (lf 3211543)) (node (lf 88521223381137) (lf 106115557187765) (lf 15504023779) (lf 3424613)) (node (lf 127005875314855) (lf 7121298999747529801888) (lf 16980484301) (lf 10470227992)))) (node (node (node (node (lf 1597603) (lf 12080873524) (lf 1597603) (lf 1597603)) (lf 828759099802157192) (lf 125908377182341) (lf 9372022478413690945710)) (node (node (lf 10805715081) (lf 12214460470) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 14698602707) (lf 14020088513050138345532)) (node (node (lf 88521223397517) (lf 125358553464916) (lf 88521223397517) (lf 88521223397517)) (lf 9076653868811560468630) (lf 123709890928797) (lf 3309873)) (node (lf 12013854883) (lf 35738356244527) (lf 7449927779) (lf 3416479))) (node (node (node (lf 188423) (lf 98967321215016) (lf 188423) (lf 188423)) (lf 1417261) (lf 745551) (lf 2007251)) (node (node (lf 46732801122309) (lf 123157785346106) (lf 46732801122309) (lf 46732801122309)) (lf 7084346957107568115856) (lf 1761367) (lf 17114603713)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665770) (lf 69825364451415) (lf 3522875)) (node (lf 125905692565667) (lf 106115691372719) (lf 1925227) (lf 11275395112))) (node (node (node (lf 86321394720901) (lf 100067101294636) (lf 86321394720901) (lf 86321394720901)) (lf 103915460010125) (lf 7315628109) (lf 16443547861)) (node (node (lf 118209782145171) (lf 1597519) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 696345) (lf 3482023)) (node (lf 1318945) (lf 9224227823600260169882) (lf 6510338081) (lf 3457357)) (node (lf 8412526040113556504708) (lf 1581121) (lf 68726792429613) (lf 14362001415))) (node (node (node (lf 1695889) (lf 105565196386356) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 1827023) (lf 8523833435)) (node (node (lf 101165338640520) (lf 14227767375) (lf 101165338640520) (lf 101165338640520)) (lf 1098981675520925860) (lf 9224371956933029675162) (lf 3326235)) (node (lf 123705863938193) (lf 103916399665309) (lf 15504007331) (lf 3211631)) (node (lf 6715398561535624495238) (lf 1614019) (lf 130307497500845) (lf 100065759117336)))) (node (node (node (node (lf 4630683653) (lf 1278019) (lf 4630683653) (lf 4630683653)) (lf 96218878664867) (lf 8486466157489704943750) (lf 1941681)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 11879702697) (lf 6241820755) (lf 9335178535360133824700)) (node (node (lf 121508719730843) (lf 123159664394326) (lf 121508719730843) (lf 121508719730843)) (lf 106115288719529) (lf 139103053717709) (lf 3473717)) (node (lf 29140078338083) (lf 35738356211743) (lf 131407143297191) (lf 3359103))) (node (node (node (lf 1368199) (lf 11274838056) (lf 1368199) (lf 1368199)) (lf 26941055082509) (lf 1695949) (lf 2023635)) (node (node (lf 47832447000599) (lf 139650460008506) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 122609976533143) (lf 1843393)) (node (lf 6375596059) (lf 103916399648939) (lf 123710025195735) (lf 3440961)) (node (lf 125905692598437) (lf 105015911309487) (lf 7449960491) (lf 12080701492))) (node (node (node (lf 112710479093893) (lf 13087637548) (lf 112710479093893) (lf 112710479093893)) (lf 8707655931444491223180) (lf 15906513101) (lf 17114783975)) (node (node (lf 7896026205551489900678) (lf 14362001475) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 29140480991253) (lf 6241869907) (lf 3162383)) (node (lf 53330676293657) (lf 68723839311931) (lf 123710025212113) (lf 3277149)) (node (lf 56628540153895) (lf 1441187619047604256) (lf 16980484331) (lf 15301640199))) (node (node (node (lf 1695903) (lf 13893009460) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 15101206733) (lf 16980599003)) (node (node (lf 1270064574955216914) (lf 15033172047) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1396146124410372118) (lf 68725987057749) (lf 3227943)) (node (lf 123708011454617) (lf 139100906021021) (lf 6778806309) (lf 3342703)) (node (lf 1384489) (lf 1613893) (lf 69826438291503) (lf 13087473688))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 13758931077) (lf 17114718439)) (node (node (lf 3288473613) (lf 126455917625396) (lf 3288473613) (lf 3288473613)) (lf 1450033) (lf 1728595) (lf 16846250171)) (node (node (lf 120407060603027) (lf 15436734566) (lf 120407060603027) (lf 120407060603027)) (lf 100617327796375) (lf 123709890978005) (lf 3522857)) (node (lf 2886000675) (lf 139100905971885) (lf 1099008066820260036) (lf 3539315))) (node (node (node (lf 13221568645) (lf 14362574934) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 114362498449544) (lf 1007667)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 134705007206597) (lf 1720444884026638398)) (node (node (lf 990879889489084556) (lf 125359358771296) (lf 990879889489084556) (lf 990879889489084556)) (lf 101716973658265) (lf 9298167940976811344028) (lf 3424567)) (node (lf 29140078338053) (lf 69823216705583) (lf 1108012517094375590) (lf 3506559))) (node (node (node (lf 10268778629) (lf 117659019165736) (lf 10268778629) (lf 10268778629)) (lf 97318390292621) (lf 1925327) (lf 1859795)) (node (node (lf 100615582834835) (lf 116561118134336) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 1108003719927611542) (lf 3252619)) (node (lf 10671579287) (lf 102816351084699) (lf 140202699612375) (lf 3342661)) (node (lf 125906229502117) (lf 140200551833775) (lf 16040943787) (lf 12885426183))) (node (node (node (lf 385031) (lf 123156845821996) (lf 385031) (lf 385031)) (lf 3288719403) (lf 14832738445) (lf 16577650871)) (node (node (lf 2214797333) (lf 15302418532) (lf 2214797333) (lf 2214797333)) (lf 101716973740197) (lf 14832853203) (lf 3326223)) (node (lf 123705863954589) (lf 68723839311925) (lf 15101304993) (lf 3490145)) (node (lf 127004935774371) (lf 12953559217) (lf 16980484325) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 125908377247941) (lf 131407411994799)) (node (node (lf 9731940489) (lf 105565330604086) (lf 9731940489) (lf 9731940489)) (lf 35737416605713) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 120409073868947) (lf 17047347326) (lf 120409073868947) (lf 120409073868947)) (lf 9076653869361651925142) (lf 139103053766813) (lf 3178801)) (node (lf 12013838499) (lf 9298023808193998979228) (lf 9003074083391570215076) (lf 3219847))) (node (node (node (lf 882795696314450053) (lf 16912711804) (lf 882795696314450053) (lf 882795696314450053)) (lf 1053937981860438178) (lf 647245) (lf 2023669)) (node (node (lf 46732801122323) (lf 13893058618) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 134154714497220) (lf 17114833121)) (node (node (lf 990895282853224588) (lf 126459138850916) (lf 990895282853224588) (lf 990895282853224588)) (lf 864792845495894168) (lf 1826911) (lf 3359035)) (node (lf 99517145063587) (lf 106115691405495) (lf 6913040425) (lf 1277959))) (node (node (node (lf 11342585993) (lf 138549740404776) (lf 11342585993) (lf 11342585993)) (lf 103915460059277) (lf 1053962173398220994) (lf 16980549861)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 794711) (lf 3350935)) (node (lf 14966579351) (lf 9224227824150620029082) (lf 9371950412022486253726) (lf 3260747)) (node (lf 8412526040113757855906) (lf 9371810785588751483038) (lf 68726792478821) (lf 1695879))) (node (node (node (lf 9961593105864873607174) (lf 139649520484396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 909391) (lf 8389615707)) (node (node (lf 828750302635278472) (lf 16913031292) (lf 828750302635278472) (lf 828750302635278472)) (lf 1098981675520925874) (lf 14967070875) (lf 3277079)) (node (lf 106113677893785) (lf 106115557187757) (lf 15772459235) (lf 3457381)) (node (lf 127005338427555) (lf 565315) (lf 16980484269) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 12215091254) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 8412670172895966150788) (lf 1958125)) (node (node (lf 11879456905) (lf 13893025846) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 14430134419) (lf 1711436585126035516)) (node (node (lf 121506840682651) (lf 126458065109076) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719541) (lf 139103322218701) (lf 3375413)) (node (lf 8338730055520019054755) (lf 35738356244511) (lf 6913024039) (lf 3441021))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 26941055131685) (lf 876623) (lf 2007219)) (node (node (lf 10182981044251920580612) (lf 125356808634426) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1466419) (lf 6376054867) (lf 2072801)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665754) (lf 69825364418591) (lf 3350935)) (node (lf 125906229436579) (lf 106115691372703) (lf 7449976939) (lf 11543085063))) (node (node (node (lf 95117487743109) (lf 102266124582956) (lf 95117487743109) (lf 95117487743109)) (lf 130303739076749) (lf 100344827939109294114897932) (lf 16443547829)) (node (node (lf 118209782210711) (lf 1695939) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 794649) (lf 3490053)) (node (lf 35736342749209) (lf 1548349) (lf 6510321697) (lf 3342675)) (node (lf 8412526040113757855876) (lf 35738356162593) (lf 68726792233005) (lf 14362402902))) (node (node (node (lf 1302663) (lf 12080144436) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 1958095) (lf 8523833403)) (node (node (lf 828750302635278472) (lf 14228774996) (lf 828750302635278472) (lf 828750302635278472)) (lf 1499191) (lf 1810525) (lf 3178785)) (node (lf 123708011454621) (lf 139100906021045) (lf 15772442787) (lf 3244399)) (node (lf 8486285992611741450374) (lf 1630403) (lf 139104127393965) (lf 102264782405656)))) (node (node (node (node (lf 4630814725) (lf 1597596) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 14027382981) (lf 1712305)) (node (node (lf 7674638256168252833928) (lf 125356540198966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 5704933397) (lf 2089087)) (node (node (lf 121506840682637) (lf 125358687682646) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719513) (lf 121510330736797) (lf 3506485)) (node (lf 55528894275619) (lf 69823350956087) (lf 135805189808295) (lf 3383707))) (node (node (node (lf 1630343) (lf 13087604776) (lf 1630343) (lf 1630343)) (lf 59926672416805) (lf 1679555) (lf 2023603)) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 135804116066455) (lf 139654889996480)) (node (lf 10805829787) (lf 103916399648923) (lf 140202833862875) (lf 3522881)) (node (lf 99517145063557) (lf 105015911309471) (lf 16040960235) (lf 12214255623))) (node (node (node (lf 112711552966797) (lf 11543371820) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 14832738501) (lf 17114783959)) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136125476) (lf 6241869851) (lf 3211535)) (node (lf 53330676293649) (lf 33539064504365) (lf 15101321437) (lf 3211615)) (node (lf 56628540137507) (lf 1441187618913386528) (lf 15906726061) (lf 15301927012))) (node (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 14027432081) (lf 16980598971)) (node (node (lf 87421711769747) (lf 15034081376) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973036613654) (lf 68725987057741) (lf 3309863)) (node (lf 8265006124671624741008) (lf 106115557138605) (lf 7315693605) (lf 3482023)) (node (lf 26940786663461) (lf 11953868503918561476612) (lf 13503516619794991923246) (lf 10201194520))))) (node (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 15369674949) (lf 16040911023)) (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 5839167571) (lf 16846119099)) (node (node (lf 120409073885339) (lf 16912449615) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 123709890977949) (lf 3195179)) (node (lf 6644097059) (lf 139100905971869) (lf 1099008066820260004) (lf 3252619))) (node (node (node (lf 11074117765) (lf 15033663584) (lf 11074117765) (lf 11074117765)) (lf 102816082649251) (lf 13289160840) (lf 811059)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 1098999269653364932) (lf 17114587327)) (node (node (lf 990895282853224602) (lf 126458870415456) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115288604825) (lf 9298167940976811278492) (lf 3473719)) (node (lf 55528894341157) (lf 69823216705567) (lf 1108016365720617126) (lf 3539327))) (node (node (node (lf 11342520453) (lf 123156577386536) (lf 11342520453) (lf 11342520453)) (lf 103915460059301) (lf 1794243) (lf 1859763)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 1108007568553853078) (lf 3285391)) (node (lf 12819095707) (lf 138001260044443) (lf 140202699579551) (lf 3162443)) (node (lf 125905692565637) (lf 140200551833759) (lf 15772442795) (lf 12886007872))) (node (node (node (lf 385055) (lf 125355869110316) (lf 385055) (lf 385055)) (lf 3288719399) (lf 8707854109071898083468) (lf 2056315)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447589) (lf 16846135515) (lf 3178773)) (node (lf 106113677910169) (lf 68723839311917) (lf 1013431976714698912) (lf 3514795)) (node (lf 100617059377319) (lf 12953526433) (lf 15906676941) (lf 17046683655)))) (node (node (node (node (lf 1335443) (lf 11275567144) (lf 1335443) (lf 1335443)) (lf 828755251310133384) (lf 117111747289221) (lf 140203773485231)) (node (node (lf 10805715085) (lf 12214362166) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 981871590655615122) (lf 117661971955796) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076626847213796245654) (lf 123709890928845) (lf 3244337)) (node (lf 15235063971) (lf 1564735) (lf 1099008066820014244) (lf 3375485))) (node (node (node (lf 1105927) (lf 17046929534) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 745549) (lf 2056437)) (node (node (lf 29138736029701) (lf 116560715481146) (lf 29138736029701) (lf 29138736029701)) (lf 11879653521) (lf 1098999269653364932) (lf 2089185)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 864792845361676440) (lf 69825498701911) (lf 3391803)) (node (lf 125905424130211) (lf 106115691405487) (lf 843817) (lf 1278087))) (node (node (node (lf 11342651529) (lf 139649252048936) (lf 11342651529) (lf 11342651529)) (lf 130303739125901) (lf 1679437) (lf 16980549845)) (node (node (lf 100615985488019) (lf 138551351017536) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 712729) (lf 3416479)) (node (lf 14966841503) (lf 9224227824150619963546) (lf 1843297) (lf 3293515)) (node (lf 8412490009117514285188) (lf 9371810785588483047582) (lf 68726792478765) (lf 14227767303))) (node (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 1712335) (lf 8389615675)) (node (node (lf 87971199107208) (lf 17046683715) (lf 87971199107208) (lf 87971199107208)) (lf 1098979476296319140) (lf 14698569883) (lf 3522841)) (node (lf 123705863938201) (lf 106115557187741) (lf 15369789603) (lf 3457383)) (node (lf 127005875298467) (lf 680003) (lf 15906480301) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 12483526714) (lf 1089541) (lf 1089541)) (lf 58827831877675) (lf 1630279) (lf 1958097)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 11879702701) (lf 14698569875) (lf 16980599021)) (node (node (lf 103914386186381) (lf 138552693194836) (lf 103914386186381) (lf 103914386186381)) (lf 101717107974313) (lf 123709890863261) (lf 3391797)) (node (lf 1351717) (lf 69823350956091) (lf 7449927719) (lf 3506557))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 59926672416811) (lf 876635) (lf 2056439)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 6376054807) (lf 2072769)) (node (node (lf 6375612447) (lf 139654889193596) (lf 6375612447) (lf 6375612447)) (lf 94905178115550791936065562) (lf 105784551419033653416149022) (lf 3375425)) (node (lf 99517413531813) (lf 140200686117039) (lf 7315742819) (lf 11543830572))) (node (node (node (lf 95118293082253) (lf 105564659515436) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 14027432133) (lf 16443416757)) (node (node (lf 6715326495144419672198) (lf 14227767363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6863008549520194945170) (lf 1794139) (lf 3547567)) (node (lf 53330676293663) (lf 35738222026805) (lf 6510223393) (lf 3490135)) (node (lf 1368103) (lf 1441187619047702576) (lf 13429720636300764741676) (lf 15033171975))) (node (node (node (lf 1433735) (lf 13087703092) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 1712209) (lf 17114833147)) (node (node (lf 101165808427144) (lf 14362001487) (lf 101165808427144) (lf 101165808427144)) (lf 1396149973036711974) (lf 68725987057755) (lf 3277089)) (node (lf 106113677861009) (lf 103916399599773) (lf 1876069) (lf 3285391)) (node (lf 8486322024707362447494) (lf 1728707) (lf 9298226494919463764140) (lf 105563317338136)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1278031) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129204361732267) (lf 13356277897) (lf 130857723101360)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 6241820741) (lf 1720444884832075870)) (node (node (lf 121508719763613) (lf 126458199326806) (lf 121508719763613) (lf 121508719763613)) (lf 101717107875993) (lf 139103053717661) (lf 3522869)) (node (lf 29140078370853) (lf 69823350956079) (lf 1108016365720846534) (lf 3408255))) (node (node (node (lf 1122313) (lf 11274936360) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 1794253) (lf 2056419)) (node (node (lf 84023517438318590189256710) (lf 13087801408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 1108007568553951430) (lf 3162371)) (node (lf 10805829783) (lf 105015911276699) (lf 123710025195679) (lf 3547567)) (node (lf 125906229469349) (lf 140200551866551) (lf 15906726115) (lf 12214919222))) (node (node (node (lf 918820095555379332) (lf 13892943916) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709974640019669132) (lf 15906480325) (lf 17114783927)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 1387141674136125460) (lf 6376087635) (lf 3244303)) (node (lf 10625756950164884619280) (lf 68723570860085) (lf 15101321425) (lf 3244383)) (node (lf 88859811084653856798556166) (lf 12953575609) (lf 139104127639781) (lf 15435874311))) (node (node (node (lf 927837191354318982) (lf 117659824472116) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 1843409) (lf 17114816747)) (node (node (lf 102815008792731) (lf 15301640271) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957927) (lf 68725718556749) (lf 3326247)) (node (lf 1335331) (lf 106115557138589) (lf 13134568224772871192612) (lf 3359091)) (node (lf 2751782949) (lf 11953940565910645915652) (lf 16040943847) (lf 13892780056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24e644c84cd1135 0x243c49dc407094d 0x1334488493d899a 0x1354401493f921e) (w 0x112400a4941899a 0x250e0c5822d0893 0x524a2c1eb0421 0x1fa4a3c1ad037a)) (q (w 0x9724a4c17302ca 0x1c324a5c3770682 0x1b414886db0f16 0x1c5e3c987168e1b) (w 0x1b2e00086cd0d95 0x1c624a6c66f0d1d 0x112c29446d18da2 0x1b0c3c3874a929f))) (q (q (w 0x1cf24a8c0010872 0xadc16f473d8dae 0x255615c82dc92a7 0x1b0a3b6c77d0ed9) (w 0x73a361c0010d8a 0x1c82362c005001e 0x256639b89578f3a 0x1e4c3c8495b85ee)) (q (w 0xf644afc73912bb 0x1414287844c92c3 0x259615c82de92c7 0x8424b3c6d10f29) (w 0x161a4b4c2af0092 0x7142c3496b8bd2 0x8dc1eb496d8bd2 0x82a4b7c3330d1e)))) (q (q (q (w 0x7e24b8c2ad064e 0x69c16e49738322 0x2724bbc36912eb 0x67c16e497980ae) (w 0x1b436686e492f7 0x1b9602b82608d9b 0x18aa4bec37305e1 0x1b64242897f8efe)) (q (w 0x260e0bc807e9303 0x1e3a4c2c4910955 0x123425f49878f3a 0x262e36b871e9313) (w 0x263628b85070899 0x16124c7c79d0e6d 0x1a5e34b844d081a 0x1e84392c7890e49))) (q (q (w 0x264e28f869a9323 0x18fc33c867b0d2d 0x265616880148d2f 0x524cbc52d0d3d) (w 0x16824ccc2cb0592 0x1e243d0499b8ad6 0x267e3ce879a933b 0x1e6a395c6d70e55)) (q (w 0xb2c176498f931e 0x268e1ce83d89343 0x1d924d2c48d0989 0x144425547658ece) (w 0x26a62c184ac934f 0x3624d5c5130955 0x26b6185830f0296 0x10e436e878d0e91))))) (q (q (q (q (w 0xe8c35149af80da 0x26ce31e82ec9363 0x1ba24dac5750c95 0x6fc10746e98f16) (w 0x195c48b49b7864a 0xc9441c49b98ca2 0x12dc35149bb8646 0x22a43e18014937b)) (q (w 0x1dae3c4876a8f87 0x10a24dfc4910151 0x236400a49c188fe 0x270e0db886691b3) (w 0x1ce2383c78d0e0d 0x6ec10649c58e2e 0xa8c1568856938f 0x1bac3c686f09393))) (q (q (w 0x272e20c85a48de3 0x194c4e6c6450959 0x109c22b8414939f 0x123c25549d18852) (w 0x275616482ea93a7 0x275e1f983f90b15 0x74a4ecc1ad05d5 0x276e10982110312)) (q (w 0x1fa3b4c7930ed1 0x273c2c549dd8532 0x11c421449cf880e 0x79c10849df88de) (w 0xecc18449e18532 0x27960a0807e93c7 0x18f418849e784ea 0x278e4f183b313d3)))) (q (q (q (w 0xec403f49eb83ce 0x27be0f0807e93db 0x27c61f983f5084d 0xb3c18749f3802a) (w 0x78410649f583c6 0x27e6203858a93ef 0x18dc1a649fb8ca6 0x27fe337869093fb)) (q (w 0x6fc4eb899905dd 0x160c21549998caa 0x273a4ebc47f0c3e 0x124425649cf8ca6) (w 0x19a42e9868e9403 0x106433084c49407 0x281e3418352940b 0x844109827f13ad))) (q (q (w 0x10a4238807f0536 0x7ac10749d788fe 0x6dc15182129413 0x28362f285869417) (w 0xb8a507c5cb0c3d 0x6c41784a11938a 0x161250ac3851427 0x6bc1074a178ad6)) (q (w 0x286e13c807e9433 0x287616a82d30029 0x84a50fc16f01e9 0x21aa510c2a30376) (w 0x842511c36306ca 0xd944054a258536 0x28a60f3807e944f 0x28ae10881890425)))))) (q (q (q (q (q (w 0xede1db83b900fd 0x21521dcc99f0f1d 0x12aa516c36306ae 0x174c34a4a2f8c8a) (w 0xeec1844a3186ce 0x1e6c3514a3383ce 0xefc1864a358db2 0x28e6149807e946f)) (q (w 0xd341a881411435 0x14be29786a29437 0x24da4f6c3af13d9 0x3ba51dc67d0d06) (w 0x12342554a3d82de 0x290628f864f147f 0x130a521c22106a1 0x3fc03f4a458c82))) (q (q (w 0x26561678994948f 0xfaa524c47f0acd 0xf0c03f4a4b855a 0x6fc1774a4d8782) (w 0x24a41b38864949f 0x294e1ac88b894a3 0xd2a127c24f0251 0x1d2421c4a558776)) (q (w 0x29662b7858694af 0x163a52dc103137d 0x194c20381bb0bd2 0x297e203858494bb) (w 0x2952523c21d148d 0xef41a64a55843a 0x295403f8a6181fe 0x298e312869094ab)))) (q (q (q (w 0x2322532c3a305f1 0x2442533c16d02de 0x15c52a4a698d6a 0x1a8a535c6350c5e) (w 0x19d41994a6d8c4a 0x524276854a94df 0x281432285a494e3 0x1e243ca4a738832)) (q (w 0x29de4b3868e94eb 0x20ba53cc6690d1d 0x1ad4357882d0cd2 0x29f63c686c094f7) (w 0x29fe15c835705b9 0x2a0606684190989 0x2a0e158829d00fd 0x2a1630281eb0b41))) (q (q (w 0x2a1e0228409084d 0x203c4e785b11051 0x15cc2d281e50312 0x28140638a87002a) (w 0x20743d784190cc2 0x101c2564a89891a 0x20a4546c6531517 0x1234544882b0b56)) (q (w 0x133441187eb104a 0x1692544c4d109aa 0x15b42c24a8f83d6 0x258c549c5d91523) (w 0x12343298407094e 0x2a5e35a8826952b 0x2a66261863d0151 0x2a5c29484e309d2))))) (q (q (q (q (w 0x161c0d78015018e 0x20744108a950f5e 0x13c215840b0806 0x2a6254bc82708fe) (w 0x268c40c4a99818e 0xda4077815302f6 0xc944cc49a39026 0x1e4436787391346)) (q (w 0x205441786690d1a 0x204426186650cba 0x11fc027842b0816 0x186c10649998f5e) (w 0x266425e864b0326 0x139c2748a99002a 0x160c416852909c6 0x2a5c2e585e50bd2))) (q (q (w 0x208454a87af09ea 0x102c2018429103a 0x209c23f804f0856 0x5e44f7820c897b) (w 0x14ec2b3861b02d2 0x6bc2c385d9089a 0x160e2cb86a08a53 0x1b64390879b05ee)) (q (w 0xadc1b283d90e6e 0x2054192839d1026 0x20bc416881913ae 0x54c0b481790cca) (w 0x1abc35a86bb14f6 0x11fc3d785670986 0xa6c03f4999809e 0x15862b080ee9347)))) (q (q (q (w 0x14a400a80c71332 0x208440e87af097a 0x13c215840b0806 0x130a25ec82708fe) (w 0x5422680c70a76 0x14a631c856f0ada 0x13c0bc80e913ad 0x275e4ab878e9333)) (q (w 0xd941ce869105f2 0x29ec27a882f1032 0x26642b386af0d76 0x3340658815056e) (w 0x11fc3d784c3016e 0x266425d85609333 0x193432a882d1026 0x1ebc29484bd0c5a))) (q (q (w 0x100c214881d1042 0x11fc027842b0816 0x6bc2c344bd904e 0x125422680150bb2) (w 0x12f431986450926 0x13c21584030816 0x2a5441184d30fd6 0x203c410881d0f5e)) (q (w 0x11fc2d588290b5e 0x101c41144bd904e 0x209420d84cb0846 0x16ac414847f097a) (w 0x208440e87af1056 0x123c25344bd904e 0x17644b1844d0a53 0x194c20385850bce))))))) (q (q (q (q (q (q (w 0x17fc2d045618ad6 0x123c00a844d03ca 0x266631d86450922 0xda44bb896714f1) (w 0x20444a38813056e 0x176c2ee8195105a 0x20743d785cb0b82 0x27be4c3872c928f)) (q (w 0xe7415f8a6f14f2 0x204440b85d306ce 0x854115882d1032 0x172435a86bb0546) (w 0x20bc40a89470c3e 0x18dc31e865b0cc6 0x1ebc00a81e50b42 0x1fa4a3c5ff103a))) (q (q (w 0xabc14d80ef0186 0x74a2b2c61f0aca 0x2a56108820d064a 0xd9c54bc39d07ad) (w 0x2a5414282ad1032 0x20443c886cf0e72 0x15942e585dd0d1a 0x13d4288882d0cd2)) (q (w 0x1674255882f102a 0x1ebc316865b0cc6 0x159600785ff1042 0x81c03f816901ed) (w 0x26f417e4207855e 0x1a3a2cec7210f36 0x20b43c7881106ce 0x1ad436c85cb0bba)))) (q (q (q (w 0x20641ce859d0c3e 0x1abc35d8a7b105e 0x7ac0f48815040e 0x251c2b285a103ae) (w 0x20a441087af0bfe 0x16744c38a788acb 0x20bc40c839d06ca 0x1abc35d8a7b0b96)) (q (w 0x195c30f882d1026 0x205425582070c9e 0x75c0f581e90b36 0xb72103c8210f5e) (w 0xadc1b2820d032e 0x195c2d088130c32 0x12aa2cec4ab0c5a 0x1a842fc85a10c5a))) (q (q (w 0x167441646cf8f36 0x167638a84ab0c9e 0x1b3a36cca7b104d 0x1b641ce859d0f3a) (w 0x258c35d8819040e 0x1ebc20089990aca 0x13c214842b0812 0x132c411881d0ac2)) (q (w 0x133c3f5847f1042 0x32403f459d904e 0xc3c30382af0d9f 0xc7c4ca85a10422) (w 0x20bc2ce88150cc6 0x15944b182070d5e 0x10244cc84290ac2 0x1fac027842b0802))))) (q (q (q (q (w 0x208c413847f099e 0x1ebc40e88210996 0x15c44b184aa840f 0x10244cc82070c62) (w 0x203c027842b0802 0x11fc2b088290b62 0x209c410881d0f5e 0x208c26787eb097a)) (q (w 0x124c25f42078996 0x13c40745618a76 0x20a426985b10fd6 0x159620084031046) (w 0x16762ff85710b3d 0x10a42b08565089a 0x1064330847f0846 0x207425e8207104a))) (q (q (w 0x81e54488271042 0x194c0e084130b15 0x15962b589f8897b 0x5236cc40d094d) (w 0x1b9a3c8c1c70366 0x405a86bf0f16 0x50c04c807e816b 0x251e0e0820e8dcf)) (q (w 0x7524b1c36905b9 0xb8a0e6c1cd000e 0x142429441d58162 0x261e310868e8a53) (w 0x199448a84cb123d 0xd417d49958cc6 0x18d417949998066 0x76c17b42e985d2)))) (q (q (q (w 0x15ac33089ca85e7 0x27e6066830e937b 0x260a53dc0cd01e1 0xae44bd498382d2) (w 0xde4112825e9513 0x2a261ae8a8886f3 0x162254ac40b0b15 0x44254cc5e90f22)) (q (w 0x1ad44954a9b828a 0x2a7e02e8260953b 0x1d6c21c86c70e99 0x1d361ac83d68d8f) (w 0x4b23adc1e30615 0xc7c1864aa180ba 0x18bc2c34aa3819a 0x134454e4aa58c7e))) (q (q (w 0x3341864aa78cee 0x2a6e0538a9a9553 0x18dc555c0cd0989 0x1d2c21c4aad8c82) (w 0x2abe069830e8e97 0x1612558c1c505e1 0x7ac1854ab38806 0x2ade06380a8956b)) (q (w 0x3ca369c6d30e05 0x5240884703819a 0x1b7636e806c9573 0x1a5a36bc6d70ddd) (w 0x23c455389190c5e 0x1fa33bc677121a 0xbe234bc2a5052a 0x1a1c22640bb8176)))))) (q (q (q (q (q (w 0xd7c4b246ef8d0a 0x2a9e15b896292cb 0x15842cf85710899 0x13c2134abb8832) (w 0x2afe1b982ea957b 0x2b06027816d01ed 0x12a625486330961 0x12b2258c37f05d1)) (q (w 0xd6c4a64ac38c92 0x2b1e32482f0958b 0x27fa564c657095a 0x125405449ff86be) (w 0xc3413e89e49597 0x144c25449e5861e 0x2b3e28f84aa959b 0xb7a568c2b705f5))) (q (q (w 0xc4a569c2b906ae 0xdc41784ad583ae 0x1d4421c4ad7858e 0x2b661b288d08ea3) (w 0x152a56dc32105d1 0x2b7626284c70926 0x167a4f5c31b13d5 0x84256fc65b0c0a)) (q (w 0x1e1c3a14ae1809e 0x1e2c35f80008e87 0x15c0b5812c8d7f 0x2b9633486a295c7) (w 0x18c4573c6050b41 0x18c45474ae98c5a 0xc1c1084a8f8c5a 0xabc026821095d7)))) (q (q (q (w 0x2bbe30385a095db 0x2bc6316863103d2 0x95a579c2210329 0x161a57ac1ab0442) (w 0x8b257bc64d0382 0x15b43094af98b8a 0x17a41304afb8ad6 0x206442b80570376)) (q (w 0x2bf6157835506d2 0x14b438c899d0d3d 0x13d4250856705be 0x2dc29684c2933b) (w 0x1e6c17d869f15ff 0x1a443c7879d0e42 0xc7c44682b7133a 0x134c46387f71306))) (q (q (w 0x75c46886690996 0x84c10686af0bf2 0x1341578afd0c3e 0x11fc3e388c300e2) (w 0x194c46286330c5a 0x32c0774afd8b0e 0x9fc03f89831603 0x231c3fb804f041a)) (q (w 0x1f1c46184cb09a6 0x1c6453a86909607 0x2c1e2b58ade960b 0x251a584c6b11255) (w 0x10fc2924947808e 0x15ac2cf45258a56 0x2c2e35888c88a57 0x163e2c786310b11))))) (q (q (q (q (w 0x253a586c4d11615 0x1abc586494f8882 0x2c3e065807e961b 0x1fa588c0cd01e9) (w 0x2772589c3c5078e 0x263440749dd8556 0xadc4bd4b15907a 0x69c0cf8848962f)) (q (w 0x2c6e1b788149633 0xece1da83b300fd 0x131c1dac5f9132d 0x198420c856b0b3e) (w 0x117422c8422932f 0x183458784c6963b 0x2aec226855b0902 0x10642b08b1d0852))) (q (q (w 0x13c07a455b8cc2 0x139427184be9577 0x106458e8523161f 0x17e43504b1f8cc2) (w 0x2b044234b21871e 0x19a45824ac18a4a 0x2b041938846960b 0x246c58f89270b5e)) (q (w 0x1a2c26884cb0d76 0x13444024ac18932 0x29ea58fc6bb1582 0x3245144b23863a) (w 0x1622514c30d0616 0x130a2c4c45d08c6 0x121424388c7019a 0x1a8429685930c56)))) (q (q (q (w 0x1c0c46344858d46 0x1fdc18f804f0996 0x265a2c9c4d3163e 0x231c46588cd019a) (w 0x20e426585b10b5e 0x1e743cd87f70b26 0xda433486910f1e 0x134c58f88d109ea)) (q (w 0x165417d4593961a 0x28f42ad80b7119a 0x231c027862b1032 0x132c41c849d1192) (w 0xadc4bd82df09a2 0x1dfc38f8593111a 0x1e643ce873f0e42 0x234433486910f1e))) (q (q (w 0x22fc46187c70fee 0xda42698b0d163e 0x2bf4581449d89ea 0x1abc13f86130b86) (w 0x6ec2f489c70c3e 0x16ac4e488cb08fe 0x1fdc027855b119a 0x132c26988c9118e)) (q (w 0x1f1c46188bf09a2 0x130a2adc49d10ae 0x28741a84593818e 0x11322cac0590232) (w 0x134446447038d0a 0x18bc11185c88e43 0x1e442058587002a 0x17223c8c5e91532)))))))) (q (q (q (q (q (q (q (w 0x18b431b85870482 0x1e4400781f30b42 0x11fc2ff861f052e 0x15ac2f48523089a) (w 0x168414b81f28f23 0x132c4634a998c3e 0x181c0f989bd15fb 0x16140d9862d1532)) (q (w 0x1f1c22e84590b12 0x15ac24e88570bd2 0x16c446585af119a 0x12fa2c4c55b1072) (w 0x132c46386610832 0x16243c884e509c6 0x230c45f84990d16 0x232c2d788cd0f8e))) (q (q (w 0x215c2ad88390b62 0x28f43d5455b893a 0x162601c80370f5e 0x1e46454898d102d) (w 0x48a20ac3f30829 0x264457248a980ae 0x25e624189789533 0x2c0e21d84430a45)) (q (w 0x2c3627384e90699 0x2c3409180591439 0x291c12e4b1f89d2 0x29d653a89fe948f) (w 0x2c9626884cb1235 0x2c9e26884d31009 0xd261a786430691 0xd3e35d8ac1164d)))) (q (q (q (w 0x48a370c7770dc1 0x2b0607f8349048a 0x131a01fc03f01dd 0x1a42594c6610832) (w 0x18ec2634b2b8cd2 0x32c2a184c18982 0x1c403783d0898f 0xd3e1a7855a87a3)) (q (w 0x156e2f481bb0b1d 0x1b436d878b0de9 0x2cb62f4858e8db7 0x1652597c1d70421) (w 0x894342825d06ee 0x64c3254595931a 0x2cce20c88cc9663 0xfac07a804b0765))) (q (q (w 0x2c9c0668a67063a 0x126458184d1164a 0xd3c39083810d16 0x2cd626887d89607) (w 0x1c8459a82a71605 0x8540cb82589607 0x1cb438f833305ba 0x1e3c3cc879d0e7e)) (q (w 0xae4337835f13fe 0x22fc27a8595114a 0x96a59ac7c71186 0xccc16e8215032e) (w 0x1e7439f872d0e3e 0x22943c787990572 0xd541bb81210d22 0x1abc4688b350cd2))))) (q (q (q (q (w 0x22fc4c684f50bba 0x2cd6581838f1186 0x1fc064855d02a1 0x5bc02b8119043e) (w 0x65c3fb826104b2 0xae44b282dd0162 0x1f1c2ca88a506be 0x230c45f898d0bba)) (q (w 0x29d653a8718966f 0x13d42ca8b37114a 0x22fc4c685dd0f8e 0x11fc30f45959186) (w 0x2ce635788d0966f 0x65c12d85c5166d 0x1e6439f871f05ba 0x48445282b913fe))) (q (q (w 0x17742ca835506ee 0x22fc4c6834f09ea 0x165659a8b031186 0x2cd634282250695) (w 0xddc59a4b37859a 0x187a59ec2cd1677 0x13c07b45638ac6 0x13042428b32967f)) (q (w 0x1fdc3bf879b0cca 0x132c269879d118e 0x22944ff82b90f1e 0xef40a7814b0cd2) (w 0x13d4589807f11a2 0xe3c3e388c3069e 0x12162ca82750552 0x16bc46389971199)))) (q (q (q (w 0x32459c8b338996 0x2c40d187f71196 0x1e6c38f896505ba 0x1e3c3cc879d0e7e) (w 0xa5c41c89ff00fe 0x127427a89c90552 0x19bc15c85950f8e 0x121459e88a506be)) (q (w 0x2c0c46188bf131a 0x334260434f869e 0x2c0c35d834e890b 0x2ccc2d888ca869f) (w 0x231c3ce80cd0f36 0x19a434884cb0f1e 0x118c232825c8b2b 0x199406a830c88cb))) (q (q (w 0x132c2698802931b 0xd3e1a782069607 0x215c35d84d110c9 0x1bda1a7c49d069e) (w 0x299a24ec7110eee 0x1e343b946f789a2 0x1c4621c85fd0e92 0x292421484bb1479)) (q (w 0x159a3a4c04f08fe 0x1dde3538a4d0902 0x9f446689bd1195 0x20e41e785af0b62) (w 0x1ddc5248749029e 0x230c1a784cb118e 0x13ec53388c90f8e 0xf2c03c83c88e93)))))) (q (q (q (q (q (w 0x23243a486af0793 0x283c34643cb89f6 0x1e6c140879d0f1e 0x14b40a786a3079e) (w 0x2344334847f1492 0x1c84357838f069e 0x293435e43cb8796 0x1a2c1e5816f02d6)) (q (w 0x29221e5c7c71186 0x1a9c26888c914ce 0xf2e1a783cb0792 0x16450e86ef06a1) (w 0x51c094805d048a 0x1fa377c3770282 0x230c45f86ef0552 0x652377c2750f8e))) (q (q (w 0x1abc46447218446 0xd3c37783c909a2 0x12c4bc43c98796 0x30c24b80a88797) (w 0x5422680ff0ddf 0x8841128a1d00fe 0x96454f8059043a 0xd2a3a4c37704c2)) (q (w 0x15c3a447778d0a 0xd223a4c37704c2 0x17742268107049e 0x1c0a127c3770bde) (w 0x28741a4834b020e 0x25e61bb8ae28e07 0x28761bb8a470251 0x17402c82490e05)))) (q (q (q (w 0xddc3a48979143a 0x2876110834a8e93 0xd3c127c24f0e91 0x1bdc3e388c3117e) (w 0x259425089fe8e93 0x1cfc3ce871f0f1e 0xe8c57287a70f36 0x2924296854111a2)) (q (w 0x23241a784cb118e 0x22942688a6709a2 0x1fa3a4c7490e3f 0x2b043cdc2a9052e) (w 0x230c3e3874906ee 0x91402c8702948f 0x1e6a381c37700ba 0x1f1c3a48a4702c2))) (q (q (w 0x1e744bf47499186 0xf243a4871e92ff 0x134c3fb43c9911a 0x1d2607f879a8e3f) (w 0xa5c4a44a478252 0xf2438f4ac19192 0x25e403f43c99032 0x206412783bb077a)) (q (w 0x1f1c46188bf069e 0x1bdc40c49798792 0x28d24bcc9790def 0x1dc42eb4a358a5a) (w 0x175e21c87470f16 0x18ac34785b70af2 0x1e743c4877f0f2a 0x126c4b287150e32))))) (q (q (q (q (w 0x22f427c84ff0942 0xd7c33782b91182 0x20e42ca8b388b6f 0x334078831f0b2b) (w 0x8cc2db84cb118e 0x1344464835f0792 0x1c7c37b8979114a 0x1c662f7825c8def)) (q (w 0x1f1c46183bd0f35 0x1e6a3a3c6f70792 0x18742b34771878e 0x9d41a783cd029e) (w 0xf243e388c30ee2 0x134446487470dee 0x1d1e2b781948c3b 0x1f1c37b8703148d))) (q (q (w 0x1874461834f06ee 0x13c2ca461d917e 0x132c46380cd147a 0x232438f835f0b6e) (w 0x22941e4823309a2 0x279a1e4c8190c3a 0x134456040998132 0xf2437b87c71186)) (q (w 0x2b8c4f643c99032 0x1e7439645958702 0x259419a87150b6f 0x22cc15b866f06be) (w 0xe04571461d9136 0x187407c81268def 0x1c0e39f87328c3b 0x27fc07c8799066a)))) (q (q (q (w 0xd7c25081270e3f 0xadc334861d8c3a 0x134444d892b1166 0xedc2ca838f0702) (w 0x1aec1a783c90dee 0x134447045958792 0x93e2ca834f049e 0x1872111c22304b1)) (q (w 0x22cc15b86690746 0x93c268889b1256 0x1ac41a783c90702 0x93e1e486bb0792) (w 0xc741f583cb0765 0x93e1e4824f0702 0x11cc268856711f9 0x93e1a7824f08de))) (q (q (w 0x2c9a2cac5cb04b1 0x1aec1e4424f849e 0x1b04000424f849e 0x187620f85a48793) (w 0xaf415d81a10d85 0x453e86ea8d83 0x1b237bc0bf0dd7 0x106455e46e18dc2)) (q (w 0x198420c859e8e5b 0x93e12782068e67 0x2be23b8c47314e1 0x11d4309427b84f6) (w 0x106e1fa841a8c27 0x15322a4c4730a91 0x11cc2a5454d88e6 0x1dfe592893e8a97))))))) (q (q (q (q (q (q (w 0x7ca0fcc03b03f1 0xec0fa41f38076 0x7de01d81f683eb 0x36a3c5c27712e5) (w 0xe406b40db8072 0x37601c80dc81af 0x14206cc03901b1 0x195c4d04051806e)) (q (w 0x14a632785288f3b 0x1592373c4730dcd 0x11d457d45658ca6 0x25b632a896c927f) (w 0x30205fc033017d 0xfb41ff40c18066 0xff61f683fc87ff 0x14e229bc46b0a6d))) (q (q (w 0x11b42fe453988d6 0x122e1f7848a8bfb 0x26da0efc03503bd 0xc6c4f04973809e) (w 0x26de15f8a6492f3 0x28ca4f0c2c91429 0x178c1bc49e7859a 0x1e46456879086f3)) (q (w 0x29ca50ac8411629 0x134449e4a338cc2 0x27464f889d0927b 0x1c424f8c37714d5) (w 0xb3452a471188da 0x28a618f8a28947b 0x2523c447163d 0x1b5400f40018d92)))) (q (q (q (w 0x1b2636f806c803f 0x10e2036c6e300d9 0x1d4c22a44398e9e 0x122e3aa848a88ab) (w 0x18aa36ac7810c55 0x1e1431546df8f06 0x1b8e3be876e8c57 0x1d5a22ac77d08a9)) (q (w 0x1d9c00f474f8ece 0x1cbe3c9872e803f 0x1b7a36ac7930da9 0x1cfc38546df8f12) (w 0x1c1639f87048e17 0x295a1e4c78d0791 0x1e1c37d473f8f1a 0x1be63b086f88df7))) (q (q (w 0x1b2000c7610001 0x1d8421c406d8ec2 0x1bce39a86f28873 0x5237fc7350dfd) (w 0xfcc00a43f987f2 0x10f621e801487e7 0x521fbc3f70029 0x111c00a43f587ea)) (q (w 0x1cd64698014888f 0x523a9c8d50029 0x20f400a475590b6 0x1d8647880148eaf) (w 0x523b3c8e50029 0x23a400a476f903a 0x1e0646e80148efb 0x523c1c8770029))))) (q (q (q (q (w 0x224400a4785917e 0x1e263fd80148f0f 0x523c6c8ed0029 0x44226401591c2) (w 0x26004844c8023 0x1132009c0130899 0x1f343a9444d8f92 0x106e238841a8ea7)) (q (w 0xfd23c5c03b0f15 0x1f2c39a43f5807a 0x11363e6844c8e6b 0x1d523c9c65113c1) (w 0x1ecc3ab47558f6e 0x1d863f487608eaf 0x1dba3b3c7dd0ecd 0x1f843be476f8f5e))) (q (q (w 0x1e063ea87808efb 0x1e0a3d7c7d111b1 0x1f1c3c247838f76 0x1e1e3df87868f0b) (w 0x1e323c4c7ab0f11 0x1f6400a478d8fca 0x1ede1bb8a3c802b 0x7423e4c377148d)) (q (w 0x17742f480130012 0x12ba0e8c25d04ae 0x192416987d187e6 0x443d747fb8c6a) (w 0x8841128009103b 0x434223483d91ea 0x168c31c85a690b7 0x21de15b82f68b47)))) (q (q (q (w 0x12ba448c2b705f1 0x12b245fc6350c92 0xd42469c62f0c82 0x3fc1a448d585a6) (w 0x2a246cc9ed00fe 0xb5424880c30212 0x42616a89be8187 0x236246ec63d13f9)) (q (w 0xa561b68295054a 0x2366343885b0699 0x2386231845f095d 0x239615d82bd0d85) (w 0x272474c6531275 0x111a476c04b0906 0x1e6a478c2d505a6 0x281a49dc5670a86))) (q (q (w 0x192a4f0c2cd077e 0x23e24fec6530ada 0x13344914a07899a 0x13ca523c92b147b) (w 0x1c5c3914a558d0e 0x295e15b889105be 0x250448d84cf1009 0x5426a878894cb)) (q (w 0x29c626a87f294d7 0x133c3c04a739136 0x18bc1a64a7d8f12 0x281e50388fc957b) (w 0x40c00886850699 0x2b0616a8b0d0a3a 0x23f457cc4d50ffd 0xb5459a801095f7)))))) (q (q (q (q (q (w 0x8843bb8012961b 0xa7c19383ea8eef 0x279c024807e962b 0x2c7e06280c301da) (w 0x28ba599c0b701dd 0xddc3724a2f8c62 0x3bc10480f0966b 0x75c17d80b71673)) (q (w 0x18bc32084aa9683 0xddc02b82569687 0x51405380dc968b 0x24942d88846968f) (w 0x196c305859e9693 0x20441ac88169697 0x2076009881c969b 0x2d3e00980110edd))) (q (q (w 0x2d4600980110f85 0x12fa3a6c28b0e99 0x10642cf8b538c8a 0x3ec37880be96ab) (w 0x4400987548de3 0x4384821896af 0xfda384c5bb0003 0xf424984950026)) (q (w 0xbaa5acc4c10986 0x17f25adc2c90362 0x2c416f4b5d8ef2 0x1ce438b897a96bf) (w 0x2d8e4c886a096c3 0x4c00880090f09 0x44004878296cb 0x245ab4b678026)))) (q (q (q (w 0x2da642f85eb16af 0x192a5a8c00916a1 0x9f40fa4b6b831e 0x3542a584be96db) (w 0x24008878696df 0x2d9a5b8c8950026 0xe5c2974b6790f6 0xe843644b738cea)) (q (w 0x2dbc2624b75873e 0x2d3e0048b4e96df 0x2d925bbc9c507ad 0x2440e4b659186) (w 0x19e42ef869a903b 0x3e429684f296f3 0xe9e1d386a296f7 0x1d5a5bec98f07b1))) (q (q (w 0x2dfe00480130022 0xba25c0c3970d45 0x17e42d04b838386 0x2dfe4208b7e970b) (w 0xe9e33a8531074d 0x14c61f783f112fd 0x2e1e236846b0d3d 0x2e2609a81370d45)) (q (w 0x14da060c6eb0181 0xe4c1eb46eb8eba 0x1ad447d4b8b8512 0x5541ca83d8971b) (w 0xfdc1fc864a971f 0xe141c388109723 0x2a763558a9c870b 0xbc417482c50659))))) (q (q (q (q (w 0xb1418a82ec9727 0x1d361cb874c972b 0x2b525cbc6b5164d 0x134c3fa4ad5871e) (w 0xb1418a82ea9733 0x2e76472874a9737 0x20725cfc5e510cd 0x1a6c33d881d91ea)) (q (w 0x1cca5d0c64d16f2 0x1a844878ba38bf2 0xf6439b899f16e6 0x56c33a8ba106aa) (w 0x1aac4628919072e 0x17942b58ab30d6e 0x244c48a8a690c9a 0x29a645785b10b5e))) (q (q (w 0x208a5d0c52d0d45 0x29a44004ba5870e 0x443c64a69972e 0x2e5e48480130012) (w 0x24ba5d3c05d08cd 0x5541ec4ba98caa 0x2eb60ac86c89757 0x2ebe48b84d31015)) (q (w 0x134c3f64a6994d2 0x26ba534ca691086 0x2ec647f88e30fb6 0x1e1a5d9c56b0b0d) (w 0xdf44084bb58596 0x1b1c2804bb786fe 0x249435789308a03 0xa3c0ac83dc8d8f)))) (q (q (q (w 0x2eee1d186a09773 0x21ca5dec2bf05e5 0x9625dfc35b06be 0x6641e4421b8436) (w 0xb7436e80ab015e 0x2e2c5c78bb912ca 0xd7c15c873d1316 0x15cc0f785a08793)) (q (w 0xe7c1eb4bb98cc6 0xa9c12742898512 0x1eb440d89ae9783 0x206e09883348f5b) (w 0x1c1e38387730bf9 0x1dce1ca881b07b1 0x1b9240dc52d15c9 0x7145d942a5854a))) (q (q (w 0x2c1a372c6550bd2 0x246c4938bc38832 0x2f1e20c891a978b 0x2c9a5e4c5f90d3d) (w 0x28d42b34bcb8d5e 0x1d341cb847f0e6e 0x2f2c40686bd146b 0x2f363fb866f0d16)) (q (w 0x20242b5896d0fde 0x16c453484d3100e 0x191c1784bcf8b5e 0x2f4632a81c512da) (w 0x2f3e5e786bb164d 0x24625d0cba11491 0x218446286af146a 0x25b426a89110d76))))))))) (q (q (q (q (q (q (q (q (w 0x200448989150ad6 0x19bc2d785b1179e 0xdfc1034a3594d2 0x2f4e3198584979f) (w 0x1e7c4ce895d0d21 0x14b430f8ae50bf2 0xe5c5818a491276 0x1fbc2f48bcb101a)) (q (w 0x1eac33787f7179a 0x11fc1af82b90ffe 0x16c440384d1100a 0x1fc426888050d76) (w 0x1e9c5d0493b89a6 0x19bc46283c9072e 0x244447988d70f9e 0x1abc35d891909aa))) (q (q (w 0x200443e84d51222 0xf265348a351276 0x24ee24b82cb0c95 0xf261e48b99115d) (w 0x28124cec38305e1 0x1d5251ac0d3092a 0x1bcc3a84a698392 0xccc19a85b901f6)) (q (w 0x1bce13f81f281f7 0x1a3c5ccc96705b9 0x6c44d087c29743 0x21c442a82e90386) (w 0x2f2e1aa836506ce 0x2f36334839d0d45 0xfca4e6c6311399 0x6525eac2cf05a2)))) (q (q (q (w 0x3344d24bd78456 0xc641874bd98cca 0x7c43674bdb858a 0xc741d9830b061a) (w 0x2f7631286a08d9f 0x2f7e31e86470b3d 0xbaa5f0c47f0855 0x2f8e0db82c706e2)) (q (w 0x2f9615b839d05f1 0x8b24d1c2af1345 0x40c1a64be78322 0xb4c50e4be985aa) (w 0xb860d482e0943b 0x119a5f3c27717cd 0x18cc25f4beb88f2 0x2f2e1ad8bca97db))) (q (q (w 0x2fbe1b2835b10e1 0x2fc61cd815707b1 0x2fce445866f1141 0x12aa5fac1bf15b5) (w 0x15ac2d24bf78c92 0x6f40d687c297f3 0x2ff64bf871497f7 0x12b25ffc5e50b1d)) (q (w 0x14242554c018812 0x12b401280f29807 0x301e2b8864a980b 0x129a339c673135d) (w 0x19c43394c09891a 0x19240a7898c8ce7 0x263626084c515ba 0x161a605c41f01dd))))) (q (q (q (q (w 0xc4a606c69b0c7e 0x303e167866303de 0x2582608c36707ad 0x2aaa609ca79073a) (w 0x23a260ac6450c72 0x17041184c17891a 0x6e402c826104ae 0xb8c36082de8463)) (q (w 0x306620384a88d83 0xb8c16e80af11c9 0x307627a84aa9837 0x2fc41cc815d135d) (w 0xb7260fc3d707ba 0x1a420fec2f703fa 0x12b2610c4f70cda 0x2d8c43b4c238c76))) (q (q (w 0x16942cf81d70bf2 0x1cac0fe83d696c7 0x7f615b873d1316 0x2b1e1c18ac71355) (w 0x3096350899105f9 0x1f0e16482cb0f85 0x1a42613c35505d5 0x53406b4c29983a)) (q (w 0x30ae26c850081af 0x30b642a85d31169 0x1a3a597cb2f05f5 0xb72617c66b0b9e) (w 0x194c52f4c31856e 0x2f6620c8bd894bf 0x15ac4de86f30e65 0x30d62d588b69867)))) (q (q (q (w 0x283261bc16300fd 0x26f44584c398c9a 0x30f619282e89877 0x168261fc2a3153d) (w 0x1cca620c5ff0ae2 0x30da621c5ff0ae2 0x17ac34d4c3782e2 0x19342c24c458a42)) (q (w 0x6743614c478ad6 0x150432e84be9893 0x313637d86c89897 0x3dc079813f1345) (w 0x313e18f81eb0422 0x314607b813f01e5 0x3d2629c31f1289 0x315e18f8c558192))) (q (q (w 0x282262cc1d70419 0x1d041fe4a09863e 0x133445846bf8d7e 0x1b3e33186ce8e83) (w 0xc4262dc0c501e5 0xa641d9807f0192 0x1a3a14cc3270556 0x2672155c66b0b9a)) (q (w 0x177411143118cae 0x113416b8b908cd7 0x20d216bc0110012 0xb5a4cec853033e) (w 0xc8c17642d78026 0x275262fc2cb18bb 0x6524eac655036a 0x2e5a630c27904fa)))))) (q (q (q (q (q (w 0x169a631c67d0d0e 0xc222d3c6610832 0x20845a7430993d2 0x6bc1fa85a49043) (w 0x2aba4f4c56b0382 0x2541074aaf85a2 0xb3c1fa40958416 0x10560128414969f)) (q (w 0x319616781ef061d 0x84a633c04d0425 0x10542114c69809e 0x105621d846f08e2) (w 0x1e12635c38305d1 0x9e41164c6d8596 0x2e561bf8b9498df 0xbb2638c3671405))) (q (q (w 0xb244ec4c7386e6 0x6b40de876093b3 0x31de0e0821298eb 0x17ec3504c79808e) (w 0xed425f45fb873e 0x12ba1dac4190e66 0x1d6a63dc4bd0c8a 0x6e4109475b859e)) (q (w 0x82c011821098fb 0x79c1e2830a98ff 0x320e16582ee9903 0x321601c803b061d) (w 0x15b428e850b0011 0x31ee25e841318f6 0xfda643c1030211 0xbba644c1ad037a)))) (q (q (q (w 0x322e2488c890c92 0x1fda646c0530245 0x323e40587f106ca 0x52e187814b0615) (w 0x32461bb81030255 0x324e2b981e50b41 0xfe264ac649097d 0xeec1854c978ae6)) (q (w 0x26b264cc2cd03ce 0x101c54849ad990a 0x7ac3318bf89937 0x18e43168586993b) (w 0x23646378350993f 0xb5400780050896 0x13ac2a54c6f821a 0x4540874ca1829e))) (q (q (w 0x92c1a6809d08ce 0xac01182470482 0x1d82123c055000a 0x92e48680130022) (w 0x328e282850f0025 0xd42652c9670d29 0x314406e4ca7844a 0xbba602cc051953)) (q (w 0x241254cab837a 0x40c3b0424b921a 0xddc096812700b2 0x9e414085c8995b) (w 0x88a657c6370c72 0xf420d42238366 0x1f0e16387c28837 0x2d42631c68518c5))))) (q (q (q (q (w 0x217c5ab4b51915a 0x2d2e2b88b4a96af 0x2de25cfc5ed173d 0x17946234b798c9a) (w 0x2abe3328aae988f 0x2ada5b4c5ed16d1 0xe041524ab7892a 0x32c62f38ab2854b)) (q (w 0x2f5a559c56b1565 0x19945554bd785a6 0x320632f8c809557 0x277a4d3c64f134d) (w 0x194c64d4415882a 0x31be3438c6e9937 0x1fea111c5e10445 0x23c446c47fb85aa))) (q (q (w 0x2b1e32b8ac691b3 0x30fa606c64d1819 0x194c63d4c3f8bde 0x279664289e498f7) (w 0x2dba3bbc2d30eed 0x207c3d64b6f8cca 0x8c600382308f5b 0x12aa35fc3ed0d7d)) (q (w 0xc7c58f4cb38cae 0xed633083b4963f 0x32d623884750b45 0x269a5ebc57517ad) (w 0x2c63749a7891a 0x2a063328a8098df 0x317258fc00b163d 0x3b262ec62d0c7a)))) (q (q (q (w 0x273265bc3270092 0x32ee52f8cb9880e 0x29525e9c64517a5 0x17fc2e44a55820e) (w 0x4aa65ec2250bba 0x17745cb4cbf820e 0x75c5c24cc18bde 0x15cc0d58af2970b)) (q (w 0x1b6c0af4af385a6 0x330e18e830c8db7 0x33162f385d9172d 0x6660d081990d85) (w 0x2e4422484470d11 0x1a2627e86948343 0x227260dc3651835 0x2dc2663c931073a))) (q (q (w 0x12bc095868508c2 0x40c5f48ac111b2 0x70c3c3800b0922 0xb1c17888950362) (w 0x164a46cc3730cae 0xb241764593892a 0x1e7432b80230892 0x225a560c03705d2)) (q (w 0x41c1a64cc989a2 0x95a666c6871997 0x142c5b84ccf843a 0x1adc4504cd18a3a) (w 0x3356621889e99a7 0x235266bc5d90b0d 0x8ac3c348d58d0a 0xd2266ccbe90696))))))) (q (q (q (q (q (q (w 0x5d45394cdb8452 0x176464d4cdd82da 0x227c2d5889d19bf 0x334435d89391886) (w 0x334c1e9834f112e 0x33861918a7099a7 0x29ca671c32314e5 0x48a539c51302da)) (q (w 0xb240888787004e 0x195c17482ed0f3a 0xb1c67182ec99cb 0x33841764ce38cae) (w 0x21bc289889b0cae 0x5140914ce199a6 0x2b04672802701da 0x13543f9832305d2))) (q (q (w 0x338416482cb0f0e 0x334444d8a7319c6 0x334c43785130a16 0x1a7a0a2c89b1992) (w 0x2ed2539c6a304de 0x1641304ac18592 0x51635d8144976b 0x226c26884a9112d)) (q (w 0x4b40148cd38d76 0x5140968061028a 0x338e0da82f099c3 0x4b4670846119a5) (w 0x1e545014cd3828a 0x3dc5384ce18da2 0x2dc43428cd894e3 0x16c444e4cd9820e)))) (q (q (q (w 0x12ac41a865319cb 0x339e26a87f3064e 0x226c673848d1271 0x1344674c89719cf) (w 0x234538889b028a 0x226c0a28cd3025a 0x339c1e44a718d76 0x20d419181450d76)) (q (w 0x17245b843c98642 0xa0408286310c5e 0x2b0403f878705da 0x51c12481b104aa) (w 0x49c258805d00b2 0xf443df8895025a 0xa9c1e486b107d6 0x16521e4c14514e2))) (q (q (w 0x1e3c16e868f032e 0x1cc42db82790da2 0xe3c0a3833500fe 0xf4607c835f0572) (w 0x1aec1f5824f19d1 0xf4c3df889507a2 0xf244378bf3054e 0x15c44586b71142)) (q (w 0x5140938a71025a 0x17bc2ee8b708793 0x15c094894b020e 0x5143df889513da) (w 0xf461e48a71054e 0x16409387fb19b1 0x93c44b812d00ba 0x236466445958f7e))))) (q (q (q (q (w 0x1aec44d859510de 0x1adc45083c907a2 0x5141e98a71054e 0xf265cc8a78828b) (w 0xf463298bd3095d 0x22fa0a2ccdd0289 0xebc1a445958826 0x191431985868ff7)) (q (w 0x1a1c4788a4291b3 0xbb2521c377020e 0x298c16f4a71858e 0xbda531c71712ba) (w 0x23c0304b998746 0x129a5f9c1270256 0x4a669c4010a3a 0x6c418845f38be6))) (q (q (w 0x9742f781d099b3 0x17d42f1801283a3 0x31840a3807e99bb 0x174009857511aa) (w 0xb4c0d58af5168a 0x340038a4306ee 0x9542e44ce78442 0x1edc1e78c610502)) (q (w 0x15d446a8685028e 0x15c00989ed149a 0x290c1bb82d300ba 0x33a6110800d000e) (w 0x17ca05dc2b70175 0x147400945f38bc2 0x290c1bb812911aa 0x33ae110800d000e)))) (q (q (q (w 0x742676c6690a5d 0x290c3cd8ce799ce 0x51c674800d000e 0x8841bb834b06a2) (w 0x17cc12f4cef85a6 0x144c2b345f38366 0x336404c8ce699e3 0x290c1108ce905a6)) (q (w 0x339e1bb800d000e 0x339c675834319dd 0x339e1698cd919d2 0x3457a82a11471) (w 0xb4c66c81d09473 0x8841a480ff1472 0x290c673877700ba 0x1e6c1bb800d000e))) (q (q (w 0xddc673834901fe 0x2bca51cc221001a 0x33a43bb4af383ca 0x1c521837700ba) (w 0xd944464777801a 0x1d263a4834899b3 0x33ba673c5b1125d 0xddc12f81b10cfa)) (q (w 0x2132674c2210eee 0x97c0d58ce919ce 0x290c11087770be6 0x17ce1bb800d000e) (w 0x290c2f98cdd1981 0x1a8a2f9c00d000e 0x267c5f28aff95fe 0x189c17b4cdd92ae)))))) (q (q (q (q (q (w 0x33ae2d8891299d3 0xd3c4624cf39086 0x24b40d1888499eb 0x290c2ee80128347) (w 0x97267bc00d000e 0x235407f8cf70f36 0x290c11087770026 0x23561bb800d000e)) (q (w 0x48a0fbc27303ed 0x1ddc0d88cef0686 0xd0e006809906ee 0x1ddc1a185ef04bd) (w 0xd0e46a83770442 0xddc11087770e31 0xd0c3a4477791aa 0x8841bb800d0eee))) (q (q (w 0x1c663cd87188687 0x20ca3a4c9c512a5 0x280a3bbc8830b62 0x290e1b38c1112be) (w 0x33be0a58c9900fd 0x33de290850d0025 0x257e54b895f14f1 0x33e62d58cb51209)) (q (w 0x208267dc69d079d 0x262c53f4cfd86f6 0x3406203842299ff 0x15ac5b14d0391ea) (w 0xadc1ce82f69a0b 0x34261928c689a0f 0x13c3ff84d31a05 0x340e238846f13be)))) (q (q (q (w 0x17da685c28d135d 0x111421d868b1a06 0x343602789de9a07 0x242435a8d0f95f6) (w 0xbea681c8411a06 0x275c53c4d118142 0x230c48683651a0e 0x75c68786bb0d5e)) (q (w 0x343e2d5890493af 0x172c4eb889503d6 0x240422185ed1982 0x275e4208d030bd2) (w 0x277c5ef820905dd 0x105432b85ab120a 0x6dc480847108ea 0x340c2f489d710f6))) (q (q (w 0x19944c442099082 0x24024ebc8f911ea 0x340c10485e919f2 0x2f7e1b28a788413) (w 0x33e6145836712bd 0x281a681c485140d 0x11d42b5859f0cc2 0x16bc4824d1388e2)) (q (w 0x344e35d8d131a2b 0x345e2388b071a29 0x225448286630a55 0x345c486895f0b5e) (w 0x344c461828b06ce 0x17a42f2885f1212 0x8242e5847108ea 0x24162d889008a57))))) (q (q (q (q (w 0x340a104c2090a56 0x275a295c47108e6 0x11c423984cf09a6 0x340e32b8b9493af) (w 0x2b6a5ccc2bf1731 0x6e45da4d13836e 0x345e0ae86cc976b 0x16a268cc6af1219)) (q (w 0x71456b45a996a6 0xe7468c4b538caa 0x71c0d987529a33 0x346e31c81948ea7) (w 0x2252554c6651551 0x130429580b7136e 0x267c5b988f915f6 0xe5c1eb873712ae))) (q (q (w 0x2dce47e847108e6 0xd545b98cfd16a1 0xa1422184450876 0x237221dc90d1186) (w 0x31c5208989021e 0x14ac26088f5079e 0x1ec2398a0709a2 0x23f4238844300fa)) (q (w 0x1adc35586b50876 0x82423784750c3e 0x1ee35a88fd15f2 0x110e162831905d9) (w 0x110c0f98cb51a29 0x210426a87ff0f26 0x217c43d82a30ca2 0x22b45b9835906ae)))) (q (q (q (w 0x230c142807d00f6 0x1ad421d88fd121a 0x11d430f86b70d56 0xc3a03dc20908de) (w 0x262447a443b818a 0x11c42398a0709a2 0x343c480444591fa 0x134439988f51976)) (q (w 0x23f42228639140e 0x327a222c4750412 0xc64177452b8ea6 0x101c4824793858a) (w 0x21ee23784710846 0x210643d8d0d1081 0x15bc2958bed0b0d 0x31c1f982b30ea6))) (q (q (w 0x108c0228d0d0982 0x105426588f913be 0x1cc239884111ea 0x187c3e6847100fa) (w 0x11d423782090d76 0x94028407d888a 0x1cc15189df0846 0x11bc23a861f08e2)) (q (w 0x2402039c07d0412 0x34642118a43080e 0x134c4eb88f5112a 0x1cc42f847108de) (w 0x1aec35788c3121a 0x11bc104861f050a 0x1ffc03d890908ea 0x195c176407380fa)))))))) (q (q (q (q (q (q (q (w 0x1f40398afa80f7 0x1f64cf8ae480e7 0x724104c49107ed 0xafc17b4415836a) (w 0x11be24684ac888b 0x11c618e816d07d5 0x2ac2239c65705e1 0x16409544758caa)) (q (w 0x1d4e0de82e88a57 0x2a8a3e6c16d1629 0xf5a3ffc665059a 0x217e1ac88418722) (w 0x28ba43dc35707b1 0x10644c48b6f09c6 0xb3418748958c8a 0x21ee1cb887a915b))) (q (q (w 0x147c284851b1041 0x14742858b969187 0x21aa46ec917105a 0x108a47acb9f0bd2) (w 0x24c02848f988fe 0x24062498a5491fb 0xc0c2d249058a0e 0xc0e44a8419134a)) (q (w 0x24262b886851979 0x2a3a486cb0505b9 0x9425449d78832 0x12a24efc1b9041a) (w 0x24da503c57f07f6 0xd9440c4a8f95b2 0x103c2544aa3905a 0x233c1b488569563)))) (q (q (q (w 0x11940964ad99446 0x1dc4261446580ba 0x21b41b4893695f3 0x2c1666c88a095f7) (w 0x2c5649983651199 0x2d462b585e914bd 0x1fa4a4c0731291 0x1cc4f6407f80e6)) (q (w 0x1ede03987b693db 0x260a50dc0731435 0x1cc4f8498380e6 0x2a0e0398a8293e3) (w 0x279256ec07315b9 0x1cc3cd49e580e6 0x28a60398a288f37 0x29321dbc073076d))) (q (q (w 0x1cc5894a4d80e6 0x26603980989627 0x4a1d9c0730765 0x1cc14a401380e6) (w 0x2d660398b58852b 0x2c7a34bc0730d2d 0x1cc5864b1f80e6 0x460398010961b)) (q (w 0x268a004c0730011 0x1cc36749a380e6 0x2dce0398c368d9f 0x26325cfc073189d) (w 0x1cc63d498d80e6 0xb5e03982d697db 0x28e214cc0730531 0x1cc2f94a3980e6))))) (q (q (q (q (w 0x30de0398ca28be7 0x27720e8c07303a1 0x1cc46a49dd80e6 0x1c66039871891ab) (w 0x33ba1a1c0730685 0x1cc67b4c4f80e6 0x31ee2898c1680e7 0x25ae0dd856b12d5)) (q (w 0x328e32285cb0b0d 0x5206bc0d7097d 0xec1844cb585aa 0xf42624cbd8072) (w 0x101c6234cd98072 0x33de28f882a99df 0x297c0cb85cb1741 0x33f620484a89743))) (q (q (w 0x243a686c2cd0c95 0x28da5e1c9151786 0x14745584a37859a 0x4c004877c9563) (w 0x4c1f94d0f8022 0x10342268d158022 0x8c212440d8826 0x102c559845b0b16)) (q (w 0x124c24a83f7103a 0x26f401d84190ad6 0x116e00481ca8827 0x4400480130029) (w 0x4400987809a33 0x7c403f4d1d8012 0x2d3e1688b4e9a3f 0x272a669c48d19a5)))) (q (q (q (w 0xdec1a64895912a 0x4fc047817c9397 0x2952690c1270256 0x10342c54d238a8a) (w 0x349e30086a89a4b 0x14a42ef85f11a39 0x34a62b5840714be 0x34ae24c88c311b9)) (q (w 0x34b60f58b4f17f1 0x3462697c1071a31 0x1aac4994d318a36 0x34d62468a8a9a67) (w 0x19fc4fe4d378ca6 0x169463f8b4e9a73 0x29da63fc64703d6 0x22ba53bc9770ba6))) (q (q (w 0x245a69dc8c506ae 0x22e269ec8c506ca 0x51440a4d3f86ae 0x2c001877c828b) (w 0x20641ab88169a83 0x34fe69f88ce9a87 0x34fc5df83651149 0x18142d14bbf85b2)) (q (w 0x289e51387f69a7f 0x80a6a2c95d1655 0x187a56ac3d715aa 0x10c079455f8abe) (w 0x31fc04c80ec9a8f 0xc7c0f58309061e 0x152435440998086 0x352e0b580f69a93)))))) (q (q (q (q (q (w 0x352a6a6c04b00fd 0x32403f4d4b8096 0x2c4c185830d03e2 0x78c50c4d4f990a) (w 0x32145898a289433 0x354e0f785a49aa3 0xf2a6aac6810819 0x12a2154c2a902d6)) (q (w 0x18442d043cb8a3e 0x25164d189448c23 0x10326abc4030025 0x1f2452a4d598a16) (w 0x4400987668f93 0x5ac03f4d5b8012 0x357e00887889abb 0x3ca480c5451201))) (q (q (w 0x32c03f4d61818e 0x5dc0b3807e9ac7 0x359e3418be89acb 0x35a634085450d51) (w 0xa660f582990421 0x35ae18f81eb0611 0x26346b6cb4f061d 0x2646b68bf89adf)) (q (w 0x20ba5fcc31f03d6 0xaa43db4d6d9482 0x35be04c8d6e9ae3 0xc746b281f113c5) (w 0x35ce0b580ee93c7 0x12a26baca41040d 0x1a040094d7789ea 0x4c6af4d798cfe)))) (q (q (q (w 0x251c6964d5f8012 0x40c0544d2d83d6 0x35f602780f29af7 0x354a6bfc31f019a) (w 0x2be40544d538ae6 0x2be6168849501a6 0x198c0f883bb0625 0x29fc4e2874c9b03)) (q (w 0x3616208802c9b07 0x296a6c1c19f1b05 0x29fa52dc2cd018a 0x1c4434f4d87938a) (w 0x2efc4434d8994e6 0x16c0964d8b97de 0xd644284d8d8a42 0x21326c7ca2d10e2))) (q (q (w 0x21426c8c83306ca 0x288e511888706ce 0x2da2632c66318c9 0x1643d74b698bb6) (w 0x365614583dc9b27 0x972140c2810b41 0x9dc0fa4d978f36 0xf5a6ccc3130696)) (q (w 0x49a6cdc3630516 0x1e6c1304d9d8a1a 0xc4c0c8834a9b3f 0x40c454807e8323) (w 0xdc6a648a98016 0x8ac62280129a9b 0x6441a581070c5a 0x36641bd867d1396))))) (q (q (q (q (w 0xe5c04583d68323 0x21ec5c587730db6 0x272e33a82b906ae 0x1a6a043c0870db5) (w 0x36663268b8b8bca 0x1b6a6d0c1610245 0xa3e1eb83d9051e 0x64633e82cd0321)) (q (w 0x272a6d1c5e91b3d 0x1e3c3cc85b70e7a 0x20dc1b9880e9397 0x2db65b68bda9b4b) (w 0x2f6e0e481b50029 0x35726d3c6751701 0x5ac0764d5d82c2 0xfdc3e84da98092))) (q (q (w 0x3b40b0807e8fa3 0x1e026d5c0431b52 0x1eba6d6c1ad037a 0x1b6a6d7c1ad037a) (w 0xf641eb808b050e 0x6b40de80149b63 0x36d64d18a2a9b67 0x36526c3cd8710f5)) (q (w 0x318c50d4db786c6 0x19245a78aaa9b73 0x1fc6a68d729b77 0xf626b9c3bd0776) (w 0xdec0c84dbd8aa6 0x64401e8d728323 0x19f4530866515ba 0xfa0c8c37b059a)))) (q (q (q (w 0x67c6db8ad502a6 0x1024016403f8516 0x16ac54688489ae7 0x210c2668845091a) (w 0x3ba6dfc4d10b5e 0x138c20f854b0286 0x123426184ab095a 0x21126e0c665134a)) (q (w 0x3346e04dc3899a 0x37162d788389b83 0x3cc078809313c9 0x371e33280cd0127) (w 0x210a6e4c045169d 0x13344874dcb8b5e 0x371c6e480f29b9b 0x263633280cd131a))) (q (q (w 0x36fc6e4c5af108d 0x64420c8adc9b7f 0x19f45308665019a 0x36820c8c37b059a) (w 0x1cf401f4da181fe 0x32841a6403f8e0a 0x2a0459487711943 0xfa6e7c0cd059a)) (q (w 0x194c6e0403f86c6 0x16c4268892d122a 0x34a448e4dc1923e 0x6460c8877f1a53) (w 0xfc33487a7132d 0x198c430891719e6 0x371c3318303019a 0x10645568dce807f))))))) (q (q (q (q (q (q (w 0xfe166803f06ee 0x1764254850b1a39 0x194c65d84071962 0xfc3bf891d0ad6) (w 0x81c2d884d10322 0x21f201fcdbf1b82 0x21fc6e384d10606 0x36fc6e08663007e)) (q (w 0x81a01fc4cd059a 0x371c3bf865718e6 0xfe166803f0632 0x310c3198d530825) (w 0x19946798a050832 0x12cc0668dc117b2 0x34a20c8c4d11b7e 0x2d4443143038b62))) (q (q (w 0x21fc2d88d83123a 0x1dfc26688b11b82 0xfe01f8dbf0322 0x6462668303123d) (w 0x6d425684910f01 0x16c448e84070392 0xbbc181c657099a 0xc646e3877f0cae)) (q (w 0x210a01fc03f058a 0x36fc42584d117b2 0xfe01f8dc3007e 0xd8c0cf8a111b35) (w 0x265e26888c48827 0x2f644634a11807e 0x8540ca4aad899a 0x23345568a109a53)))) (q (q (q (w 0x2d2201fc03f1b7e 0x1140774a1199de 0x53c0a18c0f07ee 0x2a040668add0982) (w 0x1f645928a350832 0x123c2564aad8cc6 0x297c65885d91a32 0x2d242b58653080e)) (q (w 0x36fc4938aad1222 0x280400a403f807e 0x120c2144aad880e 0x1c5c53682dc95bb) (w 0xf6439b8739133e 0x303e0468060964b 0x243a6dfc56d0b91 0x22b41e64dc189a2))) (q (q (w 0xec03a8077197a 0x133448e40778072 0x130c3738c78915b 0xc243248dbb03ce) (w 0x13c06680f5061a 0x26c4f246e7863e 0x27cc5ea80c501ea 0x286421484270816)) (q (w 0x27ca04dc04f063e 0x101c2134dcf9456 0x373a6e9c04f1ba3 0x373e02789a3150e) (w 0x37024c6c31f1319 0x3346b74dc1899a 0x35be0f58663063e 0x2092140c5730501))))) (q (q (q (q (w 0x27a45044dd5899a 0x231a4f4c1eb0cc6 0xfc4c68dd7899a 0x376e4c6803e9bb3) (w 0x18d43248bd50959 0x3c46d4804313ca 0x373a6eec31f01e6 0x316c0798c510072)) (q (w 0xfc18f877f009e 0x22c26edcddb0836 0x65c0a98c991b0e 0x352c50480f700fe) (w 0x324266887f009e 0x1dfc331831f1bba 0x198c03b8d6f1baa 0x376401f831f1bb6))) (q (q (w 0x35be4c6877e9933 0x13c62d8c511b9d 0x1f6418f898d0836 0x35be64c803f1ade) (w 0x319418782d10029 0xa043ad4c658cc6 0x314064801500fe 0xc7c021804918ca)) (q (w 0xa060f586630fb2 0x35bc14087d9173d 0x315a140c03f1932 0x268c15780c913ca) (w 0x6f4109475b863e 0xb1418f875b13a2 0x1dc4c6841b0136 0x1d6e01f831f0502)))) (q (q (q (w 0x2864205803b07e5 0x109c4e8831f12e6 0x32ac4b9c31f18b6 0x1d6c31686650836) (w 0xfc18f8281058a 0x32241f984ac8eb7 0xbbc6558039035a 0x25124f2c65701e6)) (q (w 0x198c0f580770296 0xc7c62d89e50eb6 0x13c14082c5007e 0x316c4f2403f807e) (w 0xa06162831f009e 0x24aa3adc06f0799 0xfc48c803f09a2 0xfc2d7893498cb))) (q (q (w 0x2d2644c03f109e 0x291a64cc2bb057a 0x322401f8c6517b2 0x24ac4c68a3c98cb) (w 0x35ea01fc03f18ca 0xe5c445498d892a 0x7243c34c65873a 0x7240da87569913)) (q (w 0x35ee26888429adf 0x16942cf81890de5 0x36760838d9c9b0f 0xf3a6e7c28b1821) (w 0x2d846cd4dd58282 0x31c4c64b6186c6 0xd940fe498d85aa 0x32260da8c8883fb)))))) (q (q (q (q (q (w 0x366e019803505f9 0x34c268bc1571a2d 0x18f464a4d318a12 0x263464482f0992b) (w 0x361c5064c89858e 0x376620c86610ad6 0x3282664c03f1991 0x2ca450287710c92)) (q (w 0x14b42fc85a89943 0x75c3128a6d0d42 0x16a633082fd05f2 0x33cc536c64d1bb1) (w 0x13446edc5af122a 0x34126eecd7b007e 0x245433486610832 0xe74268887d122e))) (q (q (w 0x13446794d058b5e 0x37746648d051bbf 0x1df2682c77f1af6 0xbc26eec1b50392) (w 0x2dc2d44de18386 0x378e20c8b290b53 0x378a6f2c5af1229 0x376a6f1c99f12ae)) (q (w 0x1b944304ddb807e 0x2b943d3873d1b9e 0x1cdc6e74de7873a 0xe743728de310c2) (w 0x33cc48b8de70a5a 0x33242688de51bb6 0xa341ed4d059a0a 0x34146bd43db82ba)))) (q (q (q (w 0x2f7417b4d059b82 0x265a5eec26704d2 0x329c0084d059a0a 0x426edc2d50206) (w 0x48c093805d0a1a 0xd44112821d1baa 0xdec16a810317d2 0xe244284de58cfa)) (q (w 0xb1c6394de7870e 0x7f43d38ae498e7 0x26443514de9873a 0x43a6f5c6751732) (w 0x1140164ded828e 0x121c24480be9bdf 0x1226205858e890f 0x33926f8cd751a09))) (q (q (w 0x15445954df3951a 0xd946f481fd0f32 0x2a346738df5873a 0x325a673c48d1be6) (w 0x28145438b63018e 0x212c3308cd90832 0x19a454688490b56 0x339c41a884d073a)) (q (w 0xfc682848d1be2 0x339e2668898992f 0x341464b85af0321 0x24820c8cc971b86) (w 0x339c6fa8df3899a 0xfc64b81911b86 0x21ac1ad88548323 0x281420c85a8992f))))) (q (q (q (q (w 0x339e6f886bc8b53 0x15926f8c4cd10fd 0x16c448e43038606 0x13342d7891f0606) (w 0x6446738dc31be2 0xe7466e41919a0a 0xd2c6f683508607 0x2ac4112800899bb)) (q (w 0x123c24883f70696 0x28e41bb86490c82 0x263451c87849563 0x15940c489bc9473) (w 0x23342d888cb1866 0x34146eb88390b5e 0x23320c8c03f0322 0x16a62d48ce78b56))) (q (q (w 0x255c4cf8aff1121 0x16bc6ec892695ff 0x19340c8803f108e 0x34160c88b490efe) (w 0x175a6e1c6e510c9 0x1a8427f85b50b62 0x2d843488a7909b2 0xd946f487990f4e)) (q (w 0x19a41ce81fd056e 0x2b942968de29bb3 0xe746f6c737133e 0x37d46e78dc29beb) (w 0x211c2d78927073a 0x3764440877f1252 0x237c42389111252 0x226c6828b4911f6)))) (q (q (q (w 0x34160c888c9007e 0x249a6e1c6210d41 0x64442385af1422 0x114c6154a119a0a) (w 0x2f7c59586a10b6a 0x37a40fe87990f4e 0x2844494866906ca 0x226c1ce88df11f6)) (q (w 0x6444648847007e 0x34626fbcd050932 0x1b945a44df98bb6 0x211c2d7892710ca) (w 0x37f62e58cba9bf7 0x290c4af8dff924a 0xe746fd828b06ce 0x22045088929108e))) (q (q (w 0x226c4648d051bee 0x1e1a0c8c03f0322 0x6f43c34a11835e 0xa4c6674d05835a) (w 0xc940638d7c999f 0x28460e08a109bef 0x1a926cec37b1b39 0x982236c46d08d6)) (q (w 0x26343c14dfb9392 0x6fc0e081af10e2 0xc940df82ea9c03 0x194419282ec85d7) (w 0x26843a987849c07 0x36bc1744e0593b2 0x26e45d283251342 0xadc4c083029373)))))))))) (q (q (q (q (w 0x29427086f08607 0x2f9419a83a70d46 0xe744ab85b7133e 0xe9e1ab8675056e) (w 0x1eba378c04f01dd 0x30e457b8981835e 0x3114286881d0ada 0x244c3268d990bca)) (q (w 0x19f465089150b56 0x14342954ba5931a 0xde4202881d020e 0x1ebc0dc8059005a) (w 0x17ce027868b0be6 0x19cc3a283ff08a9 0x155c14386a30d9a 0x8f411d85530aaa))) (q (q (w 0xf641eb81a5034e 0xd8c1ed8c3117e2 0x1cdc3d085f310c2 0x1c9c4ab87250e2e) (w 0x2e9405b88910e46 0x235c3e78191131a 0x2314664839d11e6 0x8ee268887d0efe)) (q (w 0x154c1428c591bd5 0x29fc43d8841032e 0xe9e1d387150e6e 0x208c11d88af1a76) (w 0x2314664839d01be 0x21f40c8804f099a 0xe9c457423b89a2 0x208c11d835506f6)))) (q (q (q (w 0x33241ce80df10fa 0x134402784cd118a 0x64426889b90322 0xd0c3c1423b8d16) (w 0x6dc17443a7931a 0x37ea1ffc32507b7 0x2b9222ac0590372 0x1e644cf873d1b7a)) (q (w 0xd0c3c245578f1e 0x2df457245f3931a 0x155c34885510aaa 0x1d16334839d0ce7) (w 0xd9c43e83ff10c1 0x245c3a2835506ca 0x8ec2688897118a 0x35d411dc191007e))) (q (q (w 0x247c0f28c4087ff 0x1e0448e8d1d0b56 0x124420384090802 0x2b3c1e5863b091e) (w 0x193c0c884cd040e 0x2cfa1ffc3ff0476 0x50c2a54745864a 0xc9402789e48287)) (w 0x1373 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(15,129659803073003585993244677),(31,1144037463540818073),(40,756688309946753156),(54,14942214005766452543494),(57,1139539363417579677),(59,9372053980518251159687),(61,959370087072440498),(62,1860056473481756734),(63,95668115996806),(67,237708063293524588112805699590),(73,9076626847213796139158),(74,828755251310133393),(76,609136321546759363522636857477),(77,74357387406898796095021190),(90,207993875130454222513822023684),(93,11437373172956055117849),(95,10256777031044749778962),(96,1744450650320982405170890815881220),(97,959369535638675603),(107,609131486839735705318500524178),(108,963857191877664914),(109,963870386419859607),(110,963870386419851410),(125,28683330126454147512456834814838543505086860214290),(132,959369535303106707),(161,1144037465621479585),(162,106115490037814),(165,9076626847213796245663),(200,9371954901325375021183),(204,119988322805682997972582406),(208,42208100642531449852036821725117202564),(209,8486529193584326156325),(230,1026919682631073957),(232,539798683283568282616250826892),(234,11363577188362316185625),(239,10847144907794660253730),(249,819750800968704162),(250,1035923583082487970),(251,1035927981732987047),(252,1035927981531652258),(254,130870831952070099880812585),(259,156),(260,959382729979379844),(269,71333560125764589394886819),(273,8671001142324062691491),(280,465521676315952699018717667461),(285,76775054641742658860474465),(291,22838394147670992534588661047346903572227323732101),(293,1144042962843959422),(295,435807185773713844138603446325),(317,131403183644834),(320,959367338091946137),(324,11806488200064943906857),(327,435577381976939552254095756204731376271366),(330,58337570675921678262050950),(332,4990044749133920792454660816437382),(338,8707732492637753811089),(340,95118293147793),(341,1711436585059000380),(363,5071211541165355067697820354396340),(368,11363649242107861958661),(372,103366442524836),(373,73752924452054386326446233),(377,11437445230550093021225),(385,8377244297791917118959540488298549),(388,855785096552431766),(392,7859128224800969097373),(417,102815948365981),(420,855787295844155546),(423,995364242830393397),(444,9335110950025413558412),(450,139100905971756),(467,532370740816387577713446125620),(473,869299743725060230),(474,115460939186890867376906362),(475,1148524020670529670),(476,3137917),(484,38388006945204652346851364),(485,139102516707485),(488,1062975420906512580),(493,846777897163530409),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(510,1459212463857246212),(511,76776124606942129542914145),(518,1053968221517553861),(521,2398355981899217051668),(522,8449568168490229342342),(525,15436792007),(540,14942340130748496445506),(541,74355727132375418844422291),(542,923326993851793540),(545,1098981675453816985),(546,1396149973305188390),(547,986377388634980484),(548,1058434982672908420),(550,128657491853447),(554,584364524439556021484717080620),(557,579421832369809290518511001762),(562,61964385023750113577926813),(566,210015244378174),(567,134154848739524),(568,58337681405931214381228185),(569,959370086871089316),(570,1031427680909017261),(578,999917328065290393),(579,10256772556582583205911),(580,129757741351045),(581,15052948535398095282194),(590,2498849),(596,14765695172),(600,869295895300309149),(606,1031448573777354885),(608,122060220711062),(611,1013428126947205273),(640,262472305979671137239970709570),(658,1135030266232471708),(660,139102919499972),(661,8117414164280441520261),(663,14093884496543493054526),(664,227057338966066),(667,12913153249393756520478),(668,12913288357382577635358),(676,1008928926708973726),(677,1144037465621479582),(678,1144036915530088606),(683,115154870354291435214716988),(685,125907236135081),(687,1071986468787577008),(688,1108009218089869510),(689,1071986468787560624),(690,127008962683044),(705,14093884496543895502887),(708,15100600344),(711,129757741613220),(713,1108007568553484435),(714,1031445275242553477),(718,135255702692038),(721,130857387475110),(723,130857387614374),(724,63476924878084557531353234001357160503),(731,3383611),(747,269902968788186869195566759980),(761,532372252231916513031848230976),(765,14093884496543895527471),(766,1648378493627318318),(776,9408947490108965511334),(777,1144045712696983726),(782,9076838540037057724553),(789,1945622115810689074),(821,8670816488142069334179),(825,38388007008275388900556860),(827,139105067114622),(836,14020088505352818630716),(843,869292046472691846),(863,25390246427773483714920452),(864,983017480915942727563469815814),(865,14647012050793696116740),(866,1026915284316102803),(867,125352782102624),(868,14610172612439680614406),(869,15089733908562725355524),(870,15089787958356128956422),(871,69822587350213885338714246),(872,3449141),(873,3481897),(874,1878068121400131634),(875,3547417),(876,9003042553245503996109),(877,237708063293524588112805756934),(878,14462598659850004201478),(879,1896082519909613618),(880,14794640053176776130566),(881,3481959),(882,127008962420909),(883,609135718264535769011585228934),(884,3186967),(885,14462679751585358856222),(887,8080475632439965982867),(888,92919471218838),(889,1076460377775333538),(891,1744450644276205706123557501714436),(892,3318049),(893,3252519),(895,3350823),(897,3547451),(898,3547433),(899,1346637318593495086),(900,2251510887994791519974630409420804),(901,3547437),(902,193133457167108237248782532614),(904,33551602663466231138893870),(907,3416373),(908,61964385010237664622903430),(911,3144083010451462239192467322085426),(912,71032730632416633300484259),(914,3449143),(917,3547447),(918,1040449724577292441),(919,3416379),(921,130857387704535),(922,89070240825423),(926,3547457),(927,14499618272979467206722),(928,117660227215418),(929,3252549),(930,99517145022617),(931,8449410519962276364451),(932,1445688469426184212),(933,14610298737421724516418),(934,11806488200064876781609),(935,3514711),(936,15053020595190753755202),(937,846777897163497605),(938,774708206148550700),(939,756693807639068712),(941,9371810785588751483025),(944,1144003375592931454),(946,3514721),(947,1026909785281298532),(948,3416421),(949,3449189),(950,3481957),(951,89070912028804),(952,139653010940059),(953,792376530320781445275872280607),(955,125356406538292),(958,1035916984536039526),(959,15034138836),(960,963859390498111574),(961,810737003167514676),(962,864780198695960640),(963,819744202422255670),(964,729666712316706840),(965,126456052408487),(966,1134996176338190460),(968,1053966022695403578),(969,1098978926540390553),(973,97318390186118),(974,959370087072440467),(982,47152018080079915230937104),(983,954852191243370580),(987,75564763632451740893315206),(993,99517815881786),(996,4503237213223493965460985716383878),(998,58337681405925716353327257),(1000,73752592523240602730545284),(1021,7121289991997915218074),(1023,7932955738440927092889),(1037,1720497661725876286),(1038,1053962173800874068),(1040,128657491853468),(1054,65894279507321682803384404),(1056,11806208974139200823344),(1069,8080516166485946712196),(1071,11806208973589176516653),(1083,1396149973036736550),(1085,11806488200064876847136),(1096,1396149973036736534),(1098,628947897418284165925139046566),(1108,465521978473616115633981989011),(1110,125358687682657),(1119,120960574849203),(1121,139103926198485),(1129,16846069956),(1130,918837139931947165),(1132,129757741736100),(1134,1135035763789889620),(1136,1099008615502201037),(1138,14647012061241271173124),(1140,125908847075538),(1142,792721505616273548),(1144,986391134744920196),(1146,1067479014090506284),(1148,15101116612),(1150,756693258285949060),(1152,9408830389920846012573),(1154,8302034752697527656605),(1156,129208119943341),(1158,38388006873147058308923428),(1180,123159665098806),(1181,75566940623001157109194899),(1182,9003042553245571104865),(1183,1144045712361414830),(1184,14362542177),(1185,52594619603403980974112900),(1186,69822255308815611099938950),(1187,1031425481080356997),(1188,1013405584475791494),(1189,584365431650461100515561529484),(1190,1711436585125773371),(1191,1135036313546424476),(1192,2150158270771006118228631549427716),(1193,1387141674270367764),(1194,1387141674538803236),(1195,3383607),(1196,2629943),(1197,1445689568937787430),(1198,3416445),(1199,38388006945207401595723824),(1200,1715907196317302816),(1201,11363757328498919055396),(1202,1387177408666705940),(1203,3121461),(1204,828755251310043281),(1205,1099005318040756393),(1206,125909249466541),(1207,517282373208643998530327267998798855946285),(1208,869287647956467865),(1209,524946425237395736130627895428),(1210,11363649245956354228269),(1211,11363757354887399489581),(1212,869295345141883016),(1213,11363464594523139973161),(1214,9002853380618328506525),(1215,1860053722890649650),(1216,69218825353623829635694676),(1217,1013405584475758726),(1218,134155184283795),(1219,1711436585126092860),(1220,1108007568553976006),(1221,3547445),(1222,968376734759198867),(1223,3137857),(1224,3137847),(1225,76473782561670215822180509),(1226,135803914608742),(1227,116561118240832),(1228,170427993702407),(1229,1108016365720871078),(1230,6715389554328785559589),(1231,3383679),(1232,1098981675520925843),(1233,97318121750662),(1234,1108003720128938134),(1235,139103322169557),(1236,9003078586990325285029),(1237,1099002018432434333),(1238,609131183648982553635815882898),(1239,2150158270771006118235229424582662),(1240,14093884496543291498551),(1241,1112523260997075125),(1242,75566940623006104307515555),(1243,1396185707433091094),(1244,7859128224800700571794),(1245,833265447134036008),(1246,127008962699430),(1247,959364587500781715),(1248,15101116552),(1249,8412530542063915925548),(1250,2629941),(1251,8449401514412490408072),(1252,97318120980524),(1253,63307059402984346203805621696369721350),(1254,15235457220),(1255,15369674916),(1256,1026937276561686660),(1257,134155184333013),(1258,1031427681110368419),(1259,1103508916728684713),(1260,9002857885867424686243),(1261,564556275143456272935235420292),(1262,869292046204256390),(1263,66498779184508658393596037),(1264,1148520721598988442),(1265,69822587350204539489927302),(1267,6899911046515867852950),(1268,69823915515782244624121992),(1269,869295345141883030),(1270,869299743993495686),(1271,3121467),(1272,74053606357933454424907910),(1273,729663413110751364),(1274,9076626847213192241302),(1275,6494042136800291741832),(1276,74356870835014338048475289),(1277,125909249728676),(1278,75566940582470409327886514),(1279,1711436584052023349),(1280,134154714382483),(1281,14020097521898190503981),(1282,127008023134358),(1283,107602515472420529788174372),(1284,8523220013705361301640),(1285,828761848849703048),(1286,1139544861513105572),(1287,130855843790957),(1288,8449428533810962776118),(1289,9002857884217955950755),(1290,1053966022695256104),(1291,1099008066954502340),(1292,8449437548707067486344),(1293,619026846056096037842839535750),(1294,9224227824150619988131),(1295,8301863581822666064008),(1296,1031425481348817032),(1297,1135006073687121981),(1298,828758550046359688),(1299,9298023787845046935576),(1300,609123930057148854766536884358),(1301,828759099802149000),(1302,837764093053476917),(1303,15235514581),(1304,14020088501504192290861),(1305,127008022773910),(1306,127008022913171),(1307,9408947465916891193494),(1308,4361245485277183916140591278227520),(1309,138001259675772),(1310,139652339056737),(1311,134155184300245),(1312,139102651064477),(1313,38388006913682204338290733),(1314,1130538761300140182),(1315,139653010866302),(1316,123709958095008),(1317,7121298999747529744544),(1318,1148522920890466438),(1319,9003042533452146950313),(1320,9298167914030587977789),(1321,9297996750854388424749),(1322,8191345281055680061597),(1323,2287666511357753344020),(1324,1099008066819752099),(1325,7859155249146438557843),(1326,125908376985769),(1327,129757741859029),(1328,75564800543959785789448349),(1329,15385147558008749203476),(1330,15034138776),(1331,725165861937872960),(1332,69217681669002059599462444),(1333,1008895387174584452),(1334,9335092958719466979496),(1335,94905362591999278646181930),(1336,1098981675722277045),(1337,1720444884831944751),(1338,1391681010508718133),(1339,37783433323407698110595117),(1340,1711437685778645052),(1341,968375087236645017),(1342,963859390900879492),(1343,1387144423317872676),(1344,1040449725516931225),(1345,106114751643782),(1346,9408947490108965576873),(1347,117111277166725),(1348,1387141124380270633),(1349,134155788263634),(1350,15369674962),(1351,9372081002112122069045),(1352,1099008067222937796),(1353,134156191047876),(1354,1099004218327728261),(1355,11806488200064943972400),(1356,1400689311489966142),(1357,119859250946199),(1358,16979574880),(1359,71334187369106840803901597),(1360,8117490733721517818013),(1361,1135012669683114037),(1362,138004548853924),(1363,11363757329598632009764),(1364,7932955736791659724953),(1365,968389381894627481),(1366,73752924614201564023783520),(1367,968375087236694163),(1368,64383085276264854132596870),(1369,1099008066954502349),(1370,74357461157846844609806505),(1371,968371786755547283),(1372,1004422576154566802),(1373,828755250907390102),(1374,9039760383413524512922),(1375,73751374907537796214587549),(1376,819754649997312054),(1377,134154714382515),(1378,1711436585125814331),(1379,8301994199407341633693),(1380,959374485387387044),(1381,968371786755522707),(1382,123709353918621),(1383,1139544860439232669),(1384,1396146124611698710),(1385,1387144423317872660),(1386,3568522166964807085882078008816484914179637256),(1387,1098981125563719844),(1388,1135012670756855861),(1389,869298094323605668),(1390,13288743048),(1391,140203236540614),(1392,828759099802173593),(1393,8117414164280441512081),(1394,1720444885033271358),(1395,1148553160413692070),(1396,140204176105638),(1397,57732997112673168381894792),(1398,101166412513425),(1399,1108012517094187174),(1400,134705677983913),(1401,1040434329870999715),(1402,56826413396899792099238028),(1403,9335115476718341922949),(1404,9372053998112517578899),(1405,9372080991117005791285),(1406,117660629770304),(1407,8377244297794979301006968348926005),(1408,968361891486441608),(1409,14362542165),(1410,9298023804337721360437),(1411,140203236565190),(1412,123158255353952),(1413,140202765713472),(1414,65893984296366659362726035),(1415,1108007019066613958),(1416,7932928714642595979400),(1417,1148522920622030982),(1418,9298194946623871098933),(1419,11363464595622852927529),(1420,1026913077574344741),(1421,869298644482179126),(1422,14832738502),(1423,64382199801014222205427859),(1424,1720506462113882234),(1425,968380035038970009),(1426,314465182133603519358027726880),(1427,15033630805),(1428,127008492937366),(1429,1711437685778513980),(1430,125907236135076),(1431,767578441438653140432763371542),(1432,75566940623001156505100451),(1433,87971198992407),(1434,71333523232275341860118673),(1435,8670825501939333521581),(1436,761200156985204886),(1437,8670825501388973645981),(1438,8670825501389309190301),(1439,101166412464281),(1440,93697986771819783837376562),(1441,16846127317),(1442,56523776100114064710279313),(1443,117659959255191),(1444,125359359328352),(1445,140203505017030),(1446,837764099160416317),(1447,109413689352324),(1448,127008962683053),(1449,125906632220845),(1450,1108016365720813783),(1451,1053962173263740972),(1452,74357571982443518782259332),(1453,9002857885867424719011),(1454,1819515279467397166),(1455,11363577188362316300313),(1456,2398355981899552628777),(1457,4990044759108075060881991611637813),(1458,1053962173263904832),(1459,1053962173263806516),(1460,139104127500332),(1461,75566940622992358264578211),(1462,4990042272649342409390900605296790),(1463,76775054668776904834203831),(1464,1053962173263822902),(1465,869290396399935622),(1466,119688341966159519812812806),(1467,1391648023146627120),(1468,1139539913710731452),(1469,9224362949183414198299),(1471,1053962173263708200),(1472,14093884496543291547707),(1473,846777897163530373),(1474,1108012517093662759),(1475,210015244730447),(1476,1720444884831445023),(1477,9335178535359664062652),(1478,16979329103),(1479,11806208974139200626713),(1480,619044377583409274917980520580),(1481,73751559392992931148497048),(1482,1098984424232886429),(1483,1135035763589218428),(1484,1396185707433091110),(1485,9002880406064719110308),(1486,2150158270771006118239079124484100),(1487,8523220013704622964870),(1488,4645231412515377402008530311356466),(1489,127008761372783),(1491,71334740861516989100040349),(1492,1135041808419487844),(1493,11806208975238779363353),(1494,980472087565787576298069237766),(1495,138552693424252),(1496,564532698138107373520033136656),(1497,1099008066954502308),(1498,71333560125763489614766213),(1499,106115557138476),(1500,130857387352227),(1501,14093884496544365240375),(1502,11437445230550361497641),(1503,1135012671696379957),(1504,477897147109416773485173669941),(1505,9408870918461617520724),(1506,9408870925058687369302),(1507,1040454672580345942),(1508,1720506457818873950),(1509,9002848878664410996797),(1510,14093884498192558989367),(1511,12953559221),(1512,125906699329709),(1513,129757741736132),(1514,887309743919513732),(1515,1058448727910678691),(1516,1040449725718257817),(1517,8449617691592382103648),(1518,115463853326514027334344751),(1519,14020097521898660306997),(1520,15101100168),(1521,9002853382267797348521),(1522,11437553318590417379350),(1523,128654404575399),(1524,9224227824150619857043),(1525,1062970472097415308),(1526,1031441423998886021),(1527,837768495126552637),(1528,11806353092076122857503),(1529,66498447197157976588894340),(1530,1031430430157873321),(1531,134155184283827),(1532,609136323243922877494993272966),(1533,6863004039872313966650),(1534,1391679361644118066),(1535,139103590449316),(1536,134154714497157),(1537,1139544860841910482),(1538,40545794834521047711360163568759668869),(1539,75566940623006105717063858),(1540,1098999269787607236),(1541,896324638480736406),(1542,9335115476717939425444),(1543,918828891447042180),(1544,11806479192865823391789),(1545,38388006945207401595723808),(1546,1022435326202142873),(1547,125908847091925),(1548,15369732309),(1549,8052879221495280078494403244793862),(1550,134154714497117),(1551,3568263527607189239452275158109090302256349190),(1552,1711436584387829820),(1553,135806062338244),(1554,38387896273748508990029846),(1555,9002839869819446394941),(1556,114856955833879919598714940),(1557,262472306053471624333691027522),(1558,8412553061708635938874),(1559,1711436585058664493),(1560,1387141674270367780),(1561,8523427204578195865762),(1562,126456320270394),(1563,1053966022695624867),(1565,8523427188634202849338),(1566,846776247090708633),(1567,7564011842069960360093),(1568,135255702692006),(1569,15772475607),(1571,139103724937412),(1572,982954919004746136508650536964),(1573,1148541614467727558),(1574,10883930309550351187974),(1575,4989935807690343668851409366941830),(1576,101165741318280),(1577,8523220017553987543176),(1578,6789226065828525580424),(1579,6752269527286323290248),(1581,828762947018973320),(1582,1112495223450542233),(1583,9002880406064584663187),(1584,8338788606713825362083),(1585,138002401026172),(1586,837769594772398143),(1587,828759099802157201),(1588,828759099802157209),(1589,828761848849662109),(1590,7084364974254185283648),(1591,986391685037916307),(1592,14020097521898190544941),(1593,1098981125765111965),(1594,9371761233896812986494),(1595,8449437544858776567941),(1596,1031425481550143621),(1597,1031448024156119197),(1598,6789194547778630516869),(1599,74357461130824696821317801),(1600,9408668240540568248489),(1601,1098979476296204435),(1602,1107986675685277831),(1603,959369535504433299),(1604,40546099075610213662230643252823007286),(1605,73752334259828468519084166),(1606,6936696433977169420421),(1607,9298023803244316696600),(1608,8117409660680814092428),(1609,1108016365720379555),(1610,122060220711091),(1611,9297996777242667491372),(1612,207993875831552096154192756740),(1613,129758144536789),(1614,1040457421293019305),(1615,135805525598372),(1617,1099004217321095277),(1618,1391681011582730300),(1619,75566534542408513138040986),(1620,64684320570941040917364872),(1621,9002839869819446435973),(1622,628940037776913479627451900030),(1623,1112518866104737967),(1624,134155788370125),(1625,120960574963893),(1626,8264983616569360810080),(1627,7121204408760111644817),(1628,15369789653),(1629,15839568085),(1630,104465954168967),(1631,8117553784117240504460),(1632,1135037412856406140),(1633,74356059205296692592320662),(1634,1135037413594972284),(1635,9371972910221762240575),(1637,75565944255605904046964893),(1638,8080529691580627828893),(1639,56826413392396192471875724),(1640,8634071639123922493494),(1641,1098996520874254493),(1642,1058464122146701366),(1643,1099007517064446116),(1644,135254360342663),(1645,8670825501939333456026),(1646,619035913036677177452637946002),(1647,15772459221),(1648,11400659863431434174509),(1649,9003042535651170205859),(1650,125356539822121),(1651,126456722923584),(1652,1396170314471628838),(1653,125358553333801),(1654,14093884498192760496190),(1655,139103724937429),(1656,8302034749398522790045),(1657,125358554021972),(1658,8154415749262129758261),(1659,1139537164394733670),(1660,38388006945207401260097577),(1661,7084410011900531949695),(1662,14765695109),(1663,1950094376739184676),(1664,125908377272518),(1665,959372835784401053),(1666,6715430087282637553718),(1667,11437553318590417379366),(1668,815248300920045721),(1669,144294678971646624732516993322805295824902),(1670,75566940623001156505264311),(1671,1053968771273293926),(1672,11437229051169768382483),(1673,869298094323638441),(1674,8634058123378244501636),(1675,123616244075262640916799494),(1676,1053965472738410592),(1677,9113493306615820222627),(1678,1053962173935091798),(1679,8523220012605446946950),(1680,554663635604325655115828756631),(1681,77077138554231572078747805),(1682,73753109104167449840492708),(1683,9408965512754416566462),(1684,8338730053320861573163),(1685,128657693253756),(1686,74357461333487230077264041),(1687,70730425507637967457575008),(1688,9335106466769972928608),(1689,140203168596070),(1690,134155788280021),(1691,15369691349),(1692,77078097856988695796269234),(1693,7822284280641524047925),(1694,9298113881829370470453),(1695,140203236311206),(1696,126454709936230),(1697,864793393506000949),(1698,1878070871991222332),(1699,828755250437603461),(1700,5172633493308538213648956292317342),(1701,101165607100561),(1702,95668116070537),(1703,631423777496674764895307374736),(1704,631423775762676315617599103120),(1705,1108012515215204515),(1706,9408970009756571443397),(1707,1053968221517422755),(1708,8634107672321068671133),(1709,1053967671761666148),(1710,783714856385847430),(1711,1053962173263577112),(1712,968375085223272584),(1713,7932883662153043804294),(1714,869290396399902854),(1715,9408695264887715373203),(1716,9408947493956786774206),(1717,8523251546599669833878),(1718,1144053408003170430),(1719,8449424029661579591720),(1720,75564763632451740893388934),(1721,959356889979748485),(1723,14295793757),(1724,140204578537635),(1725,116559507628072),(1726,101166412406934),(1727,118209782292633),(1728,8523238035801391882390),(1729,4685765761137155350569),(1730,8449532113851935424645),(1731,74357461319984127709348005),(1732,7748194942241065255946335701008450),(1733,9298023806544730660925),(1734,9334975842585475784837),(1735,837768498280669245),(1736,9297969753445880012840),(1737,64079451742694310860136532),(1738,11806208974138261184544),(1739,71333560112251040726876294),(1740,1139548160047939772),(1741,170428463505415),(1742,1139531114798645405),(1743,71333560112247742191992966),(1744,6936818032266821443724),(1745,69217939927922141136257158),(1746,851279846650101800),(1747,1720444882952659003),(1748,6789163013784072274065),(1749,455614528965879823710009999493),(1750,7896021708000048857174),(1751,7822234731705210650708),(1752,53171067135856878937267547814341312518),(1753,8264956589474239889504),(1754,6789163017082942587014),(1755,11806208970289970487328),(1756,4138077081123561902506967917707388),(1757,968374537212338308),(1759,9224444023324234522794),(1760,14363033697),(1761,1720444884026679358),(1762,105564391399488),(1763,968375087236792473),(1764,123156577443936),(1765,116559507677268),(1766,117661972045908),(1767,11806479192865823367209),(1768,125908377190536),(1769,1031441425945141401),(1770,9371810785588483047585),(1771,117660629868608),(1772,2576175530366135145069707572715561),(1773,619035913626977496358974627987),(1774,8486533697737938059366),(1775,125358554021985),(1776,9002857884217955950725),(1777,124830114270889839400828983),(1778,628950011599455802446010622099),(1779,1139514620110077996),(1780,38388006882157006476976169),(1781,4685896367176019271718),(1782,97024820388179792345153591),(1783,882795697186898053),(1784,117659824562228),(1785,138552827412577),(1786,97024820388179792345178167),(1787,968373437029621907),(1788,9335119977568653639776),(1790,15369674861),(1791,1008923421835034720),(1792,567041523991251129396214841396),(1793,9334899277544727847065),(1794,73751559392994581288394816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33444f2c5ab19a9 0x15445924b7d913a 0x29e4595857d0aaa 0xed444f4b258aae) (w 0x31c43c785ab133e 0x26343c388d510a6 0x10242008b2518ca 0x22745be8a2f0952)) (q (w 0x2054334848d151a 0x35ca5bec8a1160a 0x10c5d2c1b900b2 0xd0c4c6878d1873) (w 0xd945518ad9177e 0x16ac6218932988b 0x12b446e8407125e 0x316624c848d0956))) (q (q (w 0x28145788add1ac5 0x24bc2d589330832 0x12343f28c590ca6 0x19a43394c59809e) (w 0x2df4622839d18b2 0x8ec01f83ff0322 0xd0c61c878296fb 0x204c5f78a23131a)) (q (w 0x19a41ce8673110e 0x6445be888710de 0x19ce01f823b07fe 0x24725bec3651be5) (w 0x155c5928a791bfa 0xe745be84cd1242 0xfc3398df11272 0xfca339c3ff0476)))) (q (q (q (w 0x27640de863d19b2 0x12b417482ed0f3a 0xfd2592c657091a 0x26e41648c951802) (w 0x47c29384e31bee 0x12ac3a2845d164a 0xc9432b848d095a 0xd545388bca964b)) (q (w 0x2f2e32b8c8a96fb 0x1e744ec81bd0f19 0x195c1aa8b7d05d2 0x30e65e584aa97df) (w 0x3cc595803909ea 0xc9432b8557009e 0x2fbc49c8df3073a 0xffc3398b25064a))) (q (q (w 0x155e11d8191007e 0x16a64ab899f0b51 0x19ce15b82dd0e2a 0x24e6327848f1805) (w 0x215c56c81a70ce5 0x27fc2d4878e8ce7 0x19cc40c8a39114a 0x300420384f51196)) (q (w 0x231c24684ad0956 0x10645b145a9919e 0x194c46585ab119a 0x19a42d486310c5a) (w 0x24322d4c8c7119e 0x233c42b8ad9034e 0xd4c11083f28ce7 0x13a427388f1156e))))) (q (q (q (q (w 0x232c33985f30a4e 0x3004203840109ea 0x12343e384ad0956 0x13c5d285f289cf) (w 0x19ce67089768be7 0x28e6467885715b2 0x232c51c85f31031 0xe8c45284e70ca6)) (q (w 0xadc46385a9071e 0x64443983ff099a 0xfc2ab888d0476 0xffc5928dd689cf) (w 0x64411d855709ce 0x15b42ef8af68477 0x1cec3b98db087ff 0x139e38a86d10b6e))) (q (q (w 0x522abcc830029 0x15b41ff8587035e 0x14342908d190bbe 0x19f41bd898d1b32) (w 0xffe3bf88270c9a 0x3464083850d0255 0x1641bc802d080a 0x37941a180150372)) (q (w 0x36c21bcc37b009e 0x1cec44883d90266 0x30c438a86d112ae 0xde44328363034e) (w 0x1f5c47d819101be 0x232401f889b073a 0xffc49288270476 0x2ffa1bcc23b0322)))) (q (q (q (w 0x148416b43ff8816 0x2a9464f856d0a1a 0x19342f28a0d181a 0x164c3b880a88b53) (w 0x191c2b783f9018e 0x17945068c9f0c8a 0x139c618819707fe 0x1f643eb88fb01be)) (q (w 0x193433a82b7073a 0x6ec2d443ff86ae 0x1dfc1ff88650712 0x232445982d91136) (w 0xf640a9812487ff 0x12fc28687370ee2 0x15a43228d190606 0x27445b184050052))) (q (q (w 0x2f1c330872d1886 0xffc49285ab124e 0x1dfc2658675073a 0xde44598357009e) (w 0x232401f889b0322 0x8ec413823b1222 0x26846d982e88607 0x209c1928651070e)) (q (w 0x64418183799102 0x17ac6fc43038476 0x147c1bd89390d36 0xc0c413867d0c9e) (w 0x326c69843ff8476 0x106c24688e90bca 0x311c49344e78b22 0x13c2038dd109ce)))))) (q (q (q (q (q (w 0x31040f283f489cf 0x10042048b6305ae 0x191431d86410922 0x193c56783cb1272) (w 0x79410642d785b2 0xb5c41343cb8356 0x139c49285ab124e 0x6441ff88b30cea)) (q (w 0x226c4648303073a 0x301216bc03f0476 0xb2c16480150086 0xc0e19287d91796) (w 0x8ec0c882d706f1 0xd541ed8a5085af 0x2e244c88be486f3 0xe741ec8db10266))) (q (q (w 0x267c2c18d0687b7 0x2caa1ffc39d12ae 0x1e3c4a984e78942 0xffc49345698e2a) (w 0x267c572852d1bc6 0x19a41ce83650ad2 0xde619283788b53 0x267c493858305f9)) (q (w 0xf6439b8df512ae 0x3dc0798153016e 0xc941bc8669073a 0x1dfc02785a91102) (w 0x1a822c1c9291222 0x267c68385a9970a 0x6422efc39d12ae 0x232401f889b0b06)))) (q (q (q (w 0xffa2c1c23b05ae 0x16ac6ff45eb8cd2 0x17ce2f5878f17be 0x246a4c8c48d1409) (w 0x2b9405b8991096e 0xe744ab899f1122 0x2194329896a9323 0x2f7c2be823d124a)) (q (w 0x1cdc3c78c31152e 0x17cc49389910e2a 0xfc44d819106ca 0x8ec16b89291192) (w 0x307459545f38b06 0x304a4b5c79f12ba 0x54c43289918ba6 0xbbc07b8925036e))) (q (q (w 0xc0c256804f080e 0x1f645e586571136 0x22045928379064a 0xb5c49485830be6) (w 0xfc0c8823b1192 0x24ac26889188323 0x35b451e423b8322 0xb5e0c8892b0476)) (q (w 0x12b2181c4050059 0x101c5648379882a 0x101c1bc8564882b 0x268463a82e886f3) (w 0x7241744583864a 0x274669a8a468be7 0x283627a8a3f148d 0x274451cc5b11261))))) (q (q (q (q (w 0x30bc6858c1e947b 0x174c6524ab797e2 0x27fc45d4b8592ee 0x1d8439188d512ba) (w 0x3bc05b80c71122 0xf64417815319a6 0x1d8246ac48d1802 0x24d45798a05018e)) (q (w 0x213c1c888bb0b56 0x2e14436848d1802 0x15f434a4ba5856e 0x2fbe38b895d1862) (w 0x21b45d288d50e72 0xadc523804f170a 0x27444988a3d109e 0x2fbc39148d5941a))) (q (q (w 0x1fc02a802c941b 0x1d8406581b90812 0x1dc410e85930986 0x22ec1a6834b143a) (w 0x13c3f4838f0722 0x28142d58934805b 0xb402ac891016e 0x2e14523886d141a)) (q (w 0x18bc3168635056e 0x24c42d8884f0c66 0x152016c8d50ca6 0x1dc61ec873712ae) (w 0x41c3b0822b0495 0x22ec1a6834b131a 0x10243b8838f0722 0x291c2aa84a90802)))) (q (q (q (w 0x24c401684f5105e 0x18d431786330ca6 0x20ba016c92b11aa 0x194c4e847e986ee) (w 0x156246805491ab 0x1541c887e91175 0x24c45c28a0d10da 0xb415b8a4711aa)) (q (w 0x1cec3ca8ab680ab 0xddc43689770da2 0x1dc41cc83911176 0x155446a848d1262) (w 0x13f427b882f148e 0x2a3c15b802d00aa 0x24dc48588ef0fce 0xfc451892b05ae))) (q (q (w 0xb611d819111a2 0x213a01fc65713a1 0x24c45238b250b62 0x8ec0168889007e) (w 0x2002016c19105ae 0xb401fc4d5164e 0x646593891080ab 0x1a6a02ac02d00aa)) (q (w 0x161a11dc5210bea 0x13e45ce42d78ada 0x30bc38b8a6305be 0x17c434d45f592ba) (w 0x1dc62fc861e8be3 0x1a1c08388f10699 0x23563328af88fd3 0x23c60d681bd0f11))))))) (q (q (q (q (q (q (w 0xfc41f6857f11c5 0xb1418b82ec87db 0x283620c889893a3 0x2912290c5210be1) (w 0x17c61668a6101aa 0x130a51ec5f9141d 0x368a522c49501a6 0x9a46124a47838e)) (q (w 0x126402a4a6384ce 0x376a02ac69d07a6 0x2a402e8641092e 0x2be60818d211922) (w 0x2e6252cc1b514b1 0x16a64ab899f0b52 0x257453782370d1d 0x1d5a11bc6690e5e))) (q (q (w 0x2c9641881c30362 0x6dc0d681bd0ea9 0x198c55a4b25964a 0x2e760df8d6e956b) (w 0x201a5d2c4f90d21 0x23c41054bef949e 0xb140a58aaf1346 0x16ac5f748f18cca)) (q (w 0x6dc6354aaf858a 0x2ffe414886717df 0x371a601c41b1381 0x6b43c64c05858a) (w 0x25ce0278972981b 0x18fc2b98cab1721 0x13c4e04c258c62 0x31666028c458836)))) (q (q (q (w 0x260c07a4c6b80aa 0x3d40f389829917 0x260c06580f49937 0x83c10982731346) (w 0x19845aa4273809e 0x32860b780f696ab 0x1fa652c60700fd 0x2a2633c9a318ce)) (q (w 0x82a07ec0cf01fa 0x319e4d18c6703ce 0xa3a664c04501ed 0xa3e14483d9026e) (w 0x33466ed86850021 0x334266ac5070a2e 0x17402b8a1b0d0e 0x40c66a8c91024e))) (q (q (w 0x350456b81c30efa 0x332c5cb4ce18686 0x1a1c5f44ccb98c6 0x34860eb82029a17) (w 0x33560818cd5024d 0x49c02c81030f05 0x224a6a0c343025a 0x25240944d639bd2)) (q (w 0x77a6b6c349043a 0x35ce1998d6f830a 0x267c39e828f15c9 0x2eb2147c78f0f32) (w 0x4dc36d4bad82aa 0x20ac6708868826f 0x70c56b4ce1858e 0xe0c32384749aeb))))) (q (q (q (q (w 0x368e4158d9992da 0x286a6decb5310c5 0x11ac6b14dd182e6 0x376e020809c9ac7) (w 0x21a4fcc66513f1 0x1643ab40318062 0x7ac48f4087825a 0x37960278ca09bc7)) (q (w 0x22641b986551911 0x2042644c81510de 0x2ffc32a8c7317c6 0xc945f74be3864a) (w 0x362c64b881717df 0x1fa40bc3d306b6 0xb7a6f4c03901aa 0x2b60568df1857a))) (q (q (w 0x2b02290c64d0a41 0xdfc62e4ac1858a 0x33162f28cc498bb 0x12c2660c5ed1981) (w 0xdf46894df58646 0x23d62bb88f486fb 0x28da689c6631aa5 0x19746b44a378cbe)) (q (w 0x35a61668d809aa7 0x362a698c5111a61 0x195452c4d8187a6 0xfe2a7803e94b3) (w 0x32da522c6651489 0xe0c295417782ee 0x32de31e8d2c8a57 0x3342655c3251955)))) (q (q (q (w 0xc6462d4cd186ee 0x362e0268adc9a5b 0xbaa530c2cd14c1 0xe2411d42eb8caa) (w 0x3f616880fc8477 0x353a63fc63d18fd 0xc7c6a84d4f8cc6 0x36ae0018daa9aa3)) (q (w 0x291a6fbc3251c09 0xc945ff4a478006 0x33561bb8cd497ff 0x313a656c3431959) (w 0xc04c4c4f990a 0x22a61bb88a88133 0x2e121bcc65306f1 0xe8c6f54b8586d2))) (q (q (w 0x17c633285f09bd7 0x3502602c3191809 0xc6c14c4d4186ee 0x1b9e33286e68533) (w 0x91a612c6391849 0xd9c55b424780de 0x354632f8d50956f 0x2fe2627c2cd189d)) (q (w 0x198c04c4bf98cc6 0x205e1b388168133 0x309214cc6630531 0x10fc1234c25864a) (w 0x17d61b485f4848f 0xf641eb808b026d 0x37e60668b28826f 0x1a8a6fdc87f110a)))))) (q (q (q (q (q (w 0x1f7c45b8675026e 0x35cc5cc4dfd88da 0xbe26b9c2bf0cea 0x37fe0998b890c4a) (w 0x220a6a1cd431025 0xba2702c64d0ca2 0x380c19282cb164a 0x381e6ff86da9c07)) (q (w 0x30ee45b8c3b1169 0x2aa41858de31089 0x4c5c84de3859a 0x6dc56b4e098012) (w 0x382e081877c95af 0x1dea706c3171569 0x16ec6b985fd0dfe 0x2e6453786a104da))) (q (q (w 0xafc4ab85b7133e 0x77c0c386de8dff 0x1b437686fd090e 0x195417641878dc2) (w 0x1fb432a8aae890f 0x16ac40346df8b5e 0x303236fc6df0dc3 0x311442246ed837a)) (q (w 0xef46a68c8a8dfb 0x199455480770776 0xb1426586fd019a 0x31642d588488dfb) (w 0x2abe2d780550b22 0x2e74606c0c501e1 0x154407816f05de 0x25ca622c655058a)))) (q (q (q (w 0x31146028cab0836 0xb1424c8aaf0caa 0x1b7e36f85af0b22 0x267c5818ba30d41) (w 0x1fd41cb874d0e6e 0x1b943f7848706e6 0x1fac2d888070ad6 0x2c0a243c669058a)) (q (w 0x121c3f681eb11e2 0x2024405866300ee 0x2472243c69d07a6 0xc2a478c2c51b8e) (w 0xe3c1d080311a42 0xa2c6e78d950512 0x25ce382873d06ce 0x23c62d884cb11e1))) (q (q (w 0x31cc1034aaf890e 0x682602c6551747 0xbbc02280c5036a 0x5bc65080f100ee) (w 0x12641e98207132a 0x2abc6028655058a 0x68624380550d3a 0x212a557c1c905dd)) (q (w 0x36b46334c0598d6 0x371c06280c9108a 0x81c265816f01e2 0x114c07d4c45858a) (w 0x1fd45a987ee98b3 0x3342635c35b06ce 0x2be4645c51d0a16 0x2cf46668d5e95f3))))) (q (q (q (q (w 0x328a650c2cd06ee 0x30c46148bdf032e 0x19a41b287150f1e 0x37fc13381869853) (w 0x255c4cf887717ca 0x304c3c787950116 0x19a41b28bdf12be 0x4da0c3c2b7073a)) (q (w 0x21dc35186a104da 0x1b444ab899f0e76 0xd941ce8c310e2a 0x102c5f04ca38cd2) (w 0x2ad46014cab808a 0x35ce18f804f0ffe 0xc7c50482730835 0x381a504c04f1382))) (q (q (w 0xf6443b808b04ce 0x1ce4391879f152e 0xac1f94dad86ca 0x2ecc2c28d131c1f) (w 0x2bac07a4e118ad6 0x268c4c1807f0092 0x2bae18f83bd0776 0x335a709c16918ad)) (q (w 0xd9c4c84cd78ada 0x11ec2f78ba69323 0xb1c1b9807a88f7 0x1df41a18868974f) (w 0x1b244c58c1a9c2b 0x385e638828d0f32 0x306c0cc80ab0d81 0x1b066de887e8333)))) (q (q (q (w 0x4ec27080ab18b1 0x2b944b28bdf13fe 0x267c38b895d066a 0x19a439b87390b6e) (w 0x4ee15c839706ca 0x662270c79f15c9 0x1a1c325419986ca 0x1cdc298813a98b3)) (q (w 0x161209dc2b90cd2 0xdcc2394e198bce 0xf7460d8bac9c37 0x1e6470b873d1316) (w 0xe841b28c71034e 0x1cf45d54e1d873e 0x290c3cc82871c2e 0x290e1b28c71034e))) (q (q (w 0x1d425d5c68513f9 0x14023a8c5d50b9e 0x29e45958c2f08a6 0x6fc18b8abe9c2f) (w 0x1d4255fc2cd0caa 0xb1c70d4e1f89ee 0x38862f3858e9c37 0x1ea711c06f0a99)) (q (w 0xdc44084e25870e 0xddc428437186e6 0x20c2713c3711026 0x36da714c80f0706) (w 0x19146594e2b938a 0x14401189ce9c5b 0x101c2138423012e 0xd0c668878680a3)))))))) (q (q (q (q (q (q (q (w 0x33443be409790a6 0x290a717c8690686 0x14ec5ac4a439c3a 0x19f41ba869a9c3b) (w 0x38c6313857e8d37 0x38ce16283191551 0x378a71ac7f51162 0x247c18c88f10cc6)) (q (w 0xe5c1c78e351006 0xe3c2d58e330996 0x38d6706883691e3 0x2144409816f1a81) (w 0x1cfc3758d889a83 0x35046c046eb970e 0x1fb26a0ca230466 0x16ac24385b1062e))) (q (q (w 0x10143c444878fe6 0xd0c02e847b1922 0x38de3f787eb1942 0x15fa243c39d090d) (w 0x25dc17186270946 0x1e643ca898b0ed6 0x38e62e98a03034e 0x38da6b6c1031ad9)) (q (w 0xe3c24387f11c72 0xe743f983970fea 0x38da243c8011016 0x1fcc405848706ce) (w 0xe741cb838f0fea 0x132c50689c0890f 0x16c444f8835009e 0x13c5054a0d8b56)))) (q (q (q (w 0xe744788a0c9c6f 0x33cc706891491e3 0x22bc44b82c70b56 0xe741cb838f11e2) (w 0xb346b948f1890e 0x38e443887771c1b 0x35cc2d8884c9c77 0xe3c71d88b9059a)) (q (w 0x3fc2a64e3b872e 0x190402e8a810252 0x33346b88a4916fe 0x203c484816f06ee) (w 0x16c442587b31062 0x1a741668d730b56 0xa8c5704e3d871e 0x22dc41b81eb063e))) (q (q (w 0x38f442a85ab0b62 0xe745068e3b072e 0xb346b98cf2941b 0x283471dc8af112e) (w 0x121c1ce8397071e 0x2a846654a0d91e2 0x2a8c59b82cd02de 0x35045118365160a)) (q (w 0x23c450683551b02 0xe741c783d3090e 0xc6436f81a0890f 0x35a46a684288343) (w 0x23c606685430832 0x24b447884cb1239 0xe7444e88070b5e 0x29244248397116a))))) (q (q (q (q (w 0x11fc6b9882902de 0x244c44e88b5059a 0xe5c1c78487100e 0x1544004487873a) (w 0x283634e83d3005a 0x357c62185ab1011 0x2c0c3f585070a2e 0x28342438801100e)) (q (w 0x21146218a149543 0x16ac2d884cb1096 0x121c1c782cd1ae6 0x3012582caa1141a) (w 0xc640d086df1c6a 0x1b7e1cb838f058a 0x132c4588c431869 0x121c1cb8b050f22))) (q (q (w 0x23c45944791941a 0x11fc42485af125a 0x132c48e87ff019a 0xe5c1c78791116a) (w 0x2dc23c8caa1141a 0x141c28b889913ca 0x1e4466388150996 0x2834243839d0d3a)) (q (w 0xe3c5068aa11c76 0x2832243c39d072e 0x121e24387918d6a 0x27024f2c8f11bf1) (w 0x22640278aa18832 0x2ca62d887ec960b 0x344c01b804707e5 0x106423f842911f2)))) (q (q (q (w 0x2c0c40487ed146a 0x283440385ab0b62 0x301618f8aba96e3 0x121261acaeb1bc5) (w 0x211420c847f11e2 0x1dc61a44859096 0x132c4ca8485063e 0x57a242c5ab0b62)) (q (w 0x121224ec291093a 0x2dc4506869d07a6 0x1ecc18c8c44890b 0x12ec50f48f19066) (w 0x37ec43f804f1382 0x23c418f8077188a 0x16ac2d884cb132a 0x283434e83d3040e))) (q (q (w 0x28cc2638d1e943f 0x211415480cd0832 0x1ece3d9884b1062 0x316c6da802b07e9) (w 0x2824709842917c2 0xc7c03b847f009e 0x213471c87b29413 0x16c426589951412)) (q (w 0x2efc34e82070b56 0x28341e98485143e 0x684622448596e2 0x2dc450688830632) (w 0x223d9c4850fba 0x23e46898b91080a 0x106432486410926 0x19946218a81146a)))))) (q (q (q (q (q (w 0x16bc6028848880b 0x24740668405125a 0x1ecc16c86590996 0x12143ee882902de) (w 0x1012242ca0d16e2 0x1212202ca810c66 0x150c65244858f22 0x54c14285670c3e)) (q (w 0x30fa32cc3d907ae 0xd541b387ef036e 0x1ecc6f686588f67 0x357c01b851708be) (w 0x362c2b088f91382 0x1984621841908fe 0x1fc42d58b031012 0xb7a32cc7eb0fda))) (q (q (w 0x289c38b895d09ce 0x202c32c8dad056e 0x1ff43d4854f07a6 0x28343f985b10d6a) (w 0x132c582889e8cb3 0x196450688350b56 0x1ece24384850b62 0x132c0278aa11241)) (q (w 0x11b470347dd9266 0x1e3c4ab899f1b36 0xf640458a03050e 0x9a424e446d87ae) (w 0x127604586a11712 0x77c0af813305f9 0x1c3c38986fb0df2 0x1bd20efc08b0522)))) (q (q (q (w 0x298c0af80bf0dd2 0xb0416181df00ce 0x29e424d85790daa 0x1e7c395895d1656) (w 0x22c236849d0f4e 0x16ac33483d707b2 0x13d452440bf8996 0x25745728b2b0a5a)) (q (w 0x2fc39b8739133e 0x2fe2a7820702de 0x57e42685ab0fb9 0x282c40840bf817e) (w 0x77e02783251bca 0x141c28b890916cd 0x204c4288d41110a 0xd941b3881703be))) (q (q (w 0x285466a808683bf 0x203c484816f0686 0x77c418884b106e 0xd541b3835b0b56) (w 0x1964506815f017e 0x1ecc24384850b62 0x221420c887e810f 0x21e3c88086817f)) (q (w 0x13d44cf881b1491 0x373c14786910e6e 0x57e334854f06ce 0x14ec02e85b31ab5) (w 0x292409685d7123a 0x13d427c84ff0996 0x153c14786910d1e 0x57c433866911c6))))) (q (q (q (q (w 0x1f6c47f882902de 0x145c6ad41df900e 0x1d9c02c812d0a0e 0x22d41a1890919aa) (w 0x219c1c181df06b6 0x24bc6ec888302be 0x201c414816f090e 0x238c2d7892d141a)) (q (w 0x1f6c47f8485113a 0x57e50686b5010e 0x15a20efc3251bc9 0x24b40ef88830bd6) (w 0x247402789c10832 0xa4641488070996 0xd9c1b28bff1105 0x24ba148c8070522))) (q (q (w 0x57c42482910d6a 0x28342428087113a 0x57e1928e36810f 0x2512148c0c50f5d) (w 0xc7c4ca80771c26 0xb060438cea80ef 0x2b9409b80671b61 0x1e3c3cc899f0e7a)) (q (w 0x121c506854f1406 0x245c48987cf11e6 0x13c03b446d810e 0x29e203bc5ab122a) (w 0x257461884858afa 0x1dc44b8dad0e2e 0x11b44308bef10fa 0x28342a7869d07a6)))) (q (q (q (w 0x1f3c4798801090e 0xb0442188231226 0x218203bc087122e 0x34f41b3887d17de) (w 0x20041e9891700ee 0x21c16088431046 0x32c46af40778f22 0x2c0c404856b1886)) (q (w 0x19541b98ccd0b5e 0xb341c787eb00ee 0xe5c3fa839d0fe6 0x175427c86ea8583) (w 0x29e45958c2f0996 0x198c4b987990f4e 0xcbc0cf85af1012 0xf4c0fd82c10fe2))) (q (q (w 0x1ff43fc8a0d0a9e 0xb341d0880b0cd2 0xe5c3fa839d0fe6 0x157c2c489a28583) (w 0x8fe385823f0b96 0x357c236c4031c41 0x17e411f819719ae 0x14b429d85430d3e)) (q (w 0x7040d783f6847f 0x15b43428cd70c96 0x141c28b8d5f0b12 0xb3411f8567148a) (w 0x8fe23f86650fd6 0x157c2f385d91abd 0x150c34f89a30bf2 0xd4a243c52d0a76))))))) (q (q (q (q (q (q (w 0x46c6f48d5f0452 0x159c26185070a2e 0x18bc3198cd9090e 0x199416687eb047e) (w 0x6942fa423f88fe 0x2cac2ea84a105c6 0x10f224dc95d14f2 0x11ec02e84111ada)) (q (w 0xddc1a18ca10a2e 0x66c4b144118f56 0x126a23dc6c311ca 0x180c2b1449d9316) (w 0x357c4d1807f0bb2 0x159c66685f10a2e 0x2040418487047e 0x126c0a986db0f3e))) (q (q (w 0x153c39e898b07ba 0x2c0c16686690f56 0x1fb455f87f108fe 0x1fcc20887ef0582) (w 0x1fac1c787f5073a 0xe5c1d0839f00ee 0x1ea43fc87fd1016 0x1dc434f4083941a)) (q (w 0x59429b89a3047f 0x13e439f85670eba 0x121c2e585d509ea 0x1e9c53c8b2b185e) (w 0x1ff43fc854f0f32 0xb8a243c6690f56 0x11ec059c0b3034a 0x2b41468b750abf)))) (q (q (q (w 0x11fc243898b0106 0x2afc3f884cb1606 0x10443f782c10fda 0xe741d087f50fe6) (w 0x1dc506838f072e 0x202c3fe87f90f52 0x1cf424340838fd6 0x132c3f580771b62)) (q (w 0x202c041847f1606 0x28342a787fd0f52 0x10463cf8b888583 0x1cf44c583d90936) (w 0x28f435044878cd2 0x19a43cc87a714f2 0x100c29d8d5e8ac7 0x172c27a858f0ace))) (q (q (w 0x335c4ae8a791656 0x2e2432a81bf0f3e 0x121c1ec87f102a6 0x4bc4d185630e7a) (w 0x19a43d580770582 0x202c041847f1606 0x28343fe87f90f52 0x1a8403385fc8583)) (q (w 0x10e44cf86eb0ef2 0x30bc39b85d509f2 0x373c2d78a791656 0x19a416087ed051e) (w 0x1ea440580830996 0x28342a787fd0ff2 0x14ec2d98d5e80cf 0x13e427f85670bae))))) (q (q (q (q (w 0x257453c8b2b09ea 0xf6435081530f3e 0x187c201873d0bf2 0x6ec1518b2d0ac6) (w 0x11fc58186690aee 0x1ff43fc880b0106 0x19c3f785e9141a 0x100c6af406780ee)) (q (w 0x1064621856111f2 0x1fb42d788090cc2 0x1dc5068b0300ce 0x31ac64740678f22) (w 0x1ad4041c3d31016 0x19e03b8a0d00ce 0x268c2fc85d90c3d 0x14ec2a1869f0026))) (q (q (w 0x46c1a942c18a5a 0x4c342822b0696 0x1e7a21cc2d30a0e 0x159c16087a7093a) (w 0x22644c687870872 0x100c01e8e0d111e 0x32ac0278be11382 0x121e0b7866908fe)) (q (w 0x22c418f8cbd0dcd 0x1ffc412449d9116 0x132c24e8487102a 0xe3c0338077141a) (w 0x1f0224ec39d072e 0x12741c787bd1c1a 0x28340338397073a 0x1ffc26588f6893b)))) (q (q (q (w 0x1bf443f45899126 0xc7c3ff8ab50996 0x7ec34e83d3059a 0x31cc40a45eb871e) (w 0x17ac4378655064a 0x1dc5068589093a 0x16261ce838f00ce 0x1b7c455849d10e1)) (q (w 0xe5c03385891116 0x383445c449d873a 0x28a22c4c38f1142 0x6ec5108c9f0092) (w 0x38322f5c31f197a 0x150c08745f1871e 0x112c4a783531492 0x1e2c00782d30686))) (q (q (w 0x260c0fc86130836 0x27044e3827f0b36 0x11fc0278aa50c3e 0x43e15181bb0bd2) (w 0x1a742f887bf10a6 0x162424e838f00ee 0x28340338397073a 0x2cb40218bd48be3)) (q (w 0x6ec65e8a210bd6 0x222c42a831f0bd2 0xe742c4849d0be2 0x19c506838f072e) (w 0xf44e0449d80ee 0x1626706804f15d6 0x17ae508898d1029 0xc9443784871029)))))) (q (q (q (q (q (w 0x1ef444c85eb04e6 0x13c4e0803d0996 0x65c2e58c9e890f 0x328c0c385690bbe) (w 0x15ac10381df10fe 0x153c20d87d30b22 0x7ec0338077141a 0x126a0c3c4cb0cd2)) (q (w 0x366c6d6849b8e2e 0xadc2b4853112ae 0x33a42cc45df8cd2 0x1cac37181d70bf2) (w 0x1e8c2ec8bd70c3e 0xb0400989a30f4e 0x10e4524853b0a86 0x263470088850f06))) (q (q (w 0x11fc198816f03be 0x13c5f084031956 0x61c20c85df040e 0x270420b803d090e) (w 0x1dc2c48669009e 0x28342a7849d00ce 0x21e40ef82068583 0x2e1c449899f0ad2)) (q (w 0x17ec09b44398cd2 0x126c39c879f15ca 0x17ac139832510de 0x223c44c8419113e) (w 0x10e426586690f7a 0x162402789c1007a 0x28342a7806700ee 0x1ce427a8d44890f)))) (q (q (q (w 0x4bc2a18db11492 0xb4c2b78c61079e 0x263470087b90f06 0xf4c103816f03be) (w 0x27040c38cab0d3a 0x121c2ef8331009e 0x19c03b85890872 0x10e41608a0d0a9e)) (q (w 0x2834033849d0b12 0x8440628c9a8583 0x286401e89a313e6 0x32ac02789c11c26) (w 0x1dc5068487863e 0x2e246d8458980ce 0x126c39c879f07b2 0x9ca2f8c6690bd7))) (q (q (w 0x21bc2fac325037e 0x1ef444788990be2 0xf421c84cb00ee 0x1624033804f1382) (w 0x4da2f8ca0d0a9e 0x1a842fd859712b6 0xf5a32cc66915ca 0x1e9c3cf873d046e)) (q (w 0x21c405f82bf0cb2 0x132c2a7820703be 0x17c42ef804f1382 0x162403384390582) (w 0x77e506854f093a 0x77c3e985f50f71 0x270401e85f10bbe 0x10e42658077009e))))) (q (q (q (q (w 0x19c24e85890a9e 0x45c47641df941a 0xf3c03f83530696 0x4bc10681e10f16) (w 0xf4c1eb8db1050a 0x45e169804f0d3a 0x1cdc4ab8b331121 0x26344f981af022e)) (q (w 0x12742a7882d02de 0x32ac3f287e3120e 0x1dc5f0840318c6 0x228426589210832) (w 0x13c4e081df0b12 0x221a08bca0d00ce 0x248408b812f8bea 0x19c03b8a0d0996))) (q (q (w 0xf6a08bc1df0fca 0x24cc09783ff0e6e 0x228426589210832 0x153c02784871382) (w 0x241c03b8067141a 0x22e433a87e50fc6 0x17a08bc1df022e 0xf3c12d834300de)) (q (w 0x83413e878b03f2 0x6ec151810f0832 0x32ac42988990bd2 0xf45f08403090e) (w 0x241202fc04f1382 0xffc5728e2f0a5a 0x19a42b48207133e 0x81c1d38850821f)))) (q (q (q (w 0x19c03b857717c6 0x17c0c38419021e 0x32ac08b869d07a6 0x13c5f084031382) (w 0x121c24e84390996 0x17e506806700ee 0x29bc04582650db5 0xae41eb83d90ee6)) (q (w 0x158c437873d0e06 0x222c42982a302be 0x30ea087c6690f7a 0xffc68386ff03ae) (w 0x19a40fd856912ae 0x1cac17b412f8996 0xafc106856303ae 0x214443881bb0546))) (q (q (w 0x6fc1398862830f 0x4bc0c3832502be 0x132c21c805f021e 0x13c24389c1007a) (w 0x15dc506854f08fe 0x45c24e807700ce 0x43e57587fe80bf 0x1b8c3d08dc30b31)) (q (w 0x341c49987270e4a 0x75c2fc859b082e 0x187c4e088a1110e 0x13c243815f138e) (w 0x23d443582a308fe 0x283424e811700be 0x2aaa02fc06700ee 0x161c2c786331816))))))))) (q (q (q (q (q (q (q (q (w 0x38745bf4117819a 0x62408b85e70bb2 0x263418987570ade 0x21140b780cd0cca) (w 0x45e1668cab101e 0x3240eb8aef00fd 0x20456a82030072 0x36dc2b586db0062)) (q (w 0x1ce43808995123e 0x1f4c46d849b0b5e 0x19c03b8a0d0a9e 0xa2c265839f0742) (w 0xc456a412f833e 0xa2c39c87011b6e 0x139c1714187833e 0x19940c3871712ba))) (q (q (w 0x45c0cf812f019a 0x19c506854f059a 0xe841c7807700be 0x26f2097c4cb073e) (w 0x36dc44f80311a42 0xa2c39c87010b5e 0x223c41a88990936 0x153c097899d0f7a)) (q (w 0x8cc02f8077141a 0x132c1cf83a1073a 0x10142d78902825f 0x1f2c41f889311ee) (w 0xe74265812f03bf 0x4be506806700be 0x9ce20285af1109 0xb060d087bb10fe)))) (q (q (q (w 0x283403b805f022e 0x1dc644838f00ce 0x132c097839d00ce 0x3346dd8186825f) (w 0x126c2d788b1132a 0x229c45588710996 0x319436f88370f82 0xe5c1d0839f025e)) (q (w 0x1dc655805f0a9e 0x17aa097c067141a 0x61e33487b11076 0x104c39c84a11a89) (w 0x1eec13943a79b9e 0x132c16088f084e7 0xb1c5ce82f08583 0x21141b9898d0caa))) (q (q (w 0x29221e7c80f1066 0x81c29684f502de 0x267c4ae8ae51656 0xf6e6e787370e72) (w 0x20fc0c343cf879e 0x8dc2084187874e 0x19a41eb83d91b62 0x267c32c86fe846f)) (q (w 0x20dc15f82370e6e 0x19a441f87b1106a 0x61c1e782c107b6 0x28342a7812f0996) (w 0x4be03b805f00ce 0x45e41a8117106d 0x5bc1a18cd50f01 0x1df20c3c863104a))))) (q (q (q (q (w 0x263470a42378686 0x25a160c2070b5e 0x158447c84050806 0x19844de84190076) (w 0x32ac0c382070582 0x16bc45b4097873a 0x1994189803b080a 0x31944588dbb019a)) (q (w 0x17c2658117012e 0x19c50680771956 0xe741cb838f025e 0x26341a18756812f) (w 0x14b403e8714822f 0x13d42508a4915a6 0xf5c132813680fb 0x267c39e8a6f15ca))) (q (q (w 0x2cac3c787990b6e 0x45c41b82b900fa 0x20c40b784cb108a 0x153c41f87b1101e) (w 0x4de1a18852822f 0x81c16089e51866 0x1dc655847f00be 0xe9e5068067025e)) (q (w 0x15a46b185311bb1 0xf3e33482f5056e 0xf3c26583a7030d 0x1dc655812f022e) (w 0x2834033809700be 0x22dc01d8404830f 0x1f4458888b1876 0x15dc10385af02de)))) (q (q (q (w 0x283403384cb00ee 0x16bc2028dfc8077 0xbc03287bd0fa6 0x1e64147899f0e7a) (w 0x61c01d8b2b0f1e 0x153c08b83cf03be 0x4bc03b8cab00be 0x283403380970996)) (q (w 0x20c47148bd0805f 0x7b46a6403b9066 0x19661984c70852 0xbd416089bd0832) (w 0x32ac23f86c1074e 0xbc01d8a0d0996 0x1dc033805f025e 0x22640d0887e80fb))) (q (q (w 0x61e0d08272822f 0x214c40a8d9910dd 0x19c5068117030e 0x366443f411780ee) (w 0x1944de418790c6 0x22da032c885017e 0x172c5cc8a591866 0x25741eb8a790402)) (q (w 0x1e9c3cf873d0e56 0x368c43441a185ea 0x1a8429685f916aa 0x61c03281a115ca) (w 0x45c17a82070b5e 0x17c017803b00fa 0x4bc03b847f0cd2 0x283403380970996)))))) (q (q (q (q (q (w 0x15846ab88f8805f 0x106462184051866 0x28342d789330cc2 0x21343f2806700ee) (w 0x132c490805f005e 0x283435a802f805e 0xd9c5a988308077 0xd5416382eb109a)) (q (w 0xd540df8c3c80bf 0x21341ad883680cb 0x294a02fc05f00ca 0x1f664b806586ce) (w 0xc02c81c31b3d 0x324402e8cd0812f 0x17402b8db8822f 0x329a097c12b024e))) (q (q (w 0x9b435041878d0a 0x77e18b8c668343 0x241a136c1e10329 0x2e92139cb870cd2) (w 0x1abc432428f8cda 0x175434a42c190da 0xe9e2e28be685d7 0x26ba1e7c4ff05d5)) (q (w 0xbc21edc8db0fa6 0x101632a83ff8392 0xf6a208c5ef012d 0x333400443db91ee) (w 0x10e614789508827 0x121e0a484ed0a91 0x126e41685171251 0x382224ec387040d)))) (q (q (q (w 0x4aa263c44d0022 0x226a12ac255020a 0x2a7a273c8b30722 0x33043cd847d048e) (w 0xd2c10e807f199a 0x1a3a2b4c34d01fe 0xefc185458992c2 0x1f843db88688b33)) (q (w 0x13421245c5916e 0xadc15c888a809b 0x38145d48886884b 0x24cc32888848bbf) (w 0x13ae275854c8bd7 0x10a4689802507e5 0x11fc20c8a3511f2 0x17d627681228be3))) (q (q (w 0x196624985450985 0x23e095808f024d 0x1b0640883631025 0x224236ac1a91891) (w 0x25ba36fc3d912b2 0x255c397895d0e6e 0x1b8e33783670e46 0x1b9e16f80ab08f5)) (q (w 0x1b9a374c1a71861 0x142c68c46e791ca 0x6bc10546f58a3a 0x27fc4b389648df3) (w 0x1bf60f58d3e8df7 0x8c2380c40d1c31 0x5f60be80710542 0x14e42ac4231827a))))) (q (q (q (q (w 0x1c2e300881c8a73 0x12aa16bc5e105ad 0x32fa2f0c4ad1ab2 0xb5457c470f8a16) (w 0x1774004471386ee 0x1dc608381268e4f 0x134c26a86af1221 0x1e4620d8d8a8ef3)) (q (w 0x1e8e1cc82871821 0x1b9e37381a51835 0x249a3d9c08f1435 0x3843a447bb89aa) (w 0x295a3a4c6df07b2 0x1d263a480e301ca 0x12343dfc6571355 0x1f2e5768b128f83))) (q (q (w 0x1f760bc8d650059 0x6360c4818d0615 0x446248848f0221 0x19fc32585c30d51) (w 0x195c4df80110602 0x301a180c65f058a 0x3f41f945c38cfe 0x35e45b547e580ea)) (q (w 0xac32b846e8fff 0x2992407c2c508e6 0x206e28986570886 0x110c289880f14d5) (w 0x11cc40d848d0ffe 0x195c162865f0a3a 0x16fc2e38d96901f 0x26fc32581cf0232)))) (q (q (q (w 0x44069867f13fa 0x203c002800b01fa 0x274440d848d0ffe 0x197c162865708e6) (w 0x1fa2e3c51d0a16 0x26fc64080d30f22 0x32143f283f3039e 0xb1417387ff0056)) (q (w 0x46c1c1851d0cbe 0x1e4632b84ad0b8e 0x26fc18080d30a91 0x142c28982c501fa) (w 0x34e2e3811b0a3a 0x1a4434a866f1859 0xc0626a88088237 0x4c31f83f515bd))) (q (q (w 0x170c00884c70012 0x356c2d5877c8fcb 0x203e33f8d790012 0x1df440dc5ab0ecd) (w 0x239632b8c00905b 0x203c41689b5098d 0x1e44177480f8fca 0x1f94472880f01a6)) (q (w 0xb1432f850b0a3a 0x34e42f040d38cae 0x197c162865701a6 0x2c4c6a589ac81a7) (w 0x197c642818d0312 0x8c07b8a648bc3 0x197c64285e11722 0x171c08f851305de))))))) (q (q (q (q (q (q (w 0x34c3208491091a 0x29922e3c657058a 0x12342e385e18632 0x2292069c51301a6) (w 0x1f4467885706c2 0x12340698cb28b8f 0x192a2f0c6af0bc2 0x1e462578d391aaa)) (q (w 0xc3c2468d4b01b1 0x6243ff83c71626 0x195c177800f031a 0x197c16285e1190a) (w 0x30e40e740d98802 0x197c64280d301b2 0xbbc01582ed0706 0x36616286570bc2))) (q (q (w 0x160470784910f21 0xbbc06980d9036a 0xb142f08c850cae 0x34e06984a90cbe) (w 0x361a06cc3911779 0x7a4308418d8cb6 0x160665480f2878f 0x2a122f0c8d514c9)) (q (w 0x9341a646118cbe 0x16bc466479186a6 0x32c42ec8b648fcb 0x101c322848f17a6) (w 0x203e32d8ae68fff 0xe94199826b0d41 0xe962d8883884d7 0x1f2e32f87cb0615)))) (q (q (q (w 0xb1c09682311725 0x378402c852b0386 0x1dac71882dc8463 0x280c3cc87951316) (w 0xc5c527482d8ba6 0x8743fd48d5858a 0x9723fdc37716e6 0xb72478c225052a)) (q (w 0xd7615c81a706ba 0xbdc19981d71a51 0x23d615f87030e56 0x166247cc1350061) (w 0x19c40045998cbe 0x23a42478d5e80cf 0x15ac52f85d90bce 0x24163f685b1100e))) (q (q (w 0x24e41fd882d1015 0x253e0d380670952 0x32ca44ac6631129 0x26240a6854b09c6) (w 0x19842468419140a 0x19c34e895194ca 0x256e266880292b3 0x201a4b7c8050832)) (q (w 0x2dbc2718c170b62 0x1fb45328989091a 0x198c4b780670d3a 0x7ac44a895a92e7) (w 0x2014033869d12e6 0x202c3348b62912b 0x152c2718939145e 0x19844d28989029a))))) (q (q (q (q (w 0x22543f9839d14ca 0x1a744ac87f112de 0x2a64405489580ce 0x2dc4d3852d17ca) (w 0x1fcc1ce89a51312 0x2254330841900ce 0x29e42be880692b3 0x1c543c78c2905ba)) (q (w 0x289c40582b700ce 0x121416e495b87a6 0x2b92242c7150f1e 0x255c4cf82f9096e) (w 0x194c403496f873a 0x289c4b7895b090a 0xadc03383d31016 0x12f40d7820892b7))) (q (q (w 0x8262b5856511d2 0x256440186b512b5 0x22524acc7f3112a 0x1eac1bc495b8d6a) (w 0x2bcc3f7496f80ce 0x23d44ae87f518e2 0x19a41ce87a70f3e 0xa8c1e548f58ae6)) (q (w 0x264425387ef083e 0x11fc033856702a6 0x1bfc3fa44a7912a 0x30dc3488bd70f1e) (w 0x324c31d84a709ea 0x1a8429685f90b46 0x7940d688f515ca 0xe7444a85910592)))) (q (q (q (w 0x1fb433480670cae 0x23d628987ea894f 0x29f24b9c89500ce 0x12a424684910812) (w 0x195c25389730956 0x6dc56344a780ce 0x129c1b387ef0fd6 0x25bc40385b10fda)) (q (w 0x25643f8895b1016 0x129e3f9889500ce 0x12ac48283171795 0x1fac28986570f56) (w 0x25662538067112a 0x256e16e8627140d 0x1876517861d0951 0x49c09282530419))) (q (q (w 0x33c43f784ed0c32 0x181c6af8949129e 0x100420e88070bfe 0x16942d082090c3a) (w 0x7ac3f58a2f0952 0x225403387ab120a 0x323c3f884a70cc6 0x225447a83d312b2)) (q (w 0x94e44a86b500ce 0x284a22ac23308a9 0x90c1a944a78592 0x2efc4aa4243869a) (w 0xda4339461d914a 0x1fae33a8bba8f57 0x4c00480110fa1 0x16ac434444d889a)))))) (q (q (q (q (q (w 0x75c43b48f590ce 0x12f40d783f4920b 0x34524a4c9cf1ba6 0x1c224a7c4090802) (w 0x29bc35080a10302 0x641d189b71732 0x28c000470984d6 0xcd435085bb0306)) (q (w 0x6135801914de 0x26ca0c1c2531011 0x31c26242538c5a 0x31fc55a4955892a) (w 0x25be2768ab892b3 0x12fc2b085450059 0x18bc6e845618926 0x26ac66a83770206))) (q (q (w 0x1d2a4b9c2d50922 0x260e61783cf051e 0x1f1c2d785f11199 0x17c408788388be3) (w 0x22343fb84cb118e 0x215c3e38aa703aa 0x25fa087c68b15b2 0x13c10744db89b6)) (q (w 0xd3c28988c48be3 0x1640818784932b 0xddc1a1812d024e 0x23124d3cad9133b) (w 0x2312087cc19021e 0x172c6c48a5f09f2 0x29e461789ad88a6 0x1b444cf87951656)))) (q (q (q (w 0x267442b810f0e2a 0x14b4466856b117a 0x1abc46886691492 0x43e2a78a67132a) (w 0x1a7c53c85b51359 0x1b44486899f0f2a 0x229430e82b90e2a 0x23342b588bd021e)) (q (w 0x23443348a490a5a 0x153c53389950d5e 0x269c5df410f919e 0x232c2d7810e8c3b) (w 0x153c533861d0b62 0x2bf2087c8cf132a 0x1f1c12786190e66 0x2ecc32988c50ad6))) (q (q (w 0x1f9442b88cb0bd2 0x1f963fb854f14ce 0x1f9221cc0ad0871 0x1fdc0878197033e) (w 0x37c2087c8cf0b62 0x101c56640ab8156 0x194c3ff88e88fcb 0x26542d888cb118a)) (q (w 0x43e08784d3119e 0x194c2668d35118d 0xb5408187b28fff 0x13443ff88c48f67) (w 0x16c4465810f1192 0x10645a5802c821f 0x12b4285894f19ce 0x231c465848d0956))))) (q (q (q (q (w 0x135426687ff0fee 0x21cc32b854f0f8e 0x1004254410f821e 0x172c52f47c78a3a) (w 0x265626a87f68fff 0x11ca087c10f132d 0x306a4cec2c9035a 0x31ec48f46d58daa)) (q (w 0x20ac2698915099e 0x1a4470f868e934f 0x24b42f48cba935b 0x212c26889150b62) (w 0x134465d8914935f 0x17642f380089367 0x26de2d8892c936b 0x93c09483470529))) (q (q (w 0x134c40449e5869e 0x1f844f2816d13fb 0x1a2c58a836506aa 0x1a1c3428d0f00ba) (w 0xda4434835f116e 0x1a1468749e59056 0x134c01d4a078d0e 0x2332505c4991413)) (q (w 0x24d45058a118d76 0x282a509c6811417 0x249c5098d0f0cfe 0x281c45b835f09a2) (w 0x18fc4db862f1962 0x24545d089fa9417 0x22dc15c835f1416 0x18fc4db8cb1140e)))) (q (q (q (w 0x4a2333c6670c5e 0x95c2318b73068e 0x17414f8a9f199e 0x40c28e812a8253) (w 0x6e44f2877d122a 0xd0c503805d0252 0x2c54434882b116e 0x1f841aa836906be)) (q (w 0x4a6333884b0d16 0x249c333c02d0601 0x282e289882a93cb 0x17442bc84db0a01) (w 0x1e54155868f1656 0xadc4a987150da2 0x16409642ab8cd2 0x136c66a877c89b7))) (q (q (w 0x22dc0ba85130686 0xd7c58a88691056 0x5d6499835506d2 0x1a3a10cc7070431) (w 0x1df22bcc33513de 0x1c1e4d08b5b1706 0x27be0e181b10ef9 0xb2c45f84090ef9)) (q (w 0x2454239899d0a3e 0xe1c06f84d3065a 0x1aac016499d9266 0x285609685191427) (w 0x5bc50fc4d1124d 0x24d43568a1e944f 0x16443483590076 0x2b3c48a8a27142a)))))))) (q (q (q (q (q (q (w 0xb1c164877d116e 0x202417886490596 0x17ac17a88cd133a 0xba4499838705b2) (w 0xbc21acc933070e 0x24d2356c38313de 0x126401d899d8d5e 0x35ba4f7c35b01be)) (q (w 0x99c0458201189a 0xf6417b83330ee6 0x1cf439587031082 0x1b6a50ac391057e) (w 0x22c07181330aaa 0x1a4442083d904ce 0xbdc17c866f06b6 0x3ea50fc391057e))) (q (q (w 0xcd409c80a509ba 0xbe450f87370b6e 0x1a442298391057e 0xd6c50a87990d1e) (w 0x15542804a278cde 0xccc1ec84dd0b72 0x255c3978737066a 0x1a3c2298a270e46)) (q (w 0xafc50a87990d22 0x28f6337835b0722 0x134c49389ef1011 0x239c3ef8a3d09a2) (w 0x263411b49ef9206 0xb446d48d50846f 0xc32522c31f018a 0xb1400780c516da)))) (q (q (q (w 0x34c4154a498632 0x294e2688914949f 0x295e49a882b01a6 0x153c52b869d13c9) (w 0x247c3e0882a93cb 0x295e4f28927099e 0x37744dbc9b71095 0x202418c82ef0502)) (q (w 0x295e32b82c514ae 0xc6432a8ddd184d 0x134c40480870076 0x23341628a57122a) (w 0xec48a4087926a 0xd5431d8a8b0077 0x195446a89a11492 0x202418c8935119a))) (q (q (w 0x1efc4154a49810e 0x233452480770922 0x21c49a89e5124e 0x245424887be9493) (w 0x249c0438a4909a6 0x1032043c82b13ca 0x279625584ad0a0a 0x247a043ca4f010d)) (q (w 0xc6416284cb1b8e 0x21c48a84d31012 0xb1418a8dc6810f 0x340c4154a49810e) (w 0x245252bc087149f 0x202452b8a6389a6 0xdfc4154a499492 0x132c527891494af))))) (q (q (q (q (w 0x21e524891f010e 0x1344524c6bb124d 0x383c5614a4f922a 0x195c3f082e905da) (w 0xb2403d4a858f3a 0x212a527ca4f150a 0x176c6874a858b62 0x293e52b8a4e9533)) (q (w 0x1ab252bc47f1a01 0x95632b847304aa 0x1a324d8c6751361 0x1eea346c66d09ee) (w 0x293c19188090d76 0x153c34e86668f77 0x343a527c7bb0ccf 0x178c11d82e504aa))) (q (q (w 0xe1c16c85eb0e0e 0x21c44f87bb06b2 0x956499882b0a3e 0x293c172c6ab1269) (w 0x21c44f89ef1266 0x1c1e45b87bb119a 0x27bc527c6b51265 0x1eec4668087113e)) (q (w 0x1c1e45b8707124e 0x20ac1b9807b14a5 0x24b2550c707058e 0x20ac1b985b1082a) (w 0x1c1c3f083251096 0x2a8426889150cae 0xbc4ce4aa18602 0x1eec466891509a6)))) (q (q (q (w 0xbe55089270d16 0x24543e084cf123d 0x2a84493880909a6 0x2340774ab99056) (w 0x2d1c013846100c2 0x49c09684a90d5a 0x1f042898e1b0922 0x21c01787bf0cae)) (q (w 0x5bc3838373058e 0x2a84493882b1572 0x195c03b899c805f 0xd9c4348ce116a6) (w 0xdcc55c80df005e 0x233455089271056 0x293c017c7070f76 0x24d40178d32811b))) (q (q (w 0x2334046891500aa 0x154172408d8f76 0x9c5f942e5922a 0x118621f870f020e) (w 0x21c44f83591532 0x1a6c33e82550f76 0x23441582d90bd6 0x1c1c017893306ea)) (q (w 0x21c22f84a8810f 0x24cc16c85eb0d36 0x33dc0468707005e 0xbe0178933011a) (w 0x343a043c6b5124d 0x1e6c13085ef0bba 0xddc3f0870f1b42 0x38bc52687e8811b)))))) (q (q (q (q (w 0x1f8402c805700ba 0x247a12ac86906ee 0x26bc26681b9046e 0x2364348255011a) (w 0x2e1434684fd156d 0x8de3d182b70ba6 0x24b432989a91365 0x133448f848d046e)) (q (w 0x65c16e86d10f2a 0xadc48188e70fbe 0x8da12ac02f110a 0x273c49686e912ce) (w 0x239c3ef808d04aa 0x245401788851206 0xc044f788b709a2 0x24d435589331056))) (q (q (w 0x8de1e98666811b 0xbec1cd80a10ded 0x13c10681d705ee 0x67442588690546) (w 0x202449681a30dd2 0x65c48a84d5139e 0x30c426884cd0032 0x1ce44ab871712a6)) (q (w 0xadc11b808d0e6e 0xbc44288e70fbe 0x16c4546892c811b 0x20242468d7f1096) (w 0x133448a84d5123e 0x236046889f09a2 0x66638681990d91 0xb940d1c64f1325)))) (w 0x22dc434867d0bda 0x2c541ab83631056 0xf4c017888506aa 0x46c54f011a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34896852981155190941511212437272016878963886563334),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(15,129659803073003585993244677),(22,139653010686105),(23,15436521574),(24,29017097570010325697363977),(29,69521056619341662527127576),(31,14228324449),(38,936857587298934929),(40,1031441425945133208),(42,123153825833025),(47,76170776059743046537289768),(50,1135009365041324077),(51,954846692409614360),(54,14942214005766452543494),(57,1139539363417579677),(59,1026937271796375576),(61,959370087072440498),(62,1135009372222005309),(63,95668115996806),(65,9298190421031528144920),(67,139103656788064),(70,126450683093057),(71,990895282651873425),(73,9076626847213796139158),(74,828755251310133393),(75,71333560148281487013421189),(76,8523220013704623079557),(77,74357387406898796095021190),(85,1387141674135920659),(86,1387155418501259283),(89,11363577188362316259333),(90,207993875130454222513822023684),(93,11437373172956055117849),(95,896315288739037236),(96,1744450650320982405170890815881220),(97,959369535638675603),(105,1148535015250239645),(107,609131486839735705318500524178),(108,11437445232199628939305),(109,963870386419859607),(110,963870386419851410),(125,28683330126454147512456834814838543505086860214290),(126,945856537733341331),(132,959369535303106707),(135,9298023790596242014249),(136,959382731590189211),(139,8117549279966917795987),(141,114856365416451480232886332),(148,9261301421642812465205),(151,4462595634781988683334969405259900),(155,6899902028320287932460),(157,794795893228024235897945235481),(161,1144037465621479585),(162,106115490037814),(165,9076626847213796245663),(175,99517413531801),(186,76170813151422565392556085),(187,869287647083937937),(190,304924906046613272717538963788694358786181),(193,684616969194315800),(195,8670816494189718904986),(198,77077544414117043352436901),(200,123159530635360),(204,28135300421373855268153165861266239352507086274566),(208,14093884496541143916583),(209,9335178530960543547549),(230,1026919682631073957),(232,539798683283568282616250826892),(234,11363577188362316185625),(239,6752323575429989646470),(249,819750800968704162),(250,1035923583082487970),(251,1035927981732987047),(252,1035927981531652258),(254,130870831952070099880812585),(259,156),(260,8523427207329055318150),(268,33551602663442039735410722),(269,71333560125764589394886819),(273,8671001142324062691491),(280,40545997675942804759440921044477739141),(285,9335178535358053064861),(287,115461123573245365132935262),(289,75564874330933331781591194),(291,340316931007193313763440874919893052563589),(293,1144042962843959422),(295,435807185773713844138603446325),(297,135802304004277),(309,945881095376892745279219318831),(310,68310876637340193592213667),(313,210023633379407),(317,131403183644834),(320,959367338091946137),(324,11806488200064943906857),(327,1711436583985127484),(328,64079820677573586363383892),(330,58337570675921678262050950),(332,69822587350208937536323718),(338,8707732492637753811089),(340,95118293147793),(341,172884213632031958596590129645383949131796),(352,94566456492076),(363,1099007517064011940),(368,11363649242107861958661),(372,103366442524836),(373,14020088496555383291949),(377,11437445230550093021225),(384,126454038577249),(385,923328092960784517),(388,855785096552431766),(392,7859128224800969097373),(417,102815948365981),(420,855787295844155546),(423,995364242830393397),(430,1387164214527172653),(440,103916399665196),(444,1040457422299635846),(446,106115020202153),(450,139100905971756),(466,105564391383104),(467,131403183644839),(473,869299743725060230),(474,115460939186890867376906362),(475,1148524020670529670),(476,3137917),(483,9408947490108965511337),(484,38388006945204652346851364),(485,8523188490707328589960),(487,14020088492707092594733),(488,1062975420906512580),(493,529870376669163829950157144080),(502,1603406818917769252),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(510,1459212463857246212),(511,9003042535651170205829),(514,1031427680909017221),(518,1053968221517553861),(520,61964385046268110909448325),(521,579417600612967842296559280261),(522,9003042549395535339654),(525,15436792007),(530,102266795630643),(540,34714098371528315478912651073175307223134724210692),(541,74355727132375418844422291),(542,923326993851793540),(545,1098981675453816985),(546,1396149973305188390),(547,986377388634980484),(548,1058434982672908420),(550,9003065071243976417484),(554,71333560112250490903896128),(557,579421832369809290518511001762),(560,544759813833350976849025736861),(562,61964385023750113577926813),(566,15369609380),(567,134154848739524),(568,58337681405931214381228185),(569,959370086871089316),(570,1031427680909017261),(573,8052879221495280024446808461721604),(578,124524045456307010006327346),(579,123160269340827),(580,129757741351045),(581,15052948535398095282194),(589,1135028615890567264),(590,16980091061),(595,1098981675319533731),(596,14765695172),(600,869295895300309149),(606,1031448573777354885),(608,122060220711062),(611,75566940623005555088785586),(621,8117414164280642871429),(624,1873567272363868222),(627,8264979114614571147327),(629,1144036915261628574),(640,262472305979671137239970709570),(656,9335178527111715979421),(658,1135030266232471708),(660,139102919499972),(661,8117382639083049926789),(663,14093884496543493054526),(664,227057338966066),(667,12913153249393756520478),(668,58493130969887786238063657035741003806),(676,1008928926708973726),(677,1144037465621479582),(678,1144036915530088606),(683,604182445806381054213051416672),(685,125907236135081),(687,65969186582495076837594343561932980230),(688,9076784490794282647705),(689,130571663156617975836426300),(690,127008962683044),(692,340316432242453798605056338104238419779708),(700,309521886043619291002078380058),(704,7896035225944951242888),(705,76775792403413169945649278),(708,37783433354935644885319712),(711,129757741613220),(713,1108007568553484435),(714,1031445275242553477),(716,9408681751889541742758),(718,135255702692038),(721,130857387475110),(723,130857387614374),(724,8377244302631272875275843753435191),(731,3383611),(737,77078097897524392185446578),(738,619039539629533453917983555628),(739,1135012671697289277),(747,269902968788186869195566759980),(751,134698496720948),(752,1144037462936584339),(760,828755251310133401),(761,1031427681110368389),(762,8228234248557685874828),(765,14093884496543895527471),(766,1648378493627318318),(776,1148544913740587177),(777,1144045712696983726),(782,623988277804180849714572795957),(789,1945622115810689074),(812,1148553159608295574),(821,8670816488142069334179),(825,38388006913679454955257901),(827,139105067114622),(836,14020088505352818630716),(838,1711436585126076507),(843,869292046472691846),(863,25390246427773483714920452),(864,810742501396193341),(865,14647012050793696116740),(866,1026915284316102803),(867,125352782102624),(868,14610172612439680614406),(869,15089733908562725355524),(870,15089787958356128956422),(871,69822587350213885338714246),(872,3449141),(873,3481897),(874,65969186582499912540895320075426480134),(875,3547417),(876,9003042553245503996109),(877,237708063293524588112805756934),(878,14462598659850004201478),(879,19647332235249081842401302),(880,125354526957592),(881,93998594453823910320685101),(882,127008962420909),(883,65969186582489334403057685925934080006),(884,11363649245956488470573),(885,519972560624343503476501620839113801875486),(886,9297974257601974780028),(887,8080475632439965982867),(888,92919471218838),(889,1076460377775333538),(890,8634085154322931490912),(892,8449437544858776813731),(893,563000534916046868),(894,1148544911861538985),(895,8376949639954119284973431941423144),(896,73753109104167449840492749),(897,3547451),(898,3547433),(900,285875021662148324810427388638745753214757267080126470),(901,9408915957763809050708),(902,193133457167108237248782532614),(903,8080633274372057178252),(904,33551602663466231138893870),(905,554661519984136834711439999123),(907,3416373),(908,61964385010237664622903430),(911,3144083010451462239192467322085426),(912,71032730632416633300484259),(914,3449143),(915,1067472972145860741),(917,3547447),(918,1040449724577292441),(919,3416379),(921,130857387704535),(922,89070240825423),(926,3547457),(927,14499618272979467206722),(928,117660227215418),(929,3252549),(930,99517145022617),(931,8449410519962276364451),(932,2398355985748178935833),(933,14610298737421724516418),(934,11806488200064876781609),(935,3514711),(936,123315045777652445849600045),(937,846777897163497605),(938,774708206148550700),(939,756693807639068712),(941,9371810785588751483025),(944,1144003375592931454),(946,3514721),(947,1026909785281298532),(948,3416421),(949,3449189),(950,3481957),(951,89070912028804),(952,8117553784117240529053),(953,792376530320781445275872280607),(955,125356406538292),(956,17114497049),(958,1035916984536039526),(959,15034138836),(960,963859390498111574),(961,810737003167514676),(962,864780198695960640),(963,819744202422255670),(964,729666712316706840),(965,126456052408487),(966,1134996176338190460),(968,75564874330933331513000077),(969,1098978926540390553),(973,97318390186118),(974,959370087072440467),(977,11806479192865353621549),(981,4686036000204541804589),(982,47152018080079915230937104),(983,954852191243370580),(985,619036517499586975420503974022),(987,75564763632451740893315206),(993,99517815881786),(995,14295867549),(996,4503237213223493965460985716383878),(997,77075810226508334688944262),(998,58337681405925716353327257),(1000,73752592523240602730545284),(1006,9371729704300569567366),(1010,125909182619805),(1013,1720444884026351671),(1021,58337570657900681810362502),(1023,125909249728621),(1031,140203236540582),(1035,76169189585709516013969469),(1037,1026909785281298535),(1038,1053962173800874068),(1040,128657491853468),(1046,314474552636898127638983712804),(1054,65894279507321682803384404),(1056,11806208974139200823344),(1069,8080516166485946712196),(1071,11806208973589176516653),(1083,1396149973036736550),(1085,11806488200064876847136),(1096,1396149973036736534),(1098,8523404651941750906904),(1108,56523702313132271911280787),(1110,125358687682657),(1119,120960574849203),(1121,139103926198485),(1129,16846069956),(1130,1099004215442186409),(1132,129757741736100),(1134,1135035763789889620),(1136,1099008615502201037),(1138,117112082702469),(1140,125908847075538),(1142,792721505616273548),(1144,4787230556617865963226574974189702),(1146,126459139424300),(1148,29017097646578666389569545),(1150,756693258285949060),(1152,9408830389920846012573),(1154,1396207697866973237),(1156,129208119943341),(1158,38388006873147058308923428),(1180,16980336853),(1181,75566940623001157109194899),(1182,9003042553245571104865),(1183,1144045712361414830),(1184,14362542177),(1185,52594619603403980974112900),(1186,69822255308815611099938950),(1187,1031425481080356997),(1188,8449626716384091381906),(1189,584365431650461100515561529484),(1190,1711436585125773371),(1191,1053962173867925638),(1192,9371986444117972787352),(1193,1387141674270367764),(1194,1108003719121936531),(1195,3383607),(1196,8523251547150365360297),(1197,7221300456462973343398853316354084),(1198,3416445),(1199,38388006945207401595723824),(1200,1715907196317302816),(1201,11363757328498919055396),(1202,1387177408666705940),(1204,828755251310043281),(1205,115763650198590891613986876),(1206,125909249466541),(1207,122608030015634),(1208,869287647956467865),(1209,68009936508566539957592198),(1210,11363649245956354228269),(1211,11363757354887399489581),(1212,869295345141883016),(1213,11363464594523139973161),(1214,9002853380618328506525),(1215,1860053722890649650),(1216,69218825353623829635694676),(1217,980563363678953434772801028141),(1218,134155184283795),(1219,1711436585126092860),(1220,1108007568553976006),(1221,3547445),(1222,968376734759198867),(1223,3137857),(1224,38388006913682203868504096),(1226,105563317608512),(1227,116561118240832),(1228,170427993702407),(1229,1108016365720871078),(1230,126458937720934),(1231,3383679),(1232,1098981675520925843),(1233,97318121750662),(1234,1108003720128938134),(1235,1035953823476924441),(1237,1099002018432434333),(1238,8276163990503171727382597937365037),(1240,1720444882952609847),(1242,130307497607301),(1243,126459139391590),(1244,7859128224800700571794),(1245,833265447134036008),(1246,127008962699430),(1247,959364587500781715),(1248,15101116552),(1249,8412530542063915925548),(1250,2629941),(1251,8449401514412490408072),(1252,97318120980524),(1253,63307059402984346203805621696369721350),(1254,15235457220),(1255,15369674916),(1256,1098981675453817001),(1257,134155184333013),(1258,1031427681110368419),(1259,1103508916728684713),(1260,9002857885867424686243),(1261,564556275143456272935235420292),(1262,869292046204256390),(1263,66498779184508658393596037),(1264,1148520721598988442),(1265,69822587350204539489927302),(1266,9003065076192248504530),(1267,6899911046515867852950),(1268,69823915515782244624121992),(1269,869295345141883030),(1270,869299743993495686),(1271,8486065279939270631479),(1272,74053606357933454424907910),(1273,729663413110751364),(1274,9076626847213192241302),(1275,6494042136800291741832),(1276,7932928714643804045465),(1277,125909249728676),(1278,126454038577237),(1279,1711436584052023349),(1280,134154714382483),(1281,14020097521898190503981),(1282,127008023134358),(1283,1130529963998928998),(1284,954832945695694908),(1285,1035951624186142822),(1286,1008922873286893592),(1287,130855843790957),(1288,126458937524288),(1289,139103254872217),(1290,8782585446581245311371742926004230),(1291,1099008066954502340),(1292,8449437548707067486344),(1293,619026846056096037842839535750),(1294,9224227824150619988131),(1295,7708108024709140461944588378497030),(1296,1031425481348817032),(1297,1135006073687121981),(1298,828758550046359688),(1299,6287856492972325566014228819009542),(1300,609123930057148854766536884358),(1301,828759099802149000),(1302,837764093053476917),(1303,15235514581),(1304,14020088501504192290861),(1305,127008022773910),(1306,127008022913171),(1307,1148520721666203798),(1308,139653278580777),(1309,138001259675772),(1310,2535553765614793221825510685204486),(1311,134155184300245),(1312,139102651064477),(1313,21104029984373460365543212132409221126),(1314,9408663729242950017171),(1315,8449455557607280443525),(1316,126456790040672),(1317,7121298999747529744544),(1318,1148522920890466438),(1319,126458937704550),(1320,9298167914030587977789),(1321,126458065109089),(1322,8191345281055680061597),(1323,125909182619846),(1324,129757741490339),(1325,7859155249146438557843),(1326,125908376985769),(1327,129757741859029),(1328,9224218816401340883101),(1329,126458065109017),(1330,15034138776),(1331,725165861937872960),(1332,69217681669002059599462444),(1333,1008895387174584452),(1334,9335092958719466979496),(1335,94905362591999278646181930),(1336,1098981675722277045),(1337,1720444884831944751),(1338,1391681010508718133),(1339,37783433323407698110595117),(1340,1711437685778645052),(1341,968375087236645017),(1342,963859390900879492),(1343,1387144423317872676),(1344,1040449725516931225),(1345,106114751643782),(1346,126455112319077),(1347,117111277166725),(1348,1387141124380270633),(1349,134155788263634),(1350,15369674962),(1351,9372081002112122069045),(1352,1099008067222937796),(1353,134156191047876),(1354,1099004218327728261),(1355,11806488200064943972400),(1357,119859250946199),(1358,16979574880),(1359,71334187369106840803901597),(1361,1135012669683114037),(1362,138004548853924),(1363,11363757329598632009764),(1364,7932955736791659724953),(1365,968389381894627481),(1366,73752924614201564023783520),(1367,9003042533452146950277),(1368,64383085276264854132596870),(1369,1099008066954502349),(1370,8523251547150365376681),(1371,34714232175998011382568290275386300969195655241734),(1373,828755250907390102),(1374,9039760383413524512922),(1376,99517815881782),(1378,1711436585125814331),(1380,959374485387387044),(1381,968371786755522707),(1384,1396146124611698710),(1385,1387144423317872660),(1387,1098981125563719849),(1388,1135012670756855861),(1389,869298094323605668),(1390,13288743048),(1391,140203236540614),(1392,828759099802173593),(1393,8117414164280441512081),(1394,1720444885033271358),(1396,140204176105638),(1398,101166412513425),(1400,134705677983913),(1401,1040434329870999715),(1402,56826413396899792099238028),(1403,9335115476718341922949),(1405,9372080991117005791285),(1406,117660629770304),(1407,8377244297794979301006968348926005),(1408,968361891486441608),(1411,140203236565190),(1412,123158255353952),(1413,140202765713472),(1414,65893984296366659362726035),(1415,1108007019066613958),(1416,7932928714642595979400),(1417,1148522920622030982),(1418,9298194946623871098933),(1419,11363464595622852927529),(1420,1026913077574344741),(1421,869298644482179126),(1422,14832738502),(1423,64382199801014222205427859),(1424,1720506462113882234),(1425,968380035038970009),(1426,815242252061605928),(1427,15033630805),(1428,92369178107928),(1429,1711437685778513980),(1430,125907236135076),(1431,767578441438653140432763371542),(1432,75566940623001156505100451),(1434,71333523232275341860118673),(1435,8670825501939333521581),(1436,761200156985204886),(1437,8670825501388973645981),(1438,8670825501389309190301),(1439,101166412464281),(1440,93697986771819783837376562),(1441,16846127317),(1442,56523776100114064710279313),(1443,117659959255191),(1444,125359359328352),(1445,140203505017030),(1446,837764099160416317),(1447,109413689352324),(1448,127008962683053),(1449,125906632220845),(1450,130857387671767),(1451,1053962173263740972),(1452,74357571982443518782259332),(1454,1819515279467397166),(1455,11363577188362316300313),(1456,2398355981899552628777),(1457,4990044759108075060881991611637813),(1458,1053962173263904832),(1459,1053962173263806516),(1460,139104127500332),(1465,869290396399935622),(1466,119688341966159519812812806),(1467,1391648023146627120),(1468,1139539913710731452),(1469,9224362949183414198299),(1470,9002839869815888814141),(1471,1053962173263708200),(1472,14093884496543291547707),(1473,846777897163530373),(1474,4612140932570844381229),(1476,1720444884831445023),(1477,9335178535359664062652),(1478,16979329103),(1479,11806208974139200626713),(1482,1098984424232886429),(1483,1135035763589218428),(1484,1396185707433091110),(1485,9002880406064719110308),(1486,1031423831544315944),(1487,8523220013704622964870),(1489,134152969453749),(1491,959369537316626589),(1493,74357608907455764484284594),(1494,119686534126683053747281926),(1495,138552693424252),(1496,564532698138107373520033136656),(1497,1099008066954502308),(1498,71333560125763489614766213),(1499,106115557138476),(1500,130857387352227),(1503,1135012671696379957),(1504,477897147109416773485173669941),(1505,9408870918461617520724),(1506,9408870925058687369302),(1507,1040454672580345942),(1508,1720506457818873950),(1509,7859263336088862007430),(1510,14093884498192558989367),(1511,12953559221),(1514,887309743919513732),(1516,1040449725718257817),(1517,8449617691592382103648),(1518,115463853326514027334344751),(1519,14020097521898660306997),(1522,11437553318590417379350),(1523,128654404575399),(1524,9224227824150619857043),(1525,1062970472097415308),(1526,1031441423998886021),(1527,815246651652546713),(1528,11806353092076122857503),(1529,66498447197157976588894340),(1530,1031430430157873321),(1531,134155184283827),(1532,69823915515782244624154758),(1533,6863004039872313966650),(1534,1391679361644118066),(1535,8412530542063110619180),(1536,134154714497157),(1537,126458938441864),(1540,1098999269787607236),(1541,896324638480736406),(1542,828762947488784531),(1543,918828891447042180),(1544,11806479192865823391789),(1545,38388006945207401595723808),(1546,1022435326202142873),(1547,125908847091925),(1548,15369732309),(1550,134154714497117),(1551,3568263527607189239452275158109090302256349190),(1552,1711436584387829820),(1553,135806062338244),(1554,571996911368631905544590999686),(1557,262472306053471624333691027522),(1559,1711436585058664493),(1560,1387141674270367780),(1561,8523427204578195865762),(1567,7564011842069960360093),(1568,135255702692006),(1569,15772475607),(1571,139103724937412),(1573,1148541614467727558),(1575,74355837817346209709605008),(1576,101165741318280),(1577,8523220017553987543176),(1578,6789226065828525580424),(1579,6752269527286323290248),(1580,74357940935341590908985522),(1581,828762947018973320),(1582,1112495222980583577),(1583,9002880406064584663187),(1585,138002401026172),(1587,6789226070776663490694),(1588,828759099802157209),(1590,7084364974254185283648),(1591,986391685037916307),(1592,14020097521898190544941),(1593,1098981125765111965),(1594,9371761233896812986494),(1595,8449437544858776567941),(1596,1031425481550143621),(1598,6789194547778630516869),(1601,1098979476296204435),(1603,959369535504433299),(1605,8154420250116200046739),(1606,6936696433977169420421),(1608,8117409660680814092428),(1609,1108016365720379555),(1610,122060220711091),(1612,207993875831552096154192756740),(1614,1040457421293019305),(1615,135805525598372),(1622,76774906955189633609343102),(1623,1112518866104737967),(1624,134155788370125),(1626,8264983616569360810080),(1627,8523427187535832834217),(1628,15369789653),(1629,15839568085),(1633,74356059205296692592320662),(1634,130307497607292),(1635,9371972910221762240575),(1636,101165808427141),(1638,8080529691580627828893),(1639,56826413392396192471875724),(1640,8043699253277296402579),(1641,1098996520874254493),(1643,134156191047844),(1645,8670825501939333456026),(1646,619035913036677177452637946002),(1647,15772459221),(1649,9003042535651170205859),(1650,125356539822121),(1654,14093884498192760496190),(1655,139103724937429),(1657,125358554021972),(1658,8154415749262129758261),(1660,38388006945207401260097577),(1661,7084410011900531949695),(1662,14765695109),(1663,1950094376739184676),(1664,125908377272518),(1665,959372835784401053),(1666,6715430087282637553718),(1668,815248300920045721),(1669,8080529691580627656851),(1670,75566940623001156505264311),(1671,1053968771273293926),(1672,11437229051169768382483),(1673,127006882062499),(1675,123616244075262640916799494),(1676,1053965472738410592),(1677,9113493306615820222627),(1678,1053962173935091798),(1681,77077138554231572078747805),(1682,73753109104167449840492708),(1683,9408965512754416566462),(1685,128657693253756),(1686,824258247879975048),(1687,70730425507637967457575008),(1688,1139539363417989216),(1690,134155788280021),(1691,15369691349),(1693,7822284280641524047925),(1694,9298113881829370470453),(1697,864793395117391933),(1699,828755250437603461),(1700,5172633493308538213648956292317342),(1701,101165607100561),(1702,95668116070537),(1703,77077544224957612397109392),(1704,9408663734191557648528),(1705,1148548761561784510),(1709,1053967671761666148),(1710,783714856385847430),(1712,968375085223272584),(1714,869290396399902854),(1715,9408695264887715373203),(1717,8523251546599669833878),(1720,75564763632451740893388934),(1722,1098981125563719813),(1723,14295793757),(1725,116559507628072),(1726,101166412406934),(1727,118209782292633),(1728,1135009372758876221),(1729,4685765761137155350569),(1730,8449532113851935424645),(1731,74357461319984127709348005),(1732,7748194942241065255946335701008450),(1734,9334975842585475784837),(1735,837768498280669245),(1736,9297969753445880012840),(1737,64079451742694310860136532),(1738,11806208974138261184544),(1742,1139531114798645405),(1744,6936818032266821443724),(1746,851279846650101800),(1747,1720444882952659003),(1748,6789163013784072274065),(1749,55617007930405251917725829),(1751,7822234731705210650708),(1752,53171067135856878937267547814341312518),(1753,8264956589474239889504),(1754,6789163017082942587014),(1757,968374537212338308),(1758,8449572658895716532268),(1759,9224444023324234522794),(1760,14363033697),(1762,105564391399488),(1763,968375087236792473),(1764,123156577443936),(1765,116559507677268),(1766,117661972045908),(1767,11806479192865823367209),(1769,1031441425945141401),(1770,9371810785588483047585),(1771,117660629868608),(1773,62870636594534725597626501),(1775,125358554021985),(1779,1139514620110077996),(1780,968374536876777616),(1781,572008833682432038),(1783,882795697186898053),(1785,138552827412577),(1786,869294244891959449),(1787,73751559392992931215515712),(1791,115463853326514027334213663),(1793,76471494881641461646196776),(1796,5071211541165355067697819817230470),(1797,69520134439794206617665638),(1799,887299847174111366),(1800,604186074318050032504494243974),(1803,63140905975317195086882775011005268013),(1805,959369537115160733),(1809,1144036915530088593),(1810,9335011869184880951453),(1811,103916398608428),(1812,851279846649987112),(1813,11400380600668360351776),(1814,124809335447733),(1817,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a11bc2b9066d 0x24b432984cd1a6a 0x44c12e425594a6 0xb965b987fb043a) (w 0x31da19bc1e30df1 0xeb423843598086 0x23b403f437586de 0x276c6d580270192)) (q (w 0xbc3f084710702 0x84c0b682550aee 0xab418d804f12f2 0x5da1d6c08d119a) (w 0x8441d683b3060e 0xc6c15687e1009e 0xc04415808d119a 0xebc1d888a88603))) (q (q (w 0x1f840818be90ff6 0x22dc0948355119a 0xda4434882b06be 0x136a094c02f110a) (w 0x343c5b989150a16 0x17bc2ee8ccf09a2 0x1df422a81b900b2 0x20ac43483430252)) (q (w 0xd541af8369116e 0x24cc01788850fc2 0x4a604688cd0d6e 0x17bc2ee850b1a1d) (w 0x49a1d6c45509b6 0x1df422ac1031916 0x343a1d6c343075a 0x1fec2f785dd020e)))) (q (q (q (w 0xab43f083ad05ca 0xe8c37f43ad919a 0xdb41d6882a88bf 0x21a4242845f116e) (w 0x4a42688673122a 0x1ac449989350cd2 0x95404688cd0d6e 0xc0444f82b703f6)) (q (w 0xb72046c02f110a 0x382a094c2b906be 0xc061a1812709b6 0x23612a808d1509) (w 0x95602783270425 0x2fca1d6c47b1305 0xddc180445f820e 0x17ae1938b3e8603))) (q (q (w 0xe240d1466782da 0x633a80008713 0x2022339c08d1491 0x234043467d94c6) (w 0x16dc4cf826a810f 0xf5c24281590e1a 0xe5c4968b8f10f6 0x240c3ef89a70276)) (q (w 0xae4404808d124e 0x2674337802f110a 0x23449381750277 0x24cc01788850cfa) (w 0x7ec33988cd010e 0x2344d389268d37 0x29dc49646ad9012 0xae4337869b0d5a))))) (q (q (q (q (w 0x19f4046892702ea 0x21c499802f110a 0x249c505895a8d37 0x1bde0178885011a) (w 0x20ac1a189730ef9 0x21a41518213008e 0x1dac37b8197034e 0x1a3c3cc87951316)) (q (w 0x23449381750fc2 0x24cc01788850cfa 0x11e34d88b7010e 0x32443d9805d140d) (w 0xddc1808bb50efa 0x249c3f085130686 0xa8c4158175811a 0x11c2e585d310d2))) (q (q (w 0x22dc04389330cfa 0x19a44ce40478d36 0x24cc0468927008e 0x269c4964047810e) (w 0x2344938809008e 0x337c6874047936e 0x106c604850f0a0a 0x2344938a57080e)) (q (w 0x19f40238653008e 0x17bc50385c4808f 0xa8c180817502e6 0x19cc195832f0466) (w 0x249c2898047005e 0xcc44fe8915011a 0x1f7c521899c82eb 0x234493890311ce)))) (q (q (q (w 0x221433988cd1012 0x4ec49345c5805e 0x11c19781fb011a 0x221433988cd06ca) (w 0x22da023c5c5005e 0x1714434804702ea 0x11c356892c808f 0x2344938a4f1056)) (q (w 0x2343578926808f 0x24d43f2803a8277 0x21c58a80df0276 0x11c1e9802f110a) (w 0x5d6415808d124e 0x24b4197c1a71059 0xc041fd886902ea 0x24d401d85130952))) (q (q (w 0x249c415816f0276 0x2c5402380df011a 0x2214043893307a6 0x35fc601402f805e) (w 0x2a1402789ef113e 0x21c499802f116e 0xbe023808d124e 0xbe01781751259)) (q (w 0x284201dc0ad0759 0xbe0468927005e 0x11e01e80371381 0x1f62043c6b50059) (w 0xf401b84d11382 0x34001800b0f5e 0x152c2718a3e806f 0x2694260862d0cba)))))) (q (q (q (q (q (w 0x11c00a84cd0faa 0xc01c800b006e 0xe03a803d001a 0x1aa2005c0af05c1) (w 0x4541a4400d8c2e 0xe62ec8dbe806f 0x106a01ec5910c25 0x15ac01740478b22)) (q (w 0x2362b8802e80eb 0xba09dc605005d 0x169401741758b3e 0xc062d0802e85c3) (w 0x7e21d6c5a3005d 0x16440fa41f98b22 0x106e2c8878a83eb 0xba2b5c663005d))) (q (q (w 0x196c01745718cc2 0x7ae0f5802e8b3f 0xba2b9c573005d 0x17fc01745a18c1a) (w 0x1696305802e8b47 0xba2e2c607005d 0x7bc01744198832 0x7960f2802e83df)) (q (w 0xba2cdc59b005d 0x7c401741e983d2 0x7b60f6802e83e3 0xba2ffca05005d) (w 0x28cc0174605937a 0x15962b2802e8c0f 0xba305cae9005d 0x2d2c017460d95e2)))) (q (q (q (w 0x196e5dc802e8c27 0xba330cbb3005d 0x2f1c01746639566 0x19f651a802e8ce7) (w 0xba34dc6cf005d 0x311c01746ad960e 0x1bde620802e8d9f 0xba37ccc43005d)) (q (w 0x30cc01746ff973e 0x1cce399802e8e0f 0xba3becb63005d 0x169c01746e58dca) (w 0x1e2e540802e8b4f 0xba1dac3b5005d 0x242401747b395e6 0x1efe5a8802e8f77))) (q (q (w 0x7da3e0c9d7005d 0x2b7c01741f78b22 0x1f665fc802e8fab 0xba14cc299005d) (w 0x1cb401740998132 0x1f7e689802e8e5b 0xba3f0ca17005d 0x35ac01747e593c6)) (q (w 0x20264a2802e8fd3 0xba415ccef005d 0x266c017482d996e 0x21a66a7802e9097) (w 0xba442cbd9005d 0x361c017489f94da 0x23364f4802e916f 0xba1e5c3cb005d))))) (q (q (q (q (w 0x3274017437986f2 0x240e55a802e91cf 0xba484cc25005d 0x384401749159926) (w 0x249e5aa802e923f 0xba2cec59d005d 0x16a4017492d98a6 0x1bf637e802e8b53)) (q (w 0x23d2407c80f005d 0x170c01745918b22 0x1846308802e8b87 0xba47ac959005d) (w 0x25440174895912a 0xf1e1e3802e9267 0xba0c6c18d005d 0x35c262402f8412))) (q (q (w 0x35c31684ac81af 0xc1f983f707ea 0xfdc32989e481af 0x132104c0030892) (w 0x312c53e404d8906 0x1ebc22488c2926b 0x193c3e8800309a6 0x1f4600184d30f5e)) (q (w 0xfdc1fa893514d5 0x1f0406b48c38006 0x112453e85ab089a 0x1ebc06f843d088e) (w 0x1d5a49ac00309a6 0x8243b389350b62 0x1ebc06f84f514d6 0x206c399493589a6)))) (q (q (q (w 0x14b44cf869f0bf2 0x19a459589890f1e 0x82406b87610cca 0xfd45358a7d1186) (w 0x134c3d780df07f2 0x35e001893506ca 0xfdc53589ab0edd 0x35c3c1865701be)) (q (w 0x35e00184d30f5e 0x35e06b87d10f19 0x35c3c4869d010d 0x514446408787a6) (w 0x30601980c0828b 0x4de44581371029 0xd1c1a2824700fd 0x1194130894b043a))) (q (q (w 0x16407f81150d2e 0xc1bb845908c6 0x91e00189428413 0x27b203fc00300fd) (w 0xc3db43478006 0x1ede0018a1a8edf 0x2a0a3e8c00313e1 0xc3cd48158006)) (q (w 0x206e0018a288f37 0x29321dbc003076d 0xc58948c38006 0xece00183b2926b) (w 0x10f2127c003049d 0xc14a443d8006 0xfde00183f6852b 0x27ca224c0030891))))))) (q (q (q (q (q (q (w 0xc22349438006 0xfe600183f8888f 0x1a5a1f9c00307e5 0xc42d46978006) (w 0x251600189a290b7 0x2f5234dc0030d35 0xc5b949518006 0x1bfe00186fe92b3)) (q (w 0x1c624adc00313b9 0xc3ec47198006 0xa6600182988fb3 0x20223f2c0030fc9) (w 0xc6b248098006 0x1f2600187c892cf 0x26a4b9c0031ae1 0xc5e5409b8006))) (q (q (w 0x105600184149327 0x2ac21bcc00306f1 0xc484499b8006 0x26760018c669213) (w 0x36d248fc003123d 0xc0ef49a38006 0x269e0018e0883bf 0x15a2097c003025d)) (q (w 0xc70745698006 0x1f2e00187ca9353 0x253a4d5c0031ab9 0xc3fd494f8006) (w 0xbe001802e8ff7 0x1f72478c00311e1 0xc17247dd8006 0xe0018bc085cb)))) (q (q (q (w 0x262c44880e112a5 0x29e43c7879912ae 0x15c432549af86d2 0xd0c66e49b3891a) (w 0x9b24dbc00f0442 0x1fa113c2d3044e 0x2c84185426d83d2 0x27060f7865b137b)) (q (w 0x17c24ebc0c900fd 0x240a2f8c31f03d6 0x15454e49db863e 0x5202ac9111252) (w 0x18144aa840b03ca 0x1dfc33985710e5a 0x32d24eec9110996 0x32418449e385a6))) (q (q (w 0x23221f0c3e112b6 0x24a402a89e58d6e 0x1f7e3ef801480ab 0x299460486f9129d) (w 0x27a632786ab005a 0x34c437c8a1314c9 0x1541e9893913d2 0x16ac49249e99252)) (q (w 0x249460b8a6493db 0x147c355802d0b56 0x15449489e9104e 0xdec0d1405587a6) (w 0x193c69884aa93d3 0x24a402a89e493df 0x24a609d85a680ab 0x1a7454e49e58b56))))) (q (q (q (q (w 0xc641628aae93e3 0x27f62f2866093e7 0x52502c41912a9 0x2532503c2c90596) (w 0xdbc096494d86be 0xd1c02b81711417 0x1d43254a11904e 0x6e40e181d09427)) (q (w 0xd042748015168a 0x15c50881231152 0xec41d7836f0686 0x2846413834702e2) (w 0xf6409980e31b61 0x306448840e386d2 0x23ec46f87d70076 0x258c0d2805506d2))) (q (q (w 0xda415b8975124a 0x285e27a805510ca 0x10342f3851d07a1 0x142c22f43d19a32) (w 0x335c5f683d1087e 0x2c448843d18ca6 0x2014413836f07a2 0x1ac4595892a87a3)) (q (w 0x1c5c4ae8a17081b 0x15443283690e46 0x8f450b869488bf 0x258c4ae836907ae) (w 0x232415b87230e2e 0x1cdc432805508be 0x114c388423d92ae 0x30bc5958a7909b2)))) (q (q (q (w 0xda43348ae50d42 0x285e03a880e88bf 0x373c464845f1611 0x1b444cf873b0f2a) (w 0x2c5c17981d90e2a 0x21941b488df108e 0x8f443b82b700aa 0x1cec0718b0a83b3)) (q (w 0x285c49289770da2 0xadc02a88fb0fae 0x1e840d0845e85e7 0xb20d0c6690f2a) (w 0x65c070880512e2 0x684368896305be 0xda446f82f31256 0x3860eb82b700aa))) (q (q (w 0x10320d0c32715c1 0x2c9c4888c1709ea 0x1e541b481a114ca 0x232402a82ad0da2) (w 0x2a9c368873b01c6 0x24940eb88fb0fae 0x21dc0ec80e10b56 0x219415b823d05f2)) (q (w 0x18cc66b40e380aa 0x100c20f8d19098a 0x1d4464f858f09ae 0x1ac449589af0b96) (w 0x2ec05c891b0d96 0x82c1068327100a 0x23ec46f87d7055a 0x24940ee81d7016e)))))) (q (q (q (q (q (w 0xbe443b80e10b56 0x244205cc055056e 0x1c5c4ae803b139e 0x23ec46f87d70e72) (w 0xcaa01dc05506d2 0xa14105820d009e 0x2e4464803b07ae 0x24940718197034a)) (q (w 0x75c0ec80e10b56 0xb6411e82f910ee 0xbd402a886506d2 0x15bc1fc403b856e) (w 0xf3c14786ea8173 0x24ac33483ab185e 0x267c46f84cb178a 0x2c5c36887950e2a))) (q (q (w 0x2ee2d7805506d2 0x23a4070c4f50d29 0x172c2ec8d19091e 0x1b443ca8a5f1962) (w 0x1d402a8369162e 0x2ec48886530b5e 0x7ec5a488650076 0x114424f85008177)) (q (w 0x2e14310866d0afe 0x23ec46f8c2f0d1e 0x1b443ca871b0eda 0x174c0d382b712ee) (w 0x2194492805506d2 0x65c12a83d081c7 0x1541b48aa705be 0x22cc43280e3056e)))) (q (q (q (w 0xe7446482ad0746 0x76605d88470076 0x18cc32983b50efd 0x77602a866900ea) (w 0xbc11ec9dd0321 0x1b443ca869109ea 0x1541b4866903b2 0x219405d884701c6)) (q (w 0x194c25e8aac805f 0x4ec2cf8915047a 0x38c03a802f1256 0x11a017c0bb108e) (w 0x194c6e981d988de 0x11bc532423d880e 0x2ec4238407047a 0xbe0718653005e))) (q (q (w 0xa3e22e84590855 0x23b44f181211999 0x10ac03f89ab0816 0x3430486190196) (w 0x148c2718d530cb2 0xb4341865d051e 0xd3c29283d309ce 0x24441c780550d16)) (q (w 0xb469184e6801b 0x209c33384931192 0x8a403f412185ea 0x232430f84e70906) (w 0x17242a386b1128a 0x1974300867f0d52 0x263400a428f871e 0xc9c4598a2b104e))))) (q (q (q (q (w 0x24ac01683a3055a 0x34642ec856d051e 0xbd420584030242 0x50c07a42f3809e) (w 0x5419380c70b26 0x6bc0e0862d005a 0x15b42c78a91051e 0x10ac23c8d190bb2)) (q (w 0x341798121009e 0x24443bf8b27009e 0x38c01d82f5005e 0x23d2006c0bb108e) (w 0xc6c1568aed0766 0x8ac224402f83d6 0x1bf4521892a8077 0x16ac01784191192))) (q (q (w 0x15447d88df0fae 0x38e69b8a648177 0x2ec4928b271222 0x2d2205dca65100a) (w 0x244424680bb151a 0x226c4328b2714ca 0x26c6e440bb801a 0x3444d865f0176)) (q (w 0x4862d58925008e 0x16bc423831f1af9 0x3444d8121019a 0x30543ea41218176) (w 0x30043bf41438832 0xc3431a8649169e 0xc46ca428f8cbe 0xe54369873b0406)))) (q (q (q (w 0x2d8438d86d10726 0x67c1b482b91512 0xacc30f40318516 0x1764077804b0842) (w 0xd4c1c6822d1356 0xb643548487069a 0x22cc0f8865b0cbe 0x1ac4464868b0062)) (q (w 0xbfc47d80df03ae 0x50c09d86ad051e 0x2ec3ec8847142e 0x154432800d1136) (w 0x22cc34183bf0242 0x75c35888c90062 0x23ec3ec8847142e 0x3444d886500aa))) (q (q (w 0xc609080bb01be 0x7ac18786470c21 0x2ec0188b49063e 0x484006889b0cbe) (w 0xc7c02788088063 0x1fc241842a8287 0x11450b840b03e2 0x32409d865b002a)) (q (w 0x3240a18b49018a 0x3444d81210062 0x297c3bf40318176 0xa62090c0750b96) (w 0x1394293422d809e 0x306465884ad06ea 0x7744598815080e 0x211c0cf81290efe)))))))) (q (q (q (q (q (q (q (w 0x1e644cf898b045a 0x1d4090868f0f1e 0x15433483690d16 0x2d22090c0cd0192) (w 0x52090c121045a 0x37244ad833718f2 0x16ac49281dd863a 0x48606280c90242)) (q (w 0x12c2b28b110efd 0x1f943ec869b0396 0xb4090831d05b2 0x219405d80311256) (w 0x226c168800f000a 0x1fa147c5af001a 0xa3c42389eb02ee 0x226c495802d0242))) (q (q (w 0x219400680bb0062 0xa663f280f0851f 0x48418e828f03ba 0xc444d892b005a) (w 0x776432800d0176 0x3c2147c2b50d35 0x24ac09081dd02ce 0xc4016831d10ca)) (q (w 0x59e05d800d1136 0x16ac3f481770765 0x4840b389251692 0x2ec018892b005a) (w 0x36432800d1136 0x3444083190531 0x209a018c9250b56 0x22040188655172a)))) (q (q (q (w 0x340c3bf4031801a 0x344408031019a 0x112c6a44031904e 0x249205dcbe7074e) (w 0x7ec0fa85ad14b2 0x84a090c00d1102 0x4844238db30092 0x1864304813b00fe)) (q (w 0x278424386a90c2a 0x38cc06280c90176 0xc643418a37077e 0x48632f800d1102) (w 0x3141c589ab01d9 0x27cc02580151342 0x7c40f78b490caa 0xc6402a868b10d2))) (q (q (w 0xc40068881058a 0x48642385af0242 0x19544f981bf0aad 0x7ac0f189ed0632) (w 0x48600688810242 0x195c069838b05d9 0xc3c2cc80cd0efe 0xb1418c865f0242)) (q (w 0x220402a868b0062 0xc6018802d001a 0x195c176837f104d 0x220401683230efe) (w 0x19cc45b4121801a 0x18c432a89250b56 0xdfc6fa8c5d05da 0x2204018802d0646))))) (q (q (q (q (w 0x209c09084b3001a 0x2f6c6fa88268243 0xb409082cb1692 0x209c333800d1102) (w 0x29445854121805a 0x59e09080550d16 0x4ec39983790efd 0x211c2d78b4900ea)) (q (w 0x5de00688810242 0x776163836b05d9 0x195c4c980e10955 0x1b8a070c95d00aa) (w 0x232445984e7057e 0xba44138df506e6 0xc444d805510ca 0x344408177064a))) (q (q (w 0x127c310857e8533 0x25743b480550d1e 0xa640cb86950e46 0x59c02a80e11222) (w 0x344408177064a 0x2cba070c72312ba 0x3cc62880b7128a 0xc943478625009e)) (q (w 0x2ec1a9429980aa 0xe3c6d98a05014e 0x25141ec82130422 0x3cc07b8c5102a6) (w 0x22cc0278683058e 0x1cf42d5859f144e 0x1f5c46482990f32 0x226c02a88fb11be)))) (q (q (q (w 0xc940b381210062 0x384006888102ee 0x84a018c1210d62 0x281c02185870c36) (w 0x19540df82ef0c8e 0x344408177064a 0x24942e98030814f 0xc64328055014e)) (q (w 0x134c488869d1265 0x344408031100a 0x38b458e8d18814f 0x1ccc20c86f90a8a) (w 0x134c4888a65124e 0x344408031100a 0x16ac053892b0276 0x29c5458924814f))) (q (q (w 0x244432b8a65091a 0x2204018880509a6 0xc5c177400d801a 0x1d452f4031858a) (w 0x2ee52e800c814f 0xb5c32286f5095d 0x340dd84070b16 0x2ec48840e18ca6)) (q (w 0x170437a412189a6 0x1641188bb504ae 0xe0c32b8311140e 0x4040be4167801a) (w 0x346426d812b0e1e 0x2ed412b85c10dea 0xcca080c00d00b2 0x16dc10a82d109ce)))))) (q (q (q (q (q (w 0x19ac3c78259002a 0x13d437a89ff0bba 0x278c459866f17ee 0x59c4408365056a) (w 0xa8c61f810100aa 0x134c4888827001a 0x22420bbc3d301be 0x1e3c44d84e712ae)) (q (w 0x1fc05b89ff01fa 0x46424889bf1166 0x54112821f00ae 0x1774335825904c2) (w 0x3402a84f50dea 0xd94273874882fb 0x52109c89b00aa 0x87e00683430e26))) (q (q (w 0x5dc0be8a3f14c9 0x59c4408c3f0202 0x2444413800d0546 0x5de1e980df09a6) (w 0x1064600867d0fbd 0x84c53285ab091a 0x484492817706ee 0x3415181671102)) (q (w 0x37c2698911104e 0x16ac3e0417787a6 0x484492821314ca 0x3415181671102) (w 0x37c2698911104e 0x4020b3c17707a6 0x59c1bb821f187e 0x37c1e9800d0546)))) (q (q (q (w 0x40641384d31222 0x84c53285ab0cf9 0x6e400a8881043e 0x249408081ab036e) (w 0x134c48888270242 0x4061e9800d01be 0x1f5c5228a1f1135 0x6e40d5801511f6)) (q (w 0x1c544ab83d3005a 0x4a436887950e76 0x340db81971102 0x15408088051166) (w 0x59e168843a8243 0x7e2090c121104d 0x139c222417784fe 0x31a20bec8b31136))) (q (q (w 0x201400682138546 0x12844b2421f8202 0x1e6439186910e2e 0x19bc50a8a27147a) (w 0x259425086908463 0x5f4391871712ba 0x13c48889c703ae 0x16ac49282a314ba)) (q (w 0xc7c440889b0462 0x237c3eb821f064a 0x19bc40b800d11f6 0x15434581211166) (w 0x28da090c101100a 0x2dc079417d818a 0x13c10881d705f6 0xadc618871512ae))))) (q (q (q (q (w 0x6e400a817d1136 0x48400681970356 0x404402802d06ca 0xa8c10f805507a6) (w 0x53403f4211801a 0x209c4d582a91672 0x20142d581e9001a 0x4ec35489250202)) (q (w 0xb434185ab0b3e 0x2014492812107a6 0x13c106421f8202 0x201400682a3043e) (w 0xaa4413421f8202 0x34090821f1186 0x40440283d3005a 0x10745078694843f))) (q (q (w 0x1dfc4c289cd09ea 0x203c3ca860b075a 0x27942d586d10276 0x6e41028c31002a) (w 0x226c10f81970356 0xa8c4928211063e 0xb402a8365001a 0x8161e98101100a)) (q (w 0xddc59a88c31acd 0x209c1a180150423 0x6ec59685e90816 0x20141e9802d040a) (w 0x3415181210202 0x22045f788268243 0x404402800d0242 0x23c3db81268203)))) (q (q (q (w 0x48c27a871e811f 0xae41af866f025a 0x16dc4cf87088243 0x1bec486878f12ae) (w 0xae41af866f13fe 0x9640cb8128840b 0x172c39882790da2 0x51c2bc833500fe)) (q (w 0x81427a812701f2 0xedc1d9892b1136 0x237c3eb812100ae 0xe3c00683810466) (w 0xae402a835f0cde 0x220450888b30243 0xa7c5338bef0f9a 0x3408088c90702))) (q (q (w 0xaac2f0889a843f 0x237c358892b09a6 0xa6602a880511f6 0x6ec12c82770415) (w 0x540d5821a84ef 0xf9c13b89250532 0x172c5da821f12b2 0x4044648381053e)) (q (w 0xe8c584421b801a 0xc6c07c889b066a 0x13d410d83eb024e 0x23241c0829f0df6) (w 0xd7c337800d0202 0x26c210dc2b900aa 0x23d213bc2051856 0x9dc44d831b0b56))))))) (q (q (q (q (q (q (w 0x1ac44958485133e 0x237c3eb85d10b9a 0x232414f823311f6 0x1541af800d0202) (w 0x2ec49242778572 0x86c058891104ee 0x122a058c21f100a 0x25fc61f8d1909ae)) (q (w 0x15ec53284cf0df2 0x24940ce86cb0b56 0x2444057819701c2 0x2d7c05589650252) (w 0x25343c787991316 0xe0446f87d70162 0x201400681011192 0x1541af866f043e))) (q (q (w 0xf8c09040b18572 0x232414f80b10177 0x2492058c00d0202 0x244405d827701c2) (w 0x1b443c78b5f129a 0xae405887310b6e 0x232414f805506be 0x87c402800d0202)) (q (w 0x2c41be88808163 0x2c600681011192 0x1fec2f785dd1a5d 0x2ee006838105ca) (w 0x177468c86f50ee1 0x52070c00d0bde 0x24440708bb508aa 0xa7c02a80bb049e)))) (q (q (q (w 0x341a188c90702 0x2ee1be800c802b 0x22cc05d80151101 0x209c08088c90162) (w 0xa84149807e802b 0x28340b680028163 0x3402a892b005a 0x64406f88271222)) (q (w 0x2ee00a8dc880ab 0x3400a86e51691 0x2204358805481c3 0x8c202ac0bb01c2) (w 0x132c5e240e186ca 0x283449580151692 0x37c05d80551192 0xa5202ac9110322))) (q (q (w 0xc8c5c141018482 0x6461ad88408243 0x308a10dc6571ae9 0xe8c2d4421f8c5a) (w 0x1543df800c8463 0x1074256400d8176 0x540068b4880ab 0x560168995001b)) (q (w 0x1b8205dc4d50019 0x203444a8a0d01c6 0x5601680150176 0x318c28e840f095d) (w 0x123c226402d8c82 0x9064cd84aa81c7 0x194c20381d914ad 0x76426988f283b3))))) (q (q (q (q (w 0x1aec00640bb8176 0xd9435a890683b3 0x230213bc8f31412 0x1abc48582770d76) (w 0x9de05d87fd047a 0x34268823d11e5 0x2ee05d87fd04ee 0x20fa0d0c2ad0341)) (q (w 0x3205dc5af0176 0xa4e26882778d5e 0x2ee05d85ab11fd 0xa562b8841905c1) (w 0xa66320867913dd 0x23ca155c54f1719 0x133426888f71482 0xaae155800d103e))) (q (q (w 0x20fa179ca0911e5 0x16c447f42fb8b62 0x1aac35a801485ff 0xc3e35c800c802b) (w 0x32188c6b30019 0x1444006431b8d6a 0xdf628c800c86d7 0x320b9c1730019)) (q (w 0x144c006416f82de 0xe4e28a800c871b 0x321cac5170019 0x157400643a78a1e) (w 0xede2a0800c8757 0x321e8c53d0019 0x150c00643e78a7e 0x103e23f800c881b)))) (q (q (q (w 0x32210c4810019 0x1414006417b82f6 0x1116283800c8877 0x32226c53b0019) (w 0x594006416982d2 0x5e60bc800c82cb 0x1522006c5670019 0x153c2a544558a9e)) (q (w 0x11fe2a7852288bf 0x52240c54f0d79 0x1c43ee40158d6e 0x127e1b186e8890f) (w 0x1c02250c1fb1c05 0x142c23044e7887e 0x4d609a8dfe88c3 0xcba135c67504d5))) (q (q (w 0x19bc2bc432f86d2 0xe1e980028a0b 0x184c283c94f0959 0x22287c419091a) (w 0x115e214842708ae 0x24e4255845f06d5 0x144620c84be86d7 0x108a289c5af06f1)) (q (w 0x113420c86f9129e 0x264c4b54515881e 0x145e32b832516fa 0x1234255838d0f59) (w 0x145c3fe84cf07b6 0x10b4035806900c6 0x241c32b84350866 0x2ec228bc2ab04e6)))))) (q (q (q (q (q (w 0x145c41f85b10a26 0x10b4035806900c6 0x12e2289c4350866 0x43447b8109016e) (w 0x277c39a894f052a 0x1ecc3dd84a9145e 0xa8c44988ab03d6 0x20fc31482b70572)) (q (w 0x31c42d8848510ba 0x172c27a80a711fe 0x2ec1b28bdf1656 0x11ac234851310f2) (w 0x1e7c4ae899f120e 0xaac13987a50e9e 0x9dc48541099182 0x1cd2084c1d90212))) (q (q (w 0xf6a086c2cb0592 0x1a403184cd08de 0x10d4219842d00d6 0x194c20382738212) (w 0x109c0658d4c88d3 0x1ccc20c85ff04fe 0x1354084446b852a 0x21e432b82728a27)) (q (w 0xf6c246846b0176 0x1ac0348063099a 0x42421a8433085a 0x2452139c5130ffa) (w 0x123c1fb894f0b46 0x11ae204863b0922 0x1be4289cb0f129d 0xbfa28bc5710832)))) (q (q (q (w 0x35844dc42ff88d2 0x436027810d064a 0xa5450281e50e69 0x43443c80bb0ae2) (w 0x1ff420482ff107e 0x18c26684d507b6 0x10cc216806b00d2 0x18e1398109086a)) (q (w 0x11a447f810d05f5 0x145c71640698812 0x1a426a87fc80d7 0x144c51740698212) (w 0x21e405d808d0832 0x12b4031863900d2 0x18e03186450c62 0x18c47b84cd0211))) (q (q (w 0x1a626881d880c7 0x22aa046c06311e6 0xd6c43c885d16a6 0xbcc03b836506ce) (w 0x134c15589071216 0x234460806311e6 0x18c47984d104ee 0x3534210842880c7)) (q (w 0x320a046c40d00fe 0x103c21140bb837e 0x43620c84228213 0x1fba139c1bf1385) (w 0x13c432542ab89a6 0xf9c00642f389de 0xbfe02b834685f7 0x21a1edc01308b5))))) (q (q (q (q (w 0x2d9400880130012 0x10ce28d84ae885b 0x19ec33c86410012 0x2b4c6c18000886b) (w 0xae469d8a7f072e 0x1f3c46b88af1086 0x7ac425400190fa 0x1400781ca88b7)) (q (w 0x3e0c481f4800b 0x1d2a0e5c0630d91 0x18c03641f580c6 0x11a603186dc80db) (w 0x1cfa257c0630d99 0x18c28044ef80c6 0x140603185d689e3 0x3ea289c06316e9))) (q (q (w 0x18c60f40fb80c6 0x146e03186da8a33 0x345a291c0631395 0x18c6d8452580c6) (w 0x14ee0318ab68a4f 0x2eb229ec0630e19 0x18c70b453f80c6 0x150e03187508a83)) (q (w 0x260a2a4c06311f1 0x18c21c454b80c6 0x153e0318a268873 0x6622abc0631429) (w 0x18c4d6419980c6 0x159e0318a1e8abb 0x32c2031c06301c1 0x19ec216863f0c9a)))) (q (q (q (w 0x38635b86770cf2 0x22bc4218d8310c1 0x15b66c78a0910fa 0x187a2b7c6c30395) (w 0x24620785a30122 0x16022bcc4cf121d 0x7d22c9ca3f130a 0x14422ccc3fd0e86)) (q (w 0x92a288c571091a 0xe9c52f843b0bb2 0x16b622282068b53 0x12fa2ebc37f1341) (w 0x12342b884190a2a 0x13542d8891d0a2b 0x7ec67985af099e 0x10ec12545e189a6))) (q (q (w 0x101c60b8a93074e 0x123c21d88e88c27 0x32c454983db0c43 0x101c1bc85650f7e) (w 0x81a314c0750ca6 0x335c692466b871a 0x16bc31446738ca6 0x19de2f084d503f6)) (q (w 0x2074249844d097d 0x103c37c810d0806 0x243c2d785710832 0x134c26785e10cee) (w 0x13b422f45e189aa 0x15940c486048cef 0x16c454389310ec2 0x16bc2b88a050832))))))))) (q (q (q (q (q (q (q (q (w 0x134426689191246 0xbea357c5e1101a 0x4c6a68b0f02d2 0x1c1c214840303da) (w 0x15c420c810d0c0a 0x23a2359c40f0df2 0x16a45498cb101c6 0x132c48c84070ca6)) (q (w 0x24c403a86b31246 0x178440681fb0b62 0x2c8a071c5af0d5e 0xe34254417b82f6) (w 0x13040f8808c8b53 0x23606686050832 0x18a448c84cb1246 0x1abc0718a390b5e))) (q (q (w 0x38e2f081fb101a 0x130643f8dbd1161 0x231a35ac08d0d65 0xd9450446b983b2) (w 0xd941ad84c08d77 0x1ae450484c186ce 0x1ad431480e30996 0xd4a35cc1fb0b5e)) (q (w 0x5242b68005048e 0x153402e8079029e 0x18d41ca800d08ce 0x8c411843f0c5e) (w 0x179c201858f0856 0x91e16c840f03f6 0x7c426b8e230565 0xc0430f8d8912e6)))) (q (q (q (w 0x17e42da8897115e 0x1a8c34f839d072e 0x18bc31688c511ae 0x22ba21fc5cb0a5a) (w 0x85415982370486 0x1bc0a781490c3e 0x15342d185c900f2 0x85626b84dd103a)) (q (w 0x1e6c11bc5c50c3d 0xaa440e82fb00fe 0x150427888610b66 0x10fc3d38703042a) (w 0x19a453c85cb08a6 0x208c3458d3d11ae 0x103c006862f0c6a 0x36542a48202842b))) (q (q (w 0x75c430819f0516 0x17e444b830112e6 0x1a8c539869f073a 0x267c39e8705115e) (w 0x16bc3c787990a46 0x18bc31688230f9e 0x80c10a8b2a8407 0x17840fd800d0a5a)) (q (w 0x23143458d3d0cd2 0x85607185af081e 0xacc1ee80810a35 0x8a441e8289050a) (w 0x1cf445785350c3e 0x80c2d185d90b92 0x2cac40e87990a46 0x91c10a84f5088a))))) (q (q (q (q (w 0x1d433485e10c5e 0x34f441186b5121e 0x1f3c0ec88c50d16 0x16bc31480e3081e) (w 0x26a2101c6b903f6 0x1eec00282158316 0x2a4c2ec86850b92 0x1603a85a319ae)) (q (w 0xe7444b856b1a19 0x34275852d0d46 0x2074222868705f6 0x4411816f000a) (w 0x33cc03a88c505b2 0x267c2db85af03f6 0x63cc898b0f1e 0x27cc18689c10521))) (q (q (w 0x225c163856b0632 0x373c54b88af071e 0x1b94430828b0e9a 0x19a4658800110fa) (w 0x33cc35a8075081e 0x267c46281fb0b5e 0x63cc873d0f1e 0x2004101816f1045)) (q (w 0x193448b869d0bc2 0x7ec679865510fa 0x90e2f080668407 0x158425f80cb08bd) (w 0x133448784190bfe 0x18b431982030486 0x80e2d788c50d3a 0x10642b885611039)))) (q (q (q (w 0x91e266890f0df2 0xa2634286871039 0x1d41018cb1048d 0x91e2d781fb19e6) (w 0xd9c43e86e510c1 0x91c121429186ca 0x5448b4247918a 0x42678182887f)) (q (w 0x245c148869d1656 0x33cc10182470636 0x119e46285af03f6 0x16744d4841f1a59) (w 0x22bc2b5865b000a 0x168c1ce8397112e 0x1fa275ca9319ae 0x1c440b4817904c6))) (q (q (w 0x1a8c2968533001a 0xf5c39b899f0d42 0x453c845309d6 0x119c27a85e11002) (w 0x1764487861f050a 0x1a742d986f90b46 0x245c148866911ae 0x80c123840f0636)) (q (w 0x23142d781fb19e6 0x98c0bc82b288cf 0x1404388800d0466 0x1a8435185b50a5a) (w 0xa141eb8737133e 0x1fc15488228567 0x373c0a9886105f6 0x158c2e2873d07b2)))))) (q (q (q (q (q (w 0x16c446b82b30c3e 0x119c40e84d70cd2 0x13d453c84530b96 0xa4434e80011656) (w 0x103c18d8917118a 0x1d41018cb1048e 0xace2d781fb19e6 0x192c1a984970429)) (q (w 0x15ac166868705e6 0xe741cb8897115e 0x161c2c282b3071e 0x1a740008a790b96) (w 0x91c18d89170522 0x32c4233881d118a 0x7ec67980750406 0x646282430b5e))) (q (q (w 0x23e3438107011d 0x80e22985b50a01 0x49c09681031b25 0x1c9c04b42158686) (w 0x1ebc295813d0822 0xb1c0478215022e 0x116a04bc34306ee 0x261c2bf42438ad6)) (q (w 0x1c6c368876d0f2a 0x177440e42479862 0xec40e42918bde 0xdbc6668be90696) (w 0xee1c783a3115e 0x2a9a159c40f0851 0x429e42f3834e 0xf5c5c4808b04d2)))) (q (q (q (w 0x267c39e86a107b2 0x23143e7878f0f32 0x154427843538cd2 0x116e1ce87488823) (w 0x2462233c5e11085 0xf4629683d115ca 0x2c3a24bc4d51001 0xd4a275c5710832)) (q (w 0xd4e462835b072e 0x13c2280c3b7097d 0x114c26e85b90aaa 0x1a44199833507b2) (w 0x255c3cc872f0e6e 0xe442a785570e46 0x13c615f866f06b6 0xc5c0f582a30415))) (q (q (w 0x5bc07b452b836e 0x14d62a186888a67 0x1eba2a4c6551729 0x275432a89a10be6) (w 0x5ce0b9807e8aab 0x15b63ec80c51199 0x24621abc3570e91 0x7ec6798001142e)) (q (w 0x21845a988ae8b0f 0x157a2dcc36706b6 0xc9405d40ad815a 0x6c17140bb8caa) (w 0x3f403f401d803a 0x7e207ec0c51b52 0xd644f9820f0536 0x195419280070086))))) (q (q (q (q (w 0x30043b041f9837e 0x264c64182ef0592 0x20ba2afc657064a 0x13c4c280f7023e) (w 0x31d432b8583064a 0x7ac37b455f8abe 0x17ce0f48a248b07 0x20ba344c40f0855)) (q (w 0x157c48c84d10a66 0x12c2299c325009e 0x20bc19085d718ea 0x14cc269880c8963) (w 0x12c625888d08abf 0x133c255848d1245 0x175e40689190cae 0x2a7235ec1bf19ad))) (q (q (w 0x14cc406893709aa 0x14cc1c685d68d87 0x1a2c240855f1232 0x12c441783d30d86) (w 0x12c62af89190cae 0x48a018c6570061 0x92a299c8d106da 0x14cc1a0810708ca)) (q (w 0x25641d8869706da 0x23441a38057075e 0xec62ee88f0875f 0x187a232c04f0dfd) (w 0x134418d455f8b36 0x1d84685824a8b37 0x98412c8059044a 0x1d822ebc343153e)))) (q (q (q (w 0x8261a181030412 0x40417283d30a65 0x824125410186da 0x9240804209820e) (w 0xebc104836d0692 0xa9c2eb410187a6 0xdb408082a5068e 0x1f2417f81228203)) (q (w 0x118c12584e509c6 0xdb410487fb0202 0x87438c824a8203 0x4f44ac8113020e) (w 0x4041b68cad0ff6 0x1d8402c83b08203 0x404220844b19a2 0x3da080c36d0686))) (q (q (w 0x404417420992ce 0x1a2c1af8afb1176 0x202c02f8a228203 0x70454a405f93fa) (w 0xa9626a880a8493 0x292a087c10f1031 0x13340ec42e5864e 0x193c326807685ff)) (q (w 0xebe05b8ad086db 0x7962b981e50529 0x22a21d8c2670a79 0x230c1e083c302d6) (w 0x1396341837717d2 0x2b64ae80ad0a95 0x15b2299c49107ed 0x13c6bf8dd3008e))))))) (q (q (q (q (q (q (w 0x5e40b4807e8a97 0x1a5e27184548baf 0x1b0e18f82ad18d1 0xc7c4f5896701d9) (w 0x28aa366c0c50d93 0x2a1c62b894312b6 0x1b344bc8967063e 0x1b4e1168d7f008e)) (q (w 0xc7c0c483e11455 0x11c02643e18d86 0x1b2406480cd00fe 0x25e4361822d0056) (w 0x8b436687ae845b 0x13c03483e10da6 0xef466b822e845b 0x3240a583090c5a))) (q (q (w 0xcdc13889450546 0xb3c0f181af0e8e 0x10c63e422f863e 0xcde1678d5084e3) (w 0x1e021f0c3bd00fd 0xcde0218049066e 0x2022361ca09121d 0x195446a46c998ae)) (q (w 0x1b3414080768d9b 0x8b4463892301be 0x1b4e2d584648d9b 0x231c1b280151241) (w 0x1b6c2a586c28db7 0x1b3443f86d3123a 0x1b3611688c71246 0x26a369c2af06b1)))) (q (q (q (w 0x197c027856d008e 0x11c213409b8d9a 0x13c36686470c22 0x13402381ea884f) (w 0xc7c2138d510f96 0x12462d404d8d9a 0xc7c36682d11aa2 0x26a418f899c884f)) (q (w 0x3544037804d084e 0x36ac412456d8d9a 0x109c1f9856d060a 0xc16026831f03ce) (w 0x59c19b89a9041d 0x1b3432f831f060a 0x52c0a1404d809a 0x78c366831f0cbe))) (q (q (w 0x24742d5804d059e 0x36a4409404d8136 0x5e60bc80f48137 0x33418f8d471b75) (w 0xc7c0268dc7009a 0x21f45048888809b 0xc1618f8d46841f 0xc7c1de809b00fd)) (q (w 0x59c31d80fc8137 0x13cc5b340fd863e 0x51c0a7836d0476 0xcde49a807f1112) (w 0x1cc19b865f0eb5 0x18e431d86370e42 0x1e0c16789f50356 0x204c04d8d8101fa))))) (q (q (q (q (w 0x1ce116831f01be 0xb3c4fa81ab1a35 0x10b42f18cae8137 0x18dc054823b020a) (w 0x1e0c16881670c76 0x22246a1836d0136 0xeec1e282791b02 0x8b418f80df00e6)) (q (w 0xef46d4807e80e7 0x1cc6c786c113ce 0x2aea039c305063e 0x8b418f83cd0282) (w 0x12424380f48137 0x197c04d83bd00fe 0x2c7a04dc31f13ea 0x51c03f83cd090e))) (q (q (w 0x59c32f820f137e 0xc7c04d878305a2 0x1ce0398305045a 0x26e18f804f18b5) (w 0x26c3c1804f1345 0xc7c182807300f2 0x204c4d58aba80e7 0x1cc04dc1e7063e)) (q (w 0x1cc04d830880e7 0x16ac0a14073863e 0x13204dc8830192 0x26c03940a9899a) (w 0x8bc1ac878280e7 0xaca04dc31f128a 0x11c05480f5809e 0x3f602684b30fb2)))) (q (q (q (w 0x3f406280c90135 0x3f613b820e8137 0x275a039c09b00e5 0x24d43238309078e) (w 0x7ac2b5831f1aa2 0x50406480f08137 0x3c17741058632 0xc24186862d0ad6)) (q (w 0x32403c82c5020a 0x3c2b541058632 0x1da007c309061a 0x24a0a0c6570caa) (w 0x5e2049c319058a 0xc1c13e807f1a9a 0x5e61bc891c8287 0x219a0d5c5af101d))) (q (q (w 0x79e2d885af06f2 0x2d5c2d786f910c5 0xdf4286823b899a 0x2d3407085211716) (w 0x282403b83550b8e 0x21841e980df0282 0xace0a6845e84fb 0x5ac36280dd01dd)) (q (w 0x2c92168c3250096 0xcb406d81fb190e 0xf7c1e188c305a2 0xe3206dc0d3174e) (w 0x9ec25486a90d2e 0xd2c07f818b1352 0x389c16380db069a 0x2d5a0c5c68305b2)))))) (q (q (q (q (q (w 0x9ee2468cd30b86 0xde406d8d670315 0xb64713846104f6 0xe3206dc657058e) (w 0x79c592418b899a 0x195c255849104f7 0xe32182c18b05a3 0x2624168814d08be)) (q (w 0x218c24684190bfe 0x389c23080db060a 0x10542c840db85b2 0x36c16c8e270cae) (w 0x15c4182886281b7 0x195c06d84150b22 0x262206dc2d91c4e 0xace20c85ff0566))) (q (q (w 0xb462b884ab0a16 0x218a182c64d1425 0x5ee26587ef02f6 0x2aa44fc81050285) (w 0xc642658863009a 0x50e26882c50556 0x2142183c5b110cd 0x79c41841438286)) (q (w 0x2d5a0f3c8510502 0x188460b8bab074e 0x79c2f087ee8503 0xcb6418814310c2) (w 0x12aa19bc65713a1 0x264c26a836d871a 0xc5c0f387ef0716 0x218419683370cae)))) (q (q (q (w 0xcdc71388510286 0x50c4308851065a 0xc5e1c2833683cf 0x2042196c1b514d1) (w 0xcde43082c51c4a 0xa521c2c38508e5 0xe121c5c1ef0ae6 0x50c43081e7058a)) (q (w 0x253c21a438590a2 0x38433c867b039e 0x2da40d188108777 0x2e2c36289a88347) (w 0xeec0d185090a52 0xe1417383170cae 0x50c43081e7066e 0x123c0d143bb90a2))) (q (q (w 0xb9c16286570c96 0xe141dd818f066e 0x21440a1886103ce 0x253c2198b568347) (w 0xb9e32086790cf6 0xb9c0d185af0ad5 0x79c18b88310cae 0x50e428814310c2)) (q (w 0x218a06dc0db1c35 0x219c2d584cf0f82 0x145443141a38ca6 0x218a0f3c5ab099e) (w 0x79c4338d35099e 0x68e41881a309aa 0x79e2678c1710c5 0x16ac04d82af1259))))) (q (q (q (q (w 0x196c3aa42e7809e 0x1a242fc80470812 0x267c67686a101ea 0x316c4368397090a) (w 0xb646c7804f05ce 0x12cc18f81430572 0x21543378857009a 0xb9c2a5886685cf)) (q (w 0x68c3f7801510d6 0x132c02641a39062 0x20c40d188610556 0x7ac4b48c4e8347) (w 0xc7c0d185ab0ad6 0x7043aa42e79062 0x313c02480951432 0x25a204ac31f02ce))) (q (q (w 0xc220b3c831063e 0x89a184c9e707c2 0x31403f8755035e 0x251c0b383090192) (w 0xc7c0d180950c72 0x25617388671062 0x2184504801515b1 0x20c40a188570a96)) (q (w 0x1d520b3c2e710ce 0x21b40be8d510da6 0x219c04a81e302ce 0xb34418831f05ce) (w 0x199414040958346 0x13542678863091a 0x21843f781a3059a 0x21aa0b3c0950556)))) (q (q (q (w 0x16ac28a417d802a 0x218c26a88610347 0xaac0b38867099e 0xf5a04ac0950fde) (w 0x187a0b3c26f04d2 0x16c404a4227881e 0x179c2478b56812b 0x101c5498cbb095a)) (q (w 0x25443382698ca6 0x2824149886c812b 0x254430836504df 0x2560be88570286) (w 0x1fba0a1c4cd10c5 0x8b40ec817d89aa 0x22140a14281812a 0x17842d787ef0c52))) (q (q (w 0xb9e41883071062 0x2182159c48d0565 0x1fa140c28105ce 0x13440bd413f827e) (w 0x256140809509a6 0x9cc0bdc5af1061 0x219c32a858f0fc2 0xa06296800c84e7)) (q (w 0x162a161c2c31a21 0x76442b42e780ea 0xc5e355886c8613 0x19da19bc63517ed) (w 0x134443043858292 0x10242008c0e8777 0x62c1e3c4a9024a 0x3dc04a8863168e)))))))) (q (q (q (q (q (q (w 0x1cca0c5c16d01e2 0x1d542d785750b42 0x13c0228d4d1062 0x3dc285851d16ae) (w 0x5b407880c70196 0x282c4b743cd8316 0x18b46a584bf00c2 0x28fc2048401083e)) (q (w 0x31c07b84a9078e 0x62c246816d01e2 0x147411d418b879a 0xc9c418838d0a16) (w 0x101c183423b8316 0xc9c418823b0952 0x10243aa418b8316 0x8ee56482c90596))) (q (q (w 0x214206dc0db10a1 0xe3213dc86104f6 0x1b1425583251282 0x105413d84911342) (w 0x9ee43088510cae 0xb442878b0f0955 0x123428a84190ae2 0x2144430865704f6)) (q (w 0x195c20a88670b56 0x253a13dc86110a2 0x8ec17842d18dee 0x27c211dc27b0cae) (w 0x20c413e886d09a2 0xcc443082ab0942 0x8ee24c823a84f7 0x363c5168b4d04f6)))) (q (q (q (w 0x21ac198884106aa 0x64604a88530322 0xc6a13dc4d300ed 0x379c11d427d8776) (w 0x29040a1423b90a2 0x50e18d881104fa 0x8f4137c26f10c1 0x16bc3f788671062)) (q (w 0x1ed403183570b56 0x21ac198807d10b2 0x25442983910286 0xcc403e826e84fb) (w 0x11ac255426f8286 0xe34183c5ab0952 0x1d143f784d51022 0xcc403e83d902a6))) (q (q (w 0x214413786570722 0x50c2d8883104fa 0xec21abc09510a6 0x255c2ab82f701b2) (w 0x1a3c098878f0f32 0x19bc1c882bf0a0a 0x101c13940d98116 0xd5c43380d90b96)) (q (w 0xf6413e885104de 0x6440a1886b00fa 0x214c1c883310f6a 0x114c07d407d812a) (w 0x1a4409c80a509ba 0x19bc1ad83350d1e 0xbe439c895d0b6e 0xe4415f873712ae))))) (q (q (q (q (w 0x165c3f58316814b 0x29443582f7133e 0x1f439b895710b2 0x2544298391057e) (w 0x16ec0c2821881b3 0xafc3f5826b14de 0xbdc4cf85b7062e 0xe4415f873712ae)) (q (w 0x214c03e80a510d6 0x36606c8859012a 0x1f4052823b10d5 0x28b442c809510a6) (w 0x9bc19880d9169a 0x3661cd82f880fb 0x3ee24c8a090581 0x3ee07d862110c1))) (q (q (w 0xb1c32a832d05e1 0x21541aa8a2318de 0x3ee07d801500fa 0x2184098c48f1519) (w 0x218a07dc0fb09a2 0x218432984cd1a6a 0xffc3aa413989a2 0xb1c32a8a59131a)) (q (w 0x28241aa8a231022 0x21542ec827710da 0x132c431813900fa 0x50e00a826910c2) (w 0x10ac086804f02f5 0x103c0a18b570806 0x132c431813901f6 0x79a07dc26910c2)))) (q (q (q (w 0x1fbc09c8811071a 0x3ee07d82ab10c2 0x20c454389150ea9 0x16c420c8a050276) (w 0x215209cc65d0b56 0x1f6408807d01b6 0x134c26880770581 0xf4c56c807d10c2)) (q (w 0x218a06dc0fb002a 0x133443087ef0272 0x3ec43384d109aa 0x2824430413984ee) (w 0x50e09c886d01b6 0x5ee246857115fd 0x224457284b710c5 0x16ac4ab899f02f6))) (q (q (w 0x50c03e82b7090a 0x4e4436839d0cd2 0x21ac07d886701b6 0x1f604a8853002a) (w 0x172c1e440958612 0x1d42b28a5f032e 0x3ee2b882b281b7 0x82209cc4070fc1)) (q (w 0x3ea0a1c3230096 0x2dec4d8417b9272 0xafc1d18675066a 0x20440c5817c830b) (w 0x1f442b84d110c2 0x19d4118407d812a 0x5960b28172812b 0x55e0ab815d08d1)))))) (q (q (q (q (q (w 0x4320aec6b7125d 0xf041a54173881e 0x62e3cd81d082fb 0x1fc20c8c2a700f9) (w 0xe545b341e789a6 0x8661c688128413 0x8c634188c30d51 0xe3460b81a31105)) (q (w 0x21fc269887d1026 0x1e0a11dc4d5099e 0x7943968a050812 0x220c31687770b56) (w 0x13f417542698cae 0x9be3d1826b8a76 0x194c26a82690fe1 0x133443f84d110fa))) (q (q (w 0x31c41dc8ae484e7 0x34444852d073a 0x175c34484a504ee 0x1ddc2d5860d009e) (w 0x21f420786531106 0x8ec3f882730996 0x3f4329826884fb 0x8ec3f8827d10fe)) (q (w 0x3f6439827306ce 0x249c4c4813b041d 0x83a134c87f017e 0x20cc11e887d0526) (w 0x9a42d585af1106 0x20ca134c23b0fe2 0x83c139c883047a 0x15c432e85ab0b5e)))) (q (q (q (w 0x8ec3f8826904fb 0x2c3c60b426990fe 0x1ab4658820f16ce 0x21f2153c6f900ea) (w 0x3d43c184d1150e 0x2fc153877703ca 0x8ec3f8827d140a 0x21cc07e887f06ce)) (q (w 0x83c26883b6817f 0x16bc139420f90fa 0x8ec3f880bf0b56 0xd9c43f8269041e) (w 0x11c21140bf90e6 0x220c09c8407081e 0x222209cc5cb0ba6 0x21f409c8a7904ee))) (q (q (w 0x12cc07e83670996 0x83e43980bf099a 0x304c57281530501 0x103c13b8889073a) (w 0x3f425981390432 0x13341b3878f133e 0x21cc10784cb10fa 0xd9c29340bf817e)) (q (w 0x7ac41689bc81fb 0x240a09cc2430ad6 0xdf4410420f905a 0xe4c24d4219972e) (w 0x6ec03e42198432 0x19b429a851884d3 0x15cc1fc42738aba 0xd9c617827284fb))))) (q (q (q (w 0x248c302893084e7 0x285c494891c854f 0xb064b6807c8557 0xbae0ed81d70c09) (w 0x253a184c4d3100d 0x12a44e983010b4a 0x4a218bc59f1c5a 0x441fa412994ea)) (q (w 0x269a196c0130012 0x1924248848f08c6 0x1f21abca8d1832 0x33443c241b38366) (w 0x18741a18445072a 0x24721c9c16f177e 0x243a1cdc5b10832 0x1ae2001c7bf0006))) (q (q (w 0xda406d890f09a2 0x5b441240db856e 0xe06d807d0006 0x21fc0bc8069121d) (w 0xbac46388030006 0x16c415582a70bc2 0x1b0a001c1db03ae 0xbac260895f0ffe)) (q (w 0xa9c10080750006 0x75c0ed85b10556 0x36e56e807e8007 0x17143b380cb008a) (w 0xeb44aa86070ae6 0x24741cd8571052a 0xbcc5b1100e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,954868682642325545),(1,8449171782995087269927),(2,73753145997634154232348774),(4,128657491853445),(5,11363649242107861999621),(6,999920077515260000),(7,470472832268456844783858786454),(8,128657491853459),(9,128657491853475),(10,253),(14,1387146622408237061),(15,129659803073003585993244677),(22,75869098151295486478295164),(23,106115154387046),(24,959367338091946148),(27,66800162143235817224806557),(28,1126030764498788522),(29,340317595600916221537103326625334477447223),(30,1144045712696524903),(31,14228324449),(35,14362927207),(38,100616656592982),(40,1031441425945133208),(42,1098995421161332935),(47,40546098969140114404120146800739155992),(49,309515839865008225913460400134),(50,1135009365041324077),(51,954846692409614360),(52,1581141),(53,8375790200495231377510),(54,1823983139865886726),(57,6752319071829623316532),(58,15369789542),(59,1026937271796375576),(61,959370087072440498),(62,1409068),(63,11678236816),(65,9298190421031528144920),(67,9334782164709875376193),(70,8449577160294441730144),(71,8117553784117240676509),(72,8707921628427396628576),(73,1107986125795041430),(74,124830667691178069007491127),(75,66498742340564505190441044),(76,6752269523437428449382),(77,9408663729242681507942),(82,11843372681563199725623),(83,129757741752422),(84,100616656592993),(85,1387141674135920659),(86,8458527413569014467755598292557830),(88,97318390276254),(89,11363577188362316259333),(90,207993875130454222513822023684),(92,125909316288644),(93,1031423831812808851),(95,7084360440960562659373),(96,212945636025510547506212257796),(97,959369535638675603),(105,1148535015250239645),(107,729663412841750553),(108,11437274089915626545174),(109,108863329386632),(110,963870386419851410),(112,16980599013),(113,17046683689),(122,108862993801312),(125,9371927892375013998689),(126,6490680587194973907460445549297670),(128,9371815253450156384309),(130,824258248886706329),(132,13289160800),(134,118211460235366),(135,1135012665723715625),(136,959382731590189211),(139,8117549279966917795987),(141,114856365416451480232886332),(144,7121289988699245977733),(148,563000534916046884),(151,544750443698973227946163257468),(152,15369724117),(154,14094708658021261910047),(155,819744746271850540),(156,945855407806429538317363003494),(157,17114718310),(159,95668317380752),(160,1103481423031443480),(161,869294245563015313),(162,103366307348534),(165,9076626847213796245663),(171,14462684238689358585862),(174,125357278593124),(175,99517413531801),(178,95668317429856),(179,1441212908016468015),(180,88521357598816),(183,88521223381088),(185,118210654158944),(186,1108016365385072742),(187,1076460377708183655),(188,8412462951230563754008),(189,9372085518361971966049),(190,77078245219249010892988586),(193,684616969194315800),(194,63477006094381798199058578649008005175),(195,8670816494189718904986),(197,539798683283554770167966974092),(198,77077359820566719657975910),(200,12953460780),(204,3434484912724625886114480814164746380605784070),(208,106114214838425),(209,118211795001440),(213,140202900504617),(217,125905155678252),(229,1783450743219552262),(230,1026919682631073957),(232,539798683283568282616250826892),(234,11363577188362316185625),(236,1581152),(238,1098984424501346485),(239,824258248953856158),(242,118208842719334),(243,98966247743540),(244,96218610196582),(245,100616656707686),(246,96218475946086),(247,100616522457190),(248,100617059360870),(249,819750800968704162),(250,1783483732595408962),(251,819752450236145767),(252,8449424030210529992807),(254,130870831952070099880812585),(257,33551713334925124348428332),(258,2576175532481312576006844515188742),(259,156),(260,70730314890220071692271668),(263,8449464570855527096422),(264,631420753558776215540413472915),(265,828757450534715545),(266,544757697290824936265478283348),(268,1053963823470313568),(269,959369537115234437),(271,16577634500),(273,8671001142324062691491),(275,130857722839136),(278,106115154387097),(279,1031424931324518553),(280,9408947493956987871376),(283,1062963873081319526),(285,12080021529),(286,1031441423998853223),(287,115461123573245365132935262),(288,73752592523255998645117085),(289,1071982617677865062),(291,309517654545023244365528997924),(292,1099004218327769221),(293,1144042962843959422),(295,53199119357137852752724021),(297,135802304004277),(298,869291496448491673),(308,125905424130092),(309,4237577169921632248845041063192876212468162566),(310,761200156850913382),(311,517282369375199249126591926659286647021574),(312,6789194547778630656133),(313,555403967635451943373432559532556947922950),(315,2089056),(317,1026937271796539457),(318,124804368728166),(320,990906277969002591),(324,1130520068394278996),(327,7121267455305999761459),(328,1067472972682731604),(329,2089045),(330,124259243704422),(332,139105066983520),(338,138548666663009),(340,95118293147793),(345,76775866325516148255015009),(352,125909249466412),(353,1396146123604926483),(360,9076779986095076327526),(363,1099007517064011940),(368,1108009766435995750),(370,7121298999746523037849),(371,1099004216314462310),(372,103366442524836),(377,11363757354887533731885),(381,8117553795110544859232),(383,1581143),(384,1108016365384810598),(385,923328092960784517),(386,76473782570673566584815718),(387,1098999269653028965),(388,125354526933077),(391,16980123744),(392,17114341472),(395,77078024002449608306638950),(397,2072672),(406,128657491853511),(407,4686036000205548462125),(411,14765695155),(417,102815948365981),(419,106115691405456),(420,855787295844155546),(423,995364242830393397),(425,943374390088021095001650323500),(427,75566940623007205430173909),(428,8449437544858776707205),(430,1387164214527172653),(437,76776124697031168547766430),(438,1098995421160906848),(440,103916399665196),(442,7121285486199331594393),(444,125908377051238),(446,139103053258848),(450,139652943274081),(452,9335178530960543424669),(453,118209782243430),(454,121510330343520),(457,41874576518243460693650984068071268405),(458,121509793472608),(461,1026930123293245481),(466,105564391383104),(467,121510330736736),(469,14967087200),(470,130855172620390),(471,1396198901304172582),(472,14810964783923121415651334),(473,106115691372688),(474,115460754669907780031168614),(475,140202699579488),(485,6494033129600969670758),(487,14020088492707092594733),(488,945853595709102781731126804542),(493,70730204146705235658997925),(499,122610244640864),(502,1603406818917769252),(505,108312768168068),(506,109412279795844),(507,116009349562500),(508,124805442584708),(510,1459212463857246212),(514,1031427680909017221),(518,122609976205408),(519,1712224),(520,32040039520045926950993986),(521,579417600612967842296559280261),(524,14430036070),(525,100067035111527),(528,14026940512),(530,102266795630643),(534,9335106463470297022591),(540,4237560836368202573108849644834255883902959620),(541,121510733455456),(542,112710814679172),(543,14228095060),(545,1098981675453816985),(546,121510732996704),(547,120407396073604),(548,129203489095812),(550,122610245099616),(554,1004422578033639521),(555,1053962172860792965),(557,4685765761687045447705),(559,1144036915529629793),(562,100616656592998),(563,116559507521561),(565,959382732328476774),(566,15369609380),(567,134154848739524),(568,58337681405931214381228185),(570,1031427680909017261),(573,8052879221495280024446808461721604),(575,9298154428528259072097),(576,139654889734241),(578,124524045456307010006327346),(580,129757741351045),(581,15052948535398095282194),(587,116558433886292),(590,16980091061),(591,11363649248705267540013),(595,1098981675319533731),(596,14765695172),(599,1841997538375368710),(600,139650124816510),(606,1031448573777354885),(608,8449572624804480557117),(611,75566940623005555088785586),(621,8117414164280642871429),(624,1873567272363868222),(626,9408681745840482754707),(627,9003065076192315613389),(629,121510733471846),(631,1769972933713297474),(632,2535571102215730766344075073740806),(640,9408947481311798935648),(643,1099006966570328274),(648,122060220833894),(649,14610393299268996825094),(650,118211795009632),(651,995413729444667494),(652,435579043897361967101744708191226041860102),(653,29015916919841163460083718),(657,7727912524777882931335927376838662),(658,15089873537195483340806),(661,824258249222332518),(663,14093884496543493054526),(664,227057338966066),(665,117112149655684),(667,12913153249393756520478),(668,58493130969887786238063657035741003806),(669,4237577169921632248848063414657918930960883718),(670,14811038588914364519153670),(671,14610114065644726198278),(672,7707630123940087290879244191105069),(673,15053106174029839482925),(676,1031430429822328989),(678,1144036915530088606),(679,767560607052231791949409345542),(682,8449563652246419710036),(683,1072092950022066122254306435078),(685,125907236135081),(687,8707800060926620917862),(688,9076784490794282647705),(689,130571663156617975836426300),(690,125908376911974),(691,940931155360002490648741994502),(692,41542533232721410962531291272490033276),(693,16577388646),(695,163421989087109479419942584324),(696,16577650790),(700,117661971939353),(704,7896035225944951242888),(705,1108014713231712358),(707,7822284269647615918121),(708,37783433354935644885319712),(711,129757741613220),(713,73752592523252699774525576),(714,1031445275242553477),(716,32039855012065095621033988),(717,2072661),(718,135255702421606),(719,17114783846),(721,16040943718),(723,130856313471078),(724,117111142981728),(726,14832853088),(731,3383611),(732,69218825407645030770286653),(738,16040452198),(739,1135012671697289277),(747,95668317397088),(751,134698496720948),(752,335897),(757,106114214789273),(760,824251651548455014),(761,828758550046113894),(762,8228234248557685874828),(765,14093884496543895527471),(766,1648378493627318318),(767,118211594076262),(770,125908511146086),(771,118208641286246),(773,140204175573094),(774,134701919838310),(777,76775792588079449318080608),(784,125908779966560),(788,1031441423931326560),(789,1945622115810689074),(812,1148553159608295574),(813,130854165962854),(816,1099008066819752038),(817,1099008066820087910),(819,106114214764697),(821,14832803936),(825,1031448574113259684),(830,118209782112358),(836,13154451552),(838,1711436585126076507),(843,1004424227301081185),(845,7121267469050499432550),(855,139646433239081),(857,69218936092636716785778784),(858,8449577152048104521824),(861,7821991513130707460149),(862,1099007517064077481),(863,25390246427773483714920452),(865,7896161296493450895420),(867,125352782102624),(868,55617339971800227956981862),(869,15089733908562725355524),(871,139103590449254),(872,3449141),(874,65969186582499912540895320075426480134),(875,3547417),(876,9003042553245503996109),(877,963875879145414709),(879,19647332235249081842401302),(881,93998594453823910320685101),(882,125906229502054),(883,65969186582489334403057685925934080006),(885,519972560624343503476501620839113801875486),(886,9297974257601974780028),(887,8080475632439965982867),(888,92919471218838),(889,1076460377775333538),(891,135255702159462),(892,15772344422),(897,3547451),(899,8449577159745693040742),(901,9408915957763809050708),(903,8080633274372057178252),(907,3416373),(914,3449143),(917,3547447),(918,968381683366830182),(919,3416379),(921,130857052069990),(926,3547457),(928,117660227215418),(929,3252549),(930,99517145022617),(931,8449410519962276364451),(934,11806488200064876781609),(935,3514711),(937,846777897163497605),(939,756693807639068712),(944,1144003375592931454),(946,3514721),(947,1026909785281298532),(949,3449189),(951,9224214310602019152016),(953,792376530320781445275872280607),(955,125356406538292),(956,17114497049),(958,4990032371242582009589378387992629),(960,963859390498111574),(961,810737003167514676),(962,864780198695960640),(963,819744202422255670),(964,729666712316706840),(965,968389380887748710),(966,1134996176338190460),(968,75564874330933331513000077),(969,1098978926540390553),(973,11879686302),(974,959370087072440467),(977,11806479192865353621549),(981,4686036000204541804589),(983,954852191243370580),(989,129205167038566),(991,125908376985702),(993,99517815881786),(995,14295867549),(1000,9039746869864923635853),(1002,140202900766822),(1028,6789226070776260657254),(1034,12953460894),(1037,74355948493304303560368272),(1038,1053962173800874068),(1045,139103590588518),(1056,11806208974139200823344),(1069,986391133604241540),(1071,11806208973589176516653),(1083,1396149973036736550),(1085,11806488200064876847136),(1090,968391030155190374),(1096,1396149973036736534),(1103,9335083943821416136806),(1110,125358687682657),(1115,74357276726433804014887014),(1119,120960574849203),(1121,140200551866512),(1129,16846069956),(1132,129757741736100),(1134,1135035763789889620),(1136,1099008615502201037),(1138,117112082702469),(1139,1031433178601300070),(1150,756693258285949060),(1152,9408830389920846012573),(1154,1396207697866973237),(1156,68613218786218541195608166),(1158,38388006873147058308923428),(1162,1108016361559580774),(1167,73753182891128349166551142),(1171,130856783634534),(1174,6752301057431114416230),(1181,75566940623001157109194899),(1182,9003042553245571104865),(1183,1144045712361414830),(1184,14362542177),(1185,89070240858244),(1186,11879653534),(1188,8449626716384091381906),(1189,584365431650461100515561529484),(1191,128657491927237),(1192,108314177724548),(1193,1387141674270367764),(1195,3383607),(1198,3416445),(1200,1715907196317302816),(1204,828755251310043281),(1205,115763650198590891613986876),(1210,11363649245956354228269),(1211,11363757354887399489581),(1213,11363464594523139973161),(1214,9002853380618328506525),(1215,1860053722890649650),(1216,69218825353623829635694676),(1221,3547445),(1222,968376734759198867),(1223,3137857),(1224,38388006913682203868504096),(1225,959382731456159913),(1227,116561118240832),(1228,170427993702407),(1231,3383679),(1233,828755251108757640),(1234,1108003720128938134),(1236,108312969625746),(1237,95668317429913),(1241,75566866754954021261688934),(1242,130307497607301),(1243,75565907353110007013286051),(1245,833265447134036008),(1247,959364587500781715),(1248,7748489590711606521377372486189158),(1250,2629941),(1252,97318120980524),(1254,15235457220),(1255,15369674916),(1257,134155184333013),(1260,9002857885867424686243),(1261,7010587004609315938406),(1268,9335178530960543539357),(1272,17114832992),(1273,9003042532902390931589),(1275,6494042136800291741832),(1277,125909249728676),(1278,1139544861512597606),(1279,1711436584052023349),(1280,134154714382483),(1281,14020097521898190503981),(1282,1108003716101988454),(1284,954832945695694908),(1294,9224227824150619988131),(1296,1031425481348817032),(1297,1135006073687121981),(1301,828759099802149000),(1303,15235514581),(1304,14020088501504192290861),(1309,138001259675772),(1311,134155184300245),(1312,139102651064477),(1315,8449455557607280443525),(1322,8191345281055680061597),(1324,129757741490339),(1325,7859155249146438557843),(1327,129757741859029),(1328,9224218816401340883101),(1335,94905362591999278646181930),(1336,1098981675722277045),(1340,1711437685778645052),(1341,968375087236645017),(1343,1387144423317872676),(1347,117111277166725),(1351,9372081002112122069045),(1353,134156191047876),(1354,1099004218327728261),(1355,11806488200064943972400),(1357,119859250946199),(1359,71334187369106840803901597),(1361,1135012669683114037),(1362,138004548853924),(1363,11363757329598632009764),(1365,968389381894627481),(1373,828755250907390102),(1374,9039760383413524512922),(1376,99517815881782),(1378,1711436585125814331),(1381,968371786755522707),(1384,1396146124611698710),(1385,1387144423317872660),(1387,1098981125563719849),(1388,1135012670756855861),(1389,869298094323605668),(1393,8117414164280441512081),(1394,1720444885033271358),(1402,56826413396899792099238028),(1403,9335115476718341922949),(1406,117660629770304),(1408,968361891486441608),(1414,65893984296366659362726035),(1419,11363464595622852927529),(1420,1026913077574344741),(1421,869298644482179126),(1428,92369178107928),(1429,1711437685778513980),(1431,767578441438653140432763371542),(1432,75566940623001156505100451),(1434,71333523232275341860118673),(1435,8670825501939333521581),(1437,8670825501388973645981),(1438,8670825501389309190301),(1439,101166412464281),(1440,93697986771819783837376562),(1441,16846127317),(1452,74357571982443518782259332),(1454,1819515279467397166),(1456,2398355981899552628777),(1458,1053962173263904832),(1459,1053962173263806516),(1467,1391648023146627120),(1468,1139539913710731452),(1471,1053962173263708200),(1472,14093884496543291547707),(1474,4612140932570844381229),(1479,11806208974139200626713),(1483,1135035763589218428),(1484,1396185707433091110),(1485,9002880406064719110308),(1486,1031423831544315944),(1489,134152969453749),(1495,138552693424252),(1498,71333560125763489614766213),(1499,106115557138476),(1503,1135012671696379957),(1505,9408870918461617520724),(1508,1720506457818873950),(1510,14093884498192558989367),(1511,12953559221),(1518,115463853326514027334344751),(1519,14020097521898660306997),(1522,11437553318590417379350),(1525,1062970472097415308),(1528,11806353092076122857503),(1530,1031430430157873321),(1533,6863004039872313966650),(1534,1391679361644118066),(1535,8412530542063110619180),(1536,134154714497157),(1541,896324638480736406),(1542,828762947488784531),(1544,11806479192865823391789),(1547,125908847091925),(1548,15369732309),(1550,134154714497117),(1552,1711436584387829820),(1559,1711436585058664493),(1560,1387141674270367780),(1578,6789226065828525580424),(1580,74357940935341590908985522),(1581,828762947018973320),(1583,9002880406064584663187),(1588,828759099802157209),(1590,7084364974254185283648),(1591,986391685037916307),(1592,14020097521898190544941),(1593,1098981125765111965),(1605,8154420250116200046739),(1606,6936696433977169420421),(1608,8117409660680814092428),(1610,122060220711091),(1612,207993875831552096154192756740),(1615,135805525598372),(1622,76774906955189633609343102),(1624,134155788370125),(1628,15369789653),(1629,15839568085),(1633,74356059205296692592320662),(1634,130307497607292),(1635,9371972910221762240575),(1636,101165808427141),(1638,8080529691580627828893),(1639,56826413392396192471875724),(1640,8043699253277296402579),(1643,134156191047844),(1645,8670825501939333456026),(1649,9003042535651170205859),(1650,125356539822121),(1657,125358554021972),(1658,8154415749262129758261),(1660,38388006945207401260097577),(1661,7084410011900531949695),(1662,14765695109),(1663,1950094376739184676),(1664,125908377272518),(1666,6715430087282637553718),(1668,815248300920045721),(1678,1053962173935091798),(1683,9408965512754416566462),(1685,128657693253756),(1691,15369691349),(1693,7822284280641524047925),(1694,9298113881829370470453),(1702,95668116070537),(1705,1148548761561784510),(1709,1053967671761666148),(1712,968375085223272584),(1723,14295793757),(1725,116559507628072),(1728,1135009372758876221),(1729,4685765761137155350569),(1730,8449532113851935424645),(1732,7748194942241065255946335701008450),(1734,9334975842585475784837),(1736,9297969753445880012840),(1738,11806208974138261184544),(1742,1139531114798645405),(1744,6936818032266821443724),(1746,851279846650101800),(1747,1720444882952659003),(1751,7822234731705210650708),(1760,14363033697),(1762,105564391399488),(1763,968375087236792473),(1765,116559507677268),(1766,117661972045908),(1767,11806479192865823367209),(1770,9371810785588483047585),(1771,117660629868608),(1773,62870636594534725597626501),(1775,125358554021985),(1780,968374536876777616),(1781,572008833682432038),(1783,882795697186898053),(1785,138552827412577),(1787,73751559392992931215515712),(1812,851279846649987112),(1813,11400380600668360351776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2484415859b121d 0x17840bc80030c0a 0x862001c1db03ae 0x132c0014219888a) (w 0xaae17f8002854f 0x161c175c4cd0c51 0x75c0fd82ab054e 0x9da153c1db0006)) (q (w 0x33ca155c003099a 0x271454b42ff84f6 0xee615b836505ba 0x12ac254863b05a1) (w 0xbfc0ed81d713a6 0xa9c155893103f6 0xee449741db8b62 0xb4632b864f1106))) (q (q (w 0xb440ed84cd0cd5 0x8040ff81fb05fe 0x16c415382ab1262 0x76446541db8006) (w 0xa9c26681db03ff 0x952001c5b10006 0x1cc43741bb8376 0x120c025842a83b7)) (q (w 0x8062f4807c8097 0x42602389410211 0x42212ac5ab0305 0x201c329840708de) (w 0x19e0c1806704aa 0x42615784210c3d 0x1f20c1c1c91529 0x1e3c2b341c5838a)))) (q (q (q (w 0x72639885b70e4a 0x1dcc12ac2650a79 0x210404581c90666 0xd6c33780a507b2) (w 0x1fda132c2bf0722 0xb2467142a780ce 0x24bc52088288557 0x902168c913123a)) (q (w 0x8ec3f84241871a 0x906120807c8773 0x4063458101151d 0x250a1ddc3f30959) (w 0x106402781e5150e 0x1f21e3c571140a 0x120c03f425784ae 0x10a40ba82e104fe))) (q (q (w 0x17fc06585710832 0x22642688897091a 0x9f426a87f3099a 0x133444c8571140a) (w 0xa521e4c4d50fe6 0x9f41e48d4d03da 0x28140658a870f0e 0x1fcc20c85710bfe)) (q (w 0x133444c848d09aa 0x22721e4c4d1112e 0x16bc1e443cd8b56 0x20d411e83cc87bf) (w 0x225c26a87f307be 0x1f21e4c3c909a2 0x13fc0fa421d843a 0x1a4c05a847b09f2))))) (q (q (q (q (w 0xcd410b82390146 0x69416f866f0666 0x2422051c2dd0336 0xb1c4be419b8c8e) (w 0x85e1c1807c834b 0x1f211cc37700f9 0x6dc03e42df8702 0xa8e151807c836f)) (q (w 0x1f2150c2a100f9 0x70c03e41c7838e 0x6c60d8807c8387 0x1f20dcc1b900f9) (w 0x17bc03e43778bda 0xe0e2ee807c8703 0x1f21e6c94b00f9 0x96403e426184c2))) (q (q (w 0x74e11981d284b3 0x1f20e6c2330399 0x97403e405d80ba 0x96e12d807c84bb) (w 0x18212fc25f00f9 0x8cc0e740618466 0xa7e14f807c839f 0x1f2110c22100f9)) (q (w 0x8cc2fb405980b2 0x896112807c87bf 0x1f214bc29700f9 0x94403e4245848a) (w 0x936126807c84a3 0x1f202bc05700f9 0x288403e43e18ede 0x10563e8807c87ff)))) (q (q (q (w 0x1f2210ca9f00f9 0x2cf403e442795c6 0x10d659b807c8867 0x1f2230c79b00f9) (w 0x93c03e446995ea 0x11ce59a807c849f 0x1f223dcb0d00f9 0x8cc63744839922)) (q (w 0x124650e807c890f 0x1f224dccad00f9 0x74403e42238446 0x11d623a807c83a3) (w 0x1f21a1c34300f9 0x8cc56c42a98552 0x1296668807c8943 0x1f226ec2331445))) (q (q (w 0x57c03e44f3948e 0x13e65da807c82bf 0x1f20c3c18700f9 0x156c03e412f825e) (w 0xb5e16b807c89ff 0x1f2282cc8b00f9 0x15a403e4509999e 0x129e253807c8a1b)) (q (w 0x1f2287c2330b8d 0x8cc08d45218f22 0x136e26d807c8237 0x1f2293c7bf00f9) (w 0x1eec03e45298dca 0xf2e1e5807c8a6b 0xf6a2a5cb3b00f9 0x84403e43db8466)))))) (q (q (q (q (q (w 0x2c6058807c8423 0x1f21c4c38900f9 0x86c03e455b936e 0x486090807c8437) (w 0x1f2295c52b00f9 0x85403e4117822e 0x1396272807c842b 0x17a148c29100f9)) (q (w 0x25c03e405f8466 0x8ce56b807c812f 0x1f2109c21300f9 0x62c03e427184e2) (w 0xe4e1c9807c8317 0x26a203ec1bb00f9 0x23c08b41bb8362 0x9e413a8256822f))) (q (q (w 0x9e60e1853284eb 0x2406bc0d70f11 0x9e4178455d8022 0x156c2994279894e) (w 0x86e32083710436 0x70e0e181b10a65 0xf32184c3091225 0x152c08c80ff08c2)) (q (w 0x14aa1e6c2c7030e 0x4c2ae452b8b56 0x13dc2a88d888abb 0x30bc2d786af0baa) (w 0x14c43ca868f13fe 0x25ec38a86d1133e 0x14c615c835f0cde 0x1ef43e2822d0f61)))) (q (q (q (w 0x11f423f45698f52 0x9ce292827288fb 0x1b9a06cc0bd01b1 0x2c6c0a2452586ce) (w 0x5161e982b7084a 0x10cc11c8ccd0ab9 0x10ce3298612884b 0x145421985ab1261)) (q (w 0x134c48c84cf1246 0x179c331456d89aa 0x10cc549824b008e 0x194c2038d010c42) (w 0xd9c6ca4433881e 0x15d6071884e8ae7 0x1a2c08744b18962 0x97401382588b0f))) (q (q (w 0x165e31a8abc8b23 0xc122d0c04701e9 0x10c07b4305892a 0x7ac4b4809a8b4b) (w 0x79450289428137 0xa7c03e45bb809e 0xa7e24685fe80fb 0x1982119c6570465)) (q (w 0x14940e545c38402 0x5540cc41cb8a36 0x2b9426c82028333 0x80e53c86690d42) (w 0x30ba10dc48f0435 0x1d0c3ac850306ce 0xff622883fd0b32 0x20ca0a1c0710285))))) (q (q (q (q (w 0x11461e983271376 0x9ca281c56d1019 0x9ce2b987a30516 0x13ca145c6550555) (w 0x81a155c0591b42 0x5bc103451b85be 0x15ce33584aa8adb 0x1666103816f167d)) (q (w 0x38c42788a3063e 0x135440645c78a06 0x38c42788a30152 0x8f41e340e38b8e) (w 0x134426689191246 0xf1c48c423d9262 0x133426885ab1246 0x15c42dd423d847a))) (q (q (w 0x28e4ae80a28b77 0x25222e3c1af13ed 0x177632984071402 0x91a2f1c40b0e59) (w 0xe3424d81a70ba6 0x22ec49184cb1232 0xfec2d580630832 0x76407a868911a2)) (q (w 0x40447787e7009e 0x5449b820702de 0x8f407184b11112 0x18c219893080c7) (w 0xf3c21c4433847a 0x1c8c38b895d0166 0x83415485b31682 0x5fc0d7807f0496)))) (q (q (q (w 0x343b085c7088a 0x32c25d80c7128a 0x5bc201840b01de 0x13c07a840f0d12) (w 0x24642658923040e 0xadc47787e70866 0x24dc080823d01c6 0x24c42588889002a)) (q (w 0x18e281857500c6 0x12a40b2802b04e9 0x12ac299805909b6 0xe341a182390482) (w 0x38e02183f48167 0x223418f804f0d91 0x280c3cc898b05e6 0x128441c816f0b56))) (q (q (w 0x16c40348481119e 0x15dc031849904f6 0x115a034c207002a 0x15c420c85bb0ac2) (w 0xc5a080c04f0df2 0x18c41984f50c16 0x257457282f31462 0x1cdc39c899f0e2e)) (q (w 0x2f42678cf301fa 0x181c42284cb096e 0x2dc2d585770f62 0x3f613b8062817b) (w 0xf7a0bfc3671406 0x1dec23185fd0b66 0x14b4257861f001a 0x1a8457281350bf2))))))) (q (q (q (q (q (q (w 0x103c13b80630cd2 0x1e3c4ab899f0b56 0x54c045828502fe 0x1ec43d183d91822) (w 0x4d642683670aee 0xbdc17c81d70179 0x255c4ae868f0c4a 0xd9c2e987370e72)) (q (w 0x2f64268835026a 0x2f209ac39d01f9 0x2f641a81350636 0x12a4227843b16fd) (w 0xaf41fd801b0d7e 0x69c19782e30576 0x6e24c87b10f56 0x73c4d480450855))) (q (q (w 0x24c3c989c1018a 0x15ac32b82c50632 0x1124061807e826b 0x10ac32d81f1008a) (w 0x20dc2d186f70096 0xcbc1ae801b07f6 0x133c3f681351066 0x14544cf898b108a)) (q (w 0xbfc334878f0f32 0x15ac207857718e2 0x21341b385ab017a 0xbba00dc0fd0636) (w 0x20e205ec655173a 0xa4c031417f979e 0x12640bf8a09047b 0x302c3f6417f86aa)))) (q (q (q (w 0x269408f838d09aa 0xbe405b84ab095a 0x20d415f83910dc6 0x38a432b80d30cba) (w 0x20e41c3884d1b4a 0x210c246820706fe 0x154c4b040d382fe 0x12ac27a838d0d22)) (q (w 0x18c1cb896b0d46 0x195c1aa848d01a6 0x2134337817f1086 0xdfc41c8da5070e) (w 0x6c42440d3840e 0x2114266838d1832 0x38a41bf883901a6 0x34e0bf8843040e))) (q (q (w 0x50e16281430d35 0x45a0bfc3470691 0x183c11841178a0a 0xde08f80368483) (w 0x3002125c6031355 0x265a13ac6490c6a 0x37c13a89b500ee 0x1724225816f02da)) (q (w 0x8a432186470496 0x134448942bd9356 0x24ba18bc5ab05ff 0x26d418b435d8b56) (w 0x6e428443178896 0x191c18b85c886ff 0x8c422a8a3f0c86 0x584225863d0496))))) (q (q (q (q (w 0x18c461803702de 0x26ac114816b057a 0x176c2e440378c6a 0x8a432186470496) (w 0xd9449742299356 0x43c41c42bd9196 0x191c0f48300862f 0x1ccc22a41e98c7a)) (q (w 0x18f432384810462 0x92c01b82290896 0x5ac0b7816102da 0x18c6008076806f) (w 0x8a6324863501be 0x92e11c821d0315 0x92c0e680450605 0xdc163800900b6))) (q (q (w 0x1602181c9ab02c2 0xb541818901008a 0xb340b682c70652 0x11746f743038452) (w 0x138c1258009039a 0x18241188303023a 0xdc4d582c70c7a 0x476114816102d6)) (q (w 0x73643780bf110d 0x225c421839d16c1 0x35ec715897a8453 0x13ca181c4dd039a) (w 0x221c3c23900b2 0xc0c2ca851d0a16 0xb3415a811d070e 0x5840b68153058e)))) (q (q (q (w 0x5bc18b803702de 0x361201bc01502da 0x92401b411d80b6 0x7a2181c6470c6a) (w 0x300448941e98b8a 0xc0c0f485ab09a2 0x26ac0b786490c6a 0x6e412b4037806e)) (q (w 0xeac12040b18162 0x2c40c541e980e2 0xd141638da10607 0xdc096812309d2) (w 0x11fa1c3c23900b2 0x172434b869908de 0x191c307824103d2 0x13a4321863d0c6a))) (q (q (w 0x1c62208071068a 0xce40f4c33f1919 0xcf409242419186 0xca46644339825a) (w 0xcfe16382cd006e 0x53406e84bb01e9 0x23121d5c04301de 0xcfc1d584d11802)) (q (w 0xb5416686490c6a 0xc9c2d2433f806e 0xb8437987328757 0x12ec13a88430b5e) (w 0x191c077814d01ba 0x1ac41c240dd8c7a 0x374010812305c3 0xcfc1d5836f05a6)))))) (q (q (q (q (q (w 0x37616682d5006e 0xcfa1d5c6b100c5 0x16c23f43cf8d6e 0xb84093812309c6) (w 0xdbc06e8499079e 0xd1a06ec037067e 0x7620f4c36f03d2 0x1fa06ec33f01ba)) (q (w 0x36841be838500e2 0x104010812d0246 0xdec6c68009004a 0x1da010c0371b3a) (w 0x27a4355806315ee 0x8407b83290bb6 0xdec6ce8d8d0012 0xb34321864701be))) (q (q (w 0x3741e98037058e 0x2401485f48043 0x10c08e8cd70b16 0x1dc50482290382) (w 0xa4256404181be 0x1041b683850246 0x10603183d30942 0x2401484e30249)) (q (w 0x10c08e8cd70b16 0x1dc50482290382 0x18c020833d04ea 0x18d415a864701be) (w 0x73425080370c92 0xb1c06e83d3070e 0x162a020c021059a 0x1612038c0270052)))) (q (q (q (w 0x26d420586350c8e 0xcf409280f789c6 0x47407b812c823b 0x132c1db889881ef) (w 0x3da08ec89709a2 0xdc31a864700e2 0x9dc34683fc80e3 0x2e1412386d10f2a)) (q (w 0x244c0d389770ba6 0x128415a891711ae 0x1c414980f787a6 0x7340208017023a) (w 0x3741e983870042 0x1632010c2cd058e 0x300401040418bb2 0x8a2010c6490c6a))) (q (q (w 0x128403b8a090492 0x102c215407187a6 0x13441e480f7008a 0x9043548617002e) (w 0x73413a807100c6 0x18d415a864701be 0xb1c16686430c7a 0xf4c0108387006e)) (q (w 0x116268887c802f 0x18a00bc015002d 0x27c40048b7900ee 0xdec6ce8d8d06fa) (w 0x5c1b6803701be 0x8c2038c6350c92 0x18f403b80630c02 0xce402d800900a6))))) (q (q (q (q (w 0x24020864914aa 0xce402d80270052 0xdc32380df14aa 0x192400b836d0042) (w 0x70466b40418c6a 0xf4c2508a090452 0x19241b682b501fa 0xe1c03881cd0c6a)) (q (w 0x241e982cd058e 0x5c0208445072a 0x10403b80fc8083 0x18d406f801706da) (w 0x90469340178c92 0x32020c6430c7a 0x2314240834f0c2e 0x35ea029c873119e))) (q (q (w 0xb942d181d90b5e 0x5c020805306de 0x7a416380370042 0x5c02082c700a6) (w 0x244a029c0370042 0x1c6268887d0f56 0x221c48b8069125d 0xd142e485d900e2)) (q (w 0x11fc240836f024e 0x110432182b50c8e 0x8402080630896 0x14c1638037070e) (w 0x1c60ec88ce80d3 0x244a06ec069002e 0x21ca07bc7ab069e 0x163407b811d83b2)))) (q (q (q (w 0x49c09180270052 0x191c2e4833b068a 0xb1c3218635056a 0x8400b804100c6) (w 0x1a40298037070e 0x5c08e405381ba 0x232a07bc069058e 0xb740cb81d919ae)) (q (w 0x1eac53c87991316 0x18d415a80f706d2 0x10403180dd00d2 0xdc1c38021002e) (w 0x22020c0530b96 0x192452a833900b6 0x24340cf884280a7 0x16e27a8369069e))) (q (q (w 0x16c48b84d10431 0x14c00b8387056a 0x18c01b80210082 0x114222820880b7) (w 0x21cc67a88ce808b 0xb9402d804480d3 0x5c163806906de 0xdc010804100a6)) (q (w 0x5c3588068808b 0xdc0208053058e 0x1a2022c021008a 0x104029804503d2) (w 0x5c0108037058e 0x1eba00bc01504ea 0x192431a84d1095a 0xb54169801707e6)))))))) (q (q (q (q (q (q (q (w 0x1e041db8c948043 0xdb43d783f50996 0x5c01086350c92 0x10b201bc2d305aa) (w 0x1124223878d061e 0x840ec4041887a 0x11435d8784808b 0x1ebc01b80630082)) (q (w 0x5c3c1802106da 0x192416382d305aa 0x132c3c040178c6a 0x112422384c70cba) (w 0x28240318683087a 0x1e02010c3650932 0xfdc1fa84cb0a02 0x1264504803780c6))) (q (q (w 0x5c010862d06ca 0xfcc2d487ae8043 0xde0a080368083 0x282403185af0319) (w 0x1d9a022c49906ce 0x1d5c02281c50b62 0x110c63981a5064a 0x1e0c1b983f507f2)) (q (w 0xda022c0410042 0x1e0c06f80450c5a 0x1e12010c0410042 0x18a010c02103b2) (w 0x132c46240378622 0x1c5c0564041918e 0x126450480fc808b 0xfd407a405386c6)))) (q (q (q (w 0x24008855d16fe 0x134c421405b8026 0x16ac2d78848815b 0x232c13d891281bb) (w 0xc340f8813e81ef 0x134c2bc411d8616 0x194c1d386d8827f 0xae44cf8484831b)) (q (w 0x8320cfc6691702 0x135413b41a5928a 0x8261b2845a83d3 0x81a114c369162d) (w 0xd9c09b416d82da 0x27ec0008a0906b6 0x1c1c44f88b71142 0x22742b8841900ea))) (q (q (w 0x16bc1e981fb1132 0x247a09bc0630b62 0xfdc3198493136a 0x10641c58a050f16) (w 0x134c04182418ad6 0x16bc1e980011412 0x10643c580508107 0x16bc0fd8083091a)) (q (w 0x13ac67e405180c6 0x145433e82b30ece 0xf4c02880f70716 0x18c2d7856b0b62) (w 0x144406a836a80a3 0x3dc327848d0bfe 0x2544182408380c6 0x27f40c4802b1352))))) (q (q (q (q (w 0x193407086050d9e 0x16c41e980510106 0x3472015c5af0ad6 0x18cc658848f1526) (w 0x142c1034051880e 0x3474310893d0107 0x1443298a930bce 0x1304361840714be)) (q (w 0x247403a80151242 0x18c2d885af0056 0x24842e58cf88057 0x1d44158a5f0a4e) (w 0x13042cd892080a3 0x247402880010d86 0x1462d885af07a6 0x134c03384d10d65))) (q (q (w 0x16bc1e981fb0002 0x106445b85648493 0x1442b881fb0492 0x16bc03a802b026e) (w 0x5ec497424980c6 0xbf439287a115ca 0x144428a80b70a5a 0x92407b848d0bfe)) (q (w 0x4dc001839d00a2 0x16c42d783d30056 0x15cc07b402b80c6 0x14ca09bc4cd07a6) (w 0x3467e85d703da 0x14b42fc83010cd6 0x1c943d08ae50d42 0x2caa0bdc6450cd2)))) (q (q (q (w 0x2d843cc87a70406 0xf4c15e82b703fa 0x5ea0f6c92f11c6 0xf4c07b81370c76) (w 0x133418d892f081e 0x4dc25b82fc826f 0x19ac10d84aa826f 0x1e9c163873d1b9e)) (q (w 0x4dc6f58ae5116a 0x19c0f687770282 0x133418d892f0bc2 0x3dc44e8cc70006) (w 0x16c42d783d303f6 0x18a209bc02b00c6 0x132c000417b83f6 0x16bc1e9817b03db))) (q (q (w 0x18c0158137099a 0x5ee1668c58826f 0x16bc01581fb05d5 0x18c01583d303da) (w 0x7f610c820683db 0x201a10dc4cd0635 0x1745f542498bc2 0xc645d142758a3a)) (q (w 0x3dc32b85e100ce 0x4d2149c3d300c6 0x4d60fd874d131e 0x4d40dd81c30959) (w 0x19c0498793018a 0x103c14988b50bc2 0x86c4978669099a 0x18c07b856b0cae)))))) (q (q (q (q (q (w 0x934092413587a6 0x15340a485c9024e 0x1fa092cd5b0b46 0x49417d8461046e) (w 0x342e58a2f1686 0xaa40b787c7158a 0x19c1038523071a 0x3dc3ed8d830bc2)) (q (w 0x49620783d300c6 0x33f420a84830ecd 0x81c1c680b30686 0x2ce1e9806301ee) (w 0x5be0b784cf100d 0x1e7c26b895d0a81 0x17e42d1869f129e 0x296c25480210cb6))) (q (q (w 0xe3467e86690932 0x14b41248021840e 0x81c1c6816f001a 0x103c09288b50166) (w 0x238c1e980f70966 0x4d4441836500c6 0x4964ae8bde8167 0x24ba059c4cd0165)) (q (w 0x4dc0f680b30436 0x2ce2d785b10056 0x19ec13e8b310ecd 0x193c07d8a05150e) (w 0x244c4038179091a 0x15c41cd84d109aa 0x13342d785b1123a 0xed42758a2e826b)))) (q (q (q (w 0x3ee031848d01f6 0x227405b872b15a1 0x22140eb89a50f4e 0x244c403817901f6) (w 0x15c420c84d10bc2 0x24bc33485af0966 0x4d603185b1026a 0x22b209bc0c50ecd)) (q (w 0x377a09ac5b1026a 0x16bc266891d01f6 0x18c33485b103f6 0x2e640ee88b481f7) (w 0x195c0a1889d0006 0x1e9c39584d11226 0xc8c2d7806301f6 0x7ec09a8777100e))) (q (q (w 0x57405985b11196 0x135405985b11196 0x16c405988cb03b2 0x225c2a4820681f7) (w 0x18543998dcc826b 0x243a0a1c07509a2 0x57617a84cd0e0e 0x50c52c84d1026a)) (q (w 0x16bc07d81fb03b2 0x11c415483b2826b 0x1a6a0a1c2df0322 0x22bc16683750562) (w 0x81c24b81430a62 0x50e0fd815d112e 0x81a0aec38b1b99 0x22bc23682890076))))) (q (q (q (q (w 0x1df445b81930746 0x243c2b884190c0a 0x1c0ae8897099a 0x1d40fd887d0286) (w 0x16bc26880630cd2 0x245a01dc13501f6 0x76401d84d10d6e 0x7ec35a8afc8077)) (q (w 0x4d42f087f6826b 0x15c46eb4135918a 0x38452c87851276 0x4d42c388cf0bca) (w 0x1954658818316ca 0x1be457e413580ea 0x4d646281350287 0x320a1c1431189))) (q (q (w 0x102c47e8b65089a 0x1ad40b984290806 0x1a40a180410832 0x50e0fd831b081e) (w 0xec462813509a2 0xee07d85af0166 0x149c2b2813107b5 0x101c54980751962)) (q (w 0x3ec01d83790ca6 0x9d201dc1fb0b5e 0x4b410340b38802 0x12ac19b827881f7) (w 0x192413c41318cae 0x1e5413941358cae 0x1ac4e6415d8e76 0x123432b864b0b5e)))) (q (q (q (w 0x134448e89130cba 0xb1c01d8683099a 0x5ce13b803a82df 0x220c2a7816f1169) (w 0x1b443928b170b5e 0x24bc1b3817302ba 0xea0aec7db11c6 0x18a0aec15d0d56)) (q (w 0x35843b3416f8d56 0xeba0b9c04f037a 0x2a9c38a80f312ae 0x75c0cb81731106) (w 0xab40d08c691456 0x13c116889d064e 0x5e6333820681e7 0x243c44b841911cd))) (q (q (w 0x8e410a41939086 0x68c46d41a1915e 0x59c2fe41a391ae 0x15fc16d80e68377) (w 0xadc15d86bf0182 0x2bc00e801e8183 0x21400fc0c10352 0x144c29f83dd0112)) (q (w 0x6ec350839f0742 0x2ac269842f086e 0x10c400f40af8eea 0x224042869f0bfa) (w 0x18c1d085130a6e 0x267c3b584d504ee 0x1a3c3c787950f2e 0x1d7c2d584d30c4a))))))) (q (q (q (q (q (q (w 0x262c05586d70eea 0x1cf429f83dd07b2 0x25fc242401f86ca 0x7a403140858cd2) (w 0x1b2c24580850113 0x7c16e800b033a 0xd944c580ab09a6 0x189c2bd82dc8017)) (q (w 0x1f3c28a87d2803f 0x137c05780848183 0x1a8434f839f0016 0x1e3c4cf87970b56) (w 0x1e543b586d70e7a 0x262c00f80ab0daa 0x2161b2868f0f32 0x59c2fe84370015))) (q (q (w 0x9dc3ba8063010a 0x262c05586d5003e 0xd9434787990e7a 0x134c2d584cf0182) (w 0x2c33480fc8017 0x16ac060400b89aa 0x2cc1ca81a0803f 0x168c2e2855d02ca)) (q (w 0x135c1ee82850c3e 0x29fc0fa80e5040e 0x262c05586d505c6 0x172c1b280df0e7a) (w 0x103c2e685d10ba6 0x133c005801f0afa 0x7e2d584d309aa 0x9dc30f8bc900c5)))) (q (q (q (w 0x14540564085881e 0x136437540ab908a 0x158c59580850742 0x9dc15180630cd2) (w 0x7c3cc87a70156 0x173420785b10b56 0x2c2e585d30ba2 0x2e1b284d5099e)) (q (w 0x2c26984cf0345 0x19140c6400b89aa 0x3404549832d09ce 0x194c3108407081e) (w 0xe541e6855c803f 0x81c1b88097088a 0x1da042c87d01be 0x9dc031808508ea))) (q (q (w 0x21643e8371058e 0x4fc2d5844d124d 0x804148891300ee 0x9dc03180850c2a) (w 0x172c1a98ac4810b 0x13c1ff409787a6 0x444b8843063e 0x1e9c39e872b0ace)) (q (w 0x19c03b85770406 0x1a441cb88d70f9e 0x22bc33a835b06a6 0x24fc16040ab87a6) (w 0x103c131887d0c3e 0x22c072853d15a6 0xf5c1ec8001050a 0x1e9c39e898b171e))))) (q (q (q (q (w 0x235c3e785770406 0x1a4434e8481072e 0x22bc33a835b06a6 0x634580ab07a6) (w 0x210c132852b112d 0x21f445788d70f9e 0x244c2d880ab0016 0x135403340018002)) (q (w 0x296430d8d088157 0x21f40df80bb0f5e 0xd6430d8660815b 0xc940df80ad03f2) (w 0x15ba056c87d0caa 0x6409982670302 0x224443b808b0142 0x2a5c1ec89531862))) (q (q (w 0xe7439e898b0e56 0x16d426c84108033 0x1a443508ae508a6 0x643cc87a717be) (w 0x4e2050c669073a 0xc7c3d384cd0b42 0x2aea057c04d0966 0x54c1ac87af018a)) (q (w 0x8bc1eb83d9050a 0x225c057873d063e 0x1f3c46b80ad0142 0x19a434e803b1086) (w 0x133407a40af887e 0x2bc1c7820f008e 0x225c026831f0966 0x10fc46b87cf0142)))) (q (q (q (w 0x1a7401d8843015a 0x16e443e40af80ce 0x133c05740b386ca 0x130a060c43f0166) (w 0x243c33284931bd2 0x1bc40e83e70182 0x12040ef846d00f2 0x1a2c34e86bd037e)) (q (w 0x21f432a83d3087e 0x1854399813e8183 0x32073c0750cc2 0x267c10383d1088a) (w 0x1a3c2c4878f02a6 0x4ce21f80b30cd2 0x251410681770c3d 0x2d6425f80d1083e))) (q (q (w 0x1ebc207813f089a 0x12242c78c9f11b2 0x207409985cb14b2 0xe74073840f08da) (w 0x2cc05780c1112e 0x1a7435e81bf0902 0x19541e9843f0d16 0x21400040c190fa)) (q (w 0x10fc345869d0902 0x30423340d187a6 0x30621f80b3015e 0xb3421282390841) (w 0x542099c20701cf 0x37a40b280ff081a 0x187c09cc29b128a 0x172c26c869f0bf2)))))) (q (q (q (q (q (w 0x103c5ef86910a82 0x1ce409f899f12ba 0x19a414683dd0e6e 0x235c06085e11086) (w 0x2cc05781590102 0x39a040c207087e 0x20410082690546 0xe3c1cb88af040e)) (q (w 0x2bc2f0884301be 0x20644b843f0166 0x114c101852503e9 0x2b9434885b509b2) (w 0x267c38b895d0d42 0xf642c487370e72 0x235c3e781590102 0x2cc05785770cd2))) (q (q (w 0x7d2040c0c1087e 0x2b94292869109b2 0x1ce44cf871712ba 0x173c2ea86690e6e) (w 0x546207856281cf 0x5540e582851316 0x2bc06083d907ae 0x1f3c46b843f0166)) (q (w 0x1ce4073812482cf 0x2bc46b87cf02ce 0x496060843f0166 0x17e430f81090271) (w 0x4fc34f840f040e 0x1a442e5854309b2 0x1b444cf879517be 0x22bc25785250e2a)))) (q (q (q (w 0xe3c1cb83a10a26 0x17844218669024a 0x10fc05980af0182 0x4ca092c7cf11ae) (w 0x80400080df071e 0x20409282a304d2 0x178442180a1112e 0x10fc05980af0182)) (q (w 0xf5a099c7cf11ae 0x1e9c39e83d90332 0x1c5c4ae86910406 0x55429e41398cd2) (w 0x4e439c83d907ae 0x225c04081250266 0x3042f085770142 0x235c21f80b3015e))) (q (q (w 0x2a941f040818f9e 0x172c000826908e6 0x2f7c1428287040e 0x1e7c39e895d07ae) (w 0x225c0c985fb0f4e 0x19a41cf8209099e 0x2bc06085e11086 0x202000c43f0166)) (q (w 0x10fc05980af09aa 0x14b45e640018002 0x125433e84bf112e 0x79421480250f5e) (w 0x4fc2b8810d0832 0x1e3c679899f081e 0x244c2408c710b56 0x1a2c34e800100ee))))) (q (q (q (q (w 0x22ba012c3d3087e 0x9404280d1012e 0x244c03b800b0902 0x1a7421f868b0002) (w 0x96044800187a6 0xf4c13b81011b99 0x94400800100c6 0x1fc2a38230804b)) (q (w 0x16ac01240778cba 0x326416e40259226 0x94679408185c6 0x21610e817c804b) (w 0x133402380f51001 0x200204bc4b3099e 0x2be00080630ef2 0x13404b831f0135))) (q (q (w 0x25e0008063015e 0x18a04dc00101f9 0x12cc5e140af8276 0x2ce012800100c6) (w 0x18c0598dcd04ed 0xdcc10340b38002 0x3462d780b28183 0x210a086c239040d)) (q (w 0x96a04bc09701a2 0x186403b41258836 0x207203bc29b055e 0x260201ccd530072) (w 0x263406888430382 0x20046e68207004a 0x1c2a099c09b09aa 0xe3c05b80390cb2)))) (q (q (q (w 0xe632e887715a2 0x257439b8c2104dd 0x1eba09cc72312ae 0x75c10687470086) (w 0x8ac00940398072 0x10c07587af0cb2 0xe420d820d0416 0x1dc32e8683112e)) (q (w 0xe423680248073 0x200400b898d0272 0x235c3e784d51b9a 0x26c059800100c6) (w 0x34442183d31a7a 0x4cc04b8897122e 0x9443e8207002a 0x84427c87ae8073))) (q (q (w 0x80415183430472 0x34442181330072 0x81c012800100c6 0x210c19285548003) (w 0x9405985af007e 0x4060809b0002 0x135405688008003 0x2cc2d78843004a)) (q (w 0x33fa012c2d90136 0x159c1998799046a 0xe4415f81c910be 0x1c5c05140398cde) (w 0xe439b87390b6e 0x245c26a82650272 0x9443e8d3b002a 0x22bc2d782bf0722))))))))) (q (q (q (q (q (q (q (q (w 0x26c04b88970002 0xf4c3e788d70166 0xbdc13381568003 0x11f46ed40259332) (w 0x48c03f8461020e 0x1de4d580591b42 0x21fa04bc4d10001 0xe4417b409b8996)) (q (w 0x16403b812c8147 0x1394042878d1356 0x8e400b80631476 0x8e415540778686) (w 0x263426686da810b 0x9ec50480850f1a 0x81c1e9834300ee 0x1de00084d31016))) (q (q (w 0xcc01a8ad10f79 0x194c22084e68067 0x14342a58412806b 0x2b616a8116810b) (w 0x62a016c62f0059 0x164095813d0e1e 0x2b43c684db05b2 0xd0c1b28355175e)) (q (w 0x81c1b183d3177e 0xd141a080848167 0xd0c056878d005a 0x21405880b2810b) (w 0x16426d812b027a 0xd545d780ad0f1a 0xf4c5df834306ca 0xc0a042c363040e)))) (q (q (q (w 0x1e3402c870f05b2 0x81c1aa8343015a 0x126404288dd044a 0xf4c5df8365175e) (w 0x230c6ea40b386c6 0x3fc53083490246 0x894059807900de 0x164016808511ba)) (q (w 0x2ebc24c80ad0f1a 0x2efc1a1836506aa 0xb6103836307a6 0x3fc3c680590605) (w 0x112c1128187094a 0xd0c1aa82d90882 0xb400b836506c6 0x1be1e98bbf040e))) (q (q (w 0x3fc02e824b00fd 0x23c213812f172e 0x1dc10c4079802e 0xd5416c80791a56) (w 0x2efc103836506c6 0x1de037802d07a6 0x2740838459172d 0x109c0b582a10246)) (q (w 0x2c2024c0570092 0x1e3403f8059043a 0x1e61a1810301fe 0x4bc69580970431) (w 0x1bc03b804900f2 0xf4c5df802d002e 0x81c1b2836306aa 0xe241034017802a))))) (q (q (q (q (w 0x1cf42b1402d86ee 0x2482024c01707b2 0xdfc0b2406f8a2a 0x2b43b3805909b6) (w 0x1de45a82390686 0x134c00082990059 0x262c0728ad2805b 0xe5c20785630092)) (q (w 0xa8c03b8063002e 0xb449785e11092 0x81c2698001071a 0x16ac037402d89aa) (w 0x134c0008049899e 0xb426a831b0016 0x130a016c4d504ee 0x1be33280d5081a))) (q (q (w 0xf740ac85130d8d 0x251411f40778fb6 0x19a403784d90b96 0x12342a08a791656) (w 0x18c6638849081e 0x133c0f4802b123a 0x1ce44cf895d0057 0x134c00080170e6e)) (q (w 0xc6c49788e3005a 0x267c3ca802a80df 0x1dc29287150da2 0x134c000801700de) (w 0x24bc47187db005a 0x39c53c402b8636 0x1ce44ae81e900c6 0xb400b802b1822)))) (q (q (q (w 0xc6c49788e30fb6 0x7a40a880628057 0x24bc00b873d00df 0x1de01582850636) (w 0x5540e5898b00dd 0x1f6c00b807707b2 0xa1418d892f11c6 0xb40158287051a)) (q (w 0x1a7c2fc822680df 0x29e459584d90b96 0x1b444cf87950a82 0x144c33485250e2a) (w 0x238c3ed84d3002e 0xa34142831b125e 0x1b1c037802d0056 0xc6c024402b89aa))) (q (q (w 0x4015800b09aa 0x135400f400b89a6 0x2e00584d30002 0x1772015c51f040d) (w 0x85c103402d9972 0x1be00088c48093 0x203bca090001 0x19544f9407984f6)) (q (w 0x23e5db8120810b 0x160a056c5711409 0x195c51f40b38ad6 0x35600b8c3081a3) (w 0x60a072c1ab0075 0xb4c2ad40e780ea 0x45e2d7839a81d7 0x1b7a090c3250b49)))))) (q (q (q (q (q (w 0x1f5401d412d802e 0x4be33486a08077 0x47200dc5b10035 0xafc051411d8ad6) (w 0x4ce00b82468147 0xd5a09dc3a917b9 0x13ec0ec413d8ca6 0x5461c98aa2827f)) (q (w 0x170a022c3690089 0x1a0c031405f80be 0x55e32f806282ab 0x18a0acc65d00c5) (w 0x1a0403141658cfe 0x5de2cf806282cf 0x18a0bec3bf00c5 0x182403141818c02))) (q (q (w 0x62e35380628307 0x18a0c6c54500c5 0xf0c0314193878a 0x18e1e080628333) (w 0xf20d0c69d0a99 0x1a7422f403d8d3a 0x6ae34e84808347 0x81a081c103040d)) (q (w 0x3fc10341138226 0x46608c820681ff 0x81a08ac115040d 0x14741034107820e) (w 0x17602e82068377 0x81a0b5c16b040d 0x164103417182e2 0x47e08f820680b3)))) (q (q (q (w 0x81a02bc057040d 0x584103416382c6 0x7061ca820682c3 0x81a093c127040d) (w 0x48c103412b8256 0x65631f81948247 0x49a0e1c0570139 0x40c0c341c9820e)) (q (w 0x5360a681a2830f 0x41c1a841a3898a 0x72e086822101d6 0x274a0eec66b0951) (w 0x7c0a141df8106 0x43c16c85b11196 0x2bc1d6410f802a 0x8840ca81ca8287))) (q (q (w 0xa7c0a68510832b 0x4408586ee829b 0x59419681748217 0x5960bb863f02ce) (w 0x4c00883f70775 0x59e21d86570012 0x57644e815d1195 0x4c00883f30845)) (q (w 0x462ec89b5065a 0x2d9446385ab0df1 0x103c008807901ee 0x118c0ec806f0996) (w 0x20e2008c0fd0b5a 0x17cc2eb410f821e 0x79602783250e8a 0x49a008c66b0021))))) (q (q (q (q (w 0x133c49041e98206 0x7960f285151016 0x135449083c71015 0x16c442681e5099a) (w 0x79649780790b56 0x7b6024866b0261 0x342028c0511089 0x1e426680510056)) (q (w 0x339441a40518636 0x14403c86570886 0xc6c0f280ab093a 0x6b4178405183ca) (w 0x1e743a9808681a3 0x342043c65713b2 0x47c25540d18592 0x1d14043899303eb))) (q (q (w 0xf4c26a82a7064a 0x14418d80790cae 0x28fc48e405183ca 0xac3278306810f) (w 0x7962d888368057 0x53420c85710ac1 0x16ac2d884cd108a 0xae03c83d30056)) (q (w 0xac101c4cd05a1 0xc6c05580790932 0x24b409688a08057 0x12dc006861b02a6) (w 0x44005880b0a5a 0x29bc04582548023 0x21ec1eb877312ea 0x5c39e898b0e06)))) (q (q (q (w 0x2ae15c8675072e 0x15ec1428b7705b9 0x442fc862b0c3e 0x1e9c6d386a1096a) (w 0x2484266840f0156 0x16ac426804f0202 0xe5c33a82b90b62 0x202c00b87e307a6)) (q (w 0x206a096c8870016 0x22841de82cd0ad6 0x187c5f28109128a 0x1a8c2fc84b70022) (w 0x426005880b0d42 0x24b410689051141 0x25d416e82a3032e 0x255c38b81090c4a))) (q (q (w 0x202c00b87370e72 0x2d7435241098016 0xbe409d84b700da 0x14b425c406d81b2) (w 0x19ac077800d016e 0x19c403687290e9e 0x187a036c2b70c46 0x1a8435185f90022)) (q (w 0x22c49688a100da 0xf641eb8153050a 0x103c07a84170212 0x22e400b87e3099a) (w 0x404490804f025a 0x16ac1e9800b1016 0x4644385b1109a 0xe7445082cd13b5))))))) (q (q (q (q (q (q (w 0x127c1d8406d871e 0x228415b80d910ee 0xf5c142808b125a 0x1cf44c5872b07b2) (w 0x248403680110f4e 0x16ac426804f0202 0x5c3f183d30b62 0x22e4443800b1016)) (q (w 0x144015892f025a 0x195c538401180f2 0x1462f185ba8057 0x8ea036c21d0695) (w 0xb4c3c1408b8016 0x20c09540d985aa 0x23841c183450012 0x6e4151826104ae))) (q (q (w 0x2602c86490c6a 0xb2c16488e501ad 0xf4c269806f0116 0xd7206bc64901be) (w 0x2cc4454109805a 0x2ac45388370032 0x33c0774019802e 0x3420f84490342)) (q (w 0x112c33581dd19fa 0x1be426685d7081e 0x1bdc42481f1022e 0x15ac059865b0b3a) (w 0x1f6c47180a1113a 0x1e424c80170b46 0x19ac14040cf8022 0x640f287a71b4e)))) (q (q (q (w 0x6c0f885350bae 0x662b580b30dee 0xcbc1c182a30c3d 0x103c027868907f6) (w 0x99429a88368167 0x2cc41d88350036 0x662d1840f0032 0x168c26680b30f62)) (q (w 0x33c2d8801100f2 0x1f4c0d580188257 0x2c153868b0df2 0xa9c06785b10256) (w 0x6603c80110016 0x233c26780b3054d 0x1be446384cd0636 0x232c2d185b11072))) (q (q (w 0x15c03f40198032 0x43407f834c8167 0x1d9c1128590819f 0x43408381031ab6) (w 0x4b632b84428257 0x4c425685af0a2d 0x244c48e8657026a 0x212402484d1099a)) (q (w 0x4ee0ad880717fe 0x56e497801102dd 0x1b60aa806300d9 0x33e0aa8199019d) (w 0x3dc0d0c23d0001 0x12422141b987a6 0x6e20f2c1b90cae 0x79440384d503da))))) (q (q (q (q (w 0x61c0ef850683cb 0x29409d83d8840f 0x81c45a835b0722 0x56c47182cb0ae6) (w 0x4d40f2889d0cae 0x1d9a052c1b90092 0x4d4052813b9802 0x6e432b8049094e)) (q (w 0x13c43cc8ac4814b 0x1f6c33785af0aae 0xc209ac89d11c6 0x47c19b4031836e) (w 0xc940de82e90242 0x201c16482cb0ece 0x15b4090415b81ae 0xb24165876709a2))) (q (q (w 0x56c00080d7100e 0x4840ae88488243 0x48605283d3058a 0x5ac03f81930239) (w 0x24c6648136823b 0x2bc32d811d0632 0x41418c812101ba 0x212405283d302ba)) (q (w 0x177c24e84428127 0x3322082c2d9125e 0x47603d8cfd023e 0x73c0c4818f01c9) (w 0x1dc0a0811d0f26 0xd9c18c80df0242 0xf4c424815d020a 0x55c0494105814a)))) (q (q (q (w 0x2941e9815d020a 0x13442cc40939092 0x60008093064a 0x6b426681731239) (w 0x195c4c982ef0ae6 0x48404983250002 0x133c33580868003 0xc2432b880709aa)) (q (w 0x13540ff80018002 0x16602c8766810f 0x24e0dd805d01f5 0x4052c3ab1195) (w 0x3c3168b9a820b 0xc8c16280c91986 0xc8c03d82fe801f 0x44658087100e))) (q (q (w 0x7cc2d78300823b 0x474323863d0592 0x7641f28619001e 0xab414e88151092) (w 0x21c40380011196 0xc8c0b683ea801f 0x201c00088cb001e 0x44658bcf010e)) (q (w 0x24740798bfe801f 0x232c0438807099a 0x44425540f38002 0x49c48981470cae) (w 0x2f3c00784f5027e 0x201c00088cb02da 0x16bc4934111810e 0x4bc296891d0bf2)))))) (q (q (q (q (q (w 0x1e3c4cf8ae50a5e 0xcc41b081111656 0x3c1c781050cd2 0xbfa007c0f31092) (w 0xc8c00788b50056 0x232c5e78087100e 0x2b448e400f8002 0x1d9c42484cd0b5e)) (q (w 0xba4007808f0362 0x21c4038323179e 0x76407980011196 0x232a007c0011196) (w 0x3c49780010d6e 0x3e26a88068003 0x1cca043c2d30395 0x80a047c5bf0b7a))) (q (q (w 0xc6c04b84990d16 0x162079c6b71196 0x43409380fb0206 0x41609a826480b3) (w 0x7fc1e980f70d8d 0x47618f8b3e8223 0x107c1fa80c501dd 0x39401d8cfd03de)) (q (w 0x227408e884901ba 0x77451786c70142 0x15b408884990cd6 0x7fc0058017100e) (w 0x3cc49788e30fb6 0x134401dc0011106 0x29ec44e40c59226 0x220c47187db040a)))) (q (q (q (w 0x396079892f0002 0x44c45f89a904ad 0x1b41a482d5022a 0x4460aa8491043a) (w 0x4761bf84690ecd 0x5fa090c16d001d 0x3ac12e812b00ae 0x356c34282250706)) (q (w 0x722075c1910a36 0x146c04980eb0106 0x742062c0c51196 0x41c0818113023a) (w 0x58c03f821d0692 0x3141f183e902e2 0x316465851b0002 0x201c48e831d01c9))) (q (q (w 0x81444e84d5099a 0x444188e30fb6 0x1382072c0f3125e 0xe8c19a85510e5e) (w 0x3ae1af82b90cd2 0xecc1f5831d001d 0x15c07c80eb113a 0x220c28d80fb024e)) (q (w 0x39427a81910002 0x232c05280c5116a 0x484079892f0076 0x4ea02bc8cb0076) (w 0x10d2062c48d018e 0x46405840e582fa 0x11ec1a4876701fe 0x2c66ad8225021a))))) (q (q (q (q (w 0x66403180b304b9 0xca415180b10706 0x356c072822507a6 0x21c02c80830126) (w 0x401d809702aa 0x3c2058c10d00ae 0x172448e8631018a 0x2c40c08383099a)) (q (w 0x24c0418d5b044a 0x201c01d809700b2 0x444180570016 0x1660aa8087021a) (w 0x1fc03182970221 0x43402c816b02c2 0x25c441800b100e 0x16602b80010076))) (q (q (w 0x374132804d1139 0x133448e86f90b5e 0x238c3ed80831ab6 0x25c441800b100e) (w 0x22d402b80010076 0x18e079892f00b2 0x238c3ed81051139 0x220c00b80f3125e)) (q (w 0x6ec03140938002 0x18e02b803b012e 0x3345558c0b0951 0x18c266891d091a) (w 0xec04b84990126 0x220c02b800b100e 0x2c602c88b50002 0x371a062c4cd0075)))) (q (q (q (w 0x7c2072c91d066e 0xcdc42483130b5e 0x55c03180e9063e 0x16445a80930326) (w 0x1fc01d80970932 0x201c058816b02c2 0x444180570016 0x2c406280e48163)) (q (w 0x16445a809300c6 0x201c01d80970932 0x444180570016 0x18e00b80a080b3) (w 0x123455581171091 0x2274266891d009a 0x16403b84d100c6 0x3cc49788e30fb6))) (q (q (w 0x2c40380170076 0x15e000888300ae 0x3f201bc0371195 0xebc14f405985fe) (w 0x13342d78003123a 0x24bc114871512ae 0xe000888301e6 0x1cec3ca8c2104d5)) (q (w 0x8340cb8aa70da2 0x32c44889450732 0xadc5a080ef016e 0x22d2049c3690272) (w 0x1e6439e803919b6 0x47c08a8695065a 0xda43ed84f50376 0x220c079892f00ae)))))))) (q (q (q (q (q (q (w 0x40c4df40398002 0x7840518767116a 0x187c2e0828303ae 0xcdc67e841d129e) (w 0x257408d40a38952 0x1542ac85970ec6 0xe42e5861f08ee 0x28c27a811f022a)) (q (w 0x2694296818d0316 0x5641b481390986 0x60c4a28153091a 0x24c0b0816b00fe) (w 0x24740008883009e 0x3cc49787db099a 0x15c1d588cb11c6 0x2dc0748b2e8073))) (q (q (w 0x24c0b089450072 0x1334424891d009e 0x232c363815d0272 0x238c3ed80590756) (w 0x3cc497805706d2 0x4441889d056e 0x201c00580368073 0x201c26a80011106)) (q (w 0x7640ae40378072 0x126403140399092 0x238c3ed88cb01ee 0x444180f3125e) (w 0x15c01c805582f2 0x7fa01cc037113a 0x220c01c88070016 0xc48940398002)))) (q (q (q (w 0x212458c890d09f6 0xadc079892f06d2 0xe402a80011106 0x3c02b889d006e) (w 0x134436340038072 0x1334442891c806f 0xe600588070b5e 0x220c42486c70006)) (q (w 0x29401b89130002 0x2c0548806806f 0x444188cb00ab 0x16601b86c70006) (w 0x164031c22d001d 0xde00186c7006e 0x37420782810041 0x19ac40388b50ada))) (q (q (w 0x232c07b800b1b06 0x24bc02b836911c6 0xc000888301e6 0x860ec8849006e) (w 0x220c465803901ed 0x212401b80030002 0x33445640378042 0xc0b6831d01e2)) (q (w 0x840078021006e 0x402a8882801f 0x601d800f0006 0xec00080631195) (w 0x3ea000c003001e 0xe067806d0166 0x3e6a681c300fd 0x2cfa010c3a702cd))))) (q (q (q (q (w 0xde0fd856d1376 0x1fa01cc1d70585 0xee08680cf00da 0x15ca02ac2650fe9) (w 0x25c18b40578cae 0x18e268806e80b3 0xc5c07e406d81fa 0x28e2d880008127)) (q (w 0x272049c1a10125 0xea04ec07f1a9a 0x2a1c13e403b82d6 0x2bc20c8733015a) (w 0x426688450b56 0x1b405187ed01fa 0xec00140a58112 0xee05787328007))) (q (q (w 0x16ac054c101118d 0x28ac4d440ad899a 0x2b605687f68163 0x2ce0688c6d05e1) (w 0x3f400080890159 0xcdc00140ad814a 0xf5401240b7821a 0xc00480d8804b)) (q (w 0x832001c871021a 0xb0c0eb814301c6 0x5dc0578915013e 0x27e1e388da8013) (w 0x6a40ce8009016a 0x254c06a84cd032e 0x1e644ab898b0066 0xbd400b84990f1e)))) (q (q (q (w 0x4cc1fd8d768013 0x28bc01d88b0818b 0x2de27a84cd016e 0xa8c0048ac50d2a) (w 0x1341e440cd802e 0x33606680cf899a 0x14643ae80250a71 0x27c27880b709de)) (q (w 0x1cec0198bf1099a 0x1c7436889570eca 0x2406a8c210e2a 0x5c24c82f5056e) (w 0x187c23b85d10b9a 0xa8c05780cd0b96 0x16ac066857d019e 0x20c29a8b668013))) (q (q (w 0x99400188710376 0x243dc81db10ea 0xe2d581fb02be 0x13344018a2f0075) (w 0x2600b869509ea 0x67410580390169 0x254c06a81970352 0x1e3c3cc89571316)) (q (w 0x6342884025802e 0x133423c88030aba 0x9400485cb0c3e 0x99419587f50a6a) (w 0x126415181fb05ea 0xb643d487f9015e 0x7ac2d389408013 0x2bc00487f3004b)))))) (q (q (q (q (w 0x1fca004c0030b56 0x7ec018823300aa 0x1fc2018c7a90ff2 0x25c00180310012) (w 0x2b405280fd0002 0x260d080ac8007 0x16ac40583c71be5 0x3f400080030012)) (q (w 0x1fa001c089014a 0x61a004c16b02c2 0x5bc001403185aa 0xe60fa87448007) (w 0xee1c8866f0b11 0x1ea02ac0730399 0x30042558ac1023e 0x133405440738e8a))) (q (q (w 0xadc0628b8480ff 0x22606785d3034e 0x2242d581011be5 0x1ea044c09700aa) (w 0x164c01d811f0f86 0x13c3a28c0102a6 0x195c1b385d305ea 0xc94268806f1326)) (q (w 0x3f400180ad0112 0x264c03980a50002 0xc94268806f0cae 0x3f400180ad0112) (w 0x2201dc0a50002 0x13c08487450be6 0x22401d806d064a 0x2b405280030002)))) (q (w 0x1e8c29d400981fa 0x1cec3ca84fd09ee 0x1fe43d486d1170a 0x2fc00582f3056e) (w 0x9605780248077 0x1b63f9800b10dd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867876),(1,125357211500588),(2,73753145997634154232348774),(4,1135032463309086846),(5,4362510361),(6,999920077515260000),(7,62870636657588969544032300),(8,125352849408065),(9,128657491853475),(10,253),(11,4362575925),(12,8670996640920169660469),(13,756660269178429485),(14,1387146622408237061),(15,15369674848),(16,1053963823135236192),(18,6752269522886061768801),(21,959370087273791669),(22,125908376952985),(23,106115154387046),(24,1058449279075639340),(25,170436516552711),(26,125909249728717),(27,815244451555049536),(28,73752334255327617670783129),(29,3894668348259056744588064999268397),(30,1076488965479981159),(31,14228324449),(32,117661972824128),(34,126035128763685774618370054),(35,14362927207),(36,12685058092),(37,13154590865),(38,100616656592982),(40,1031442523510480998),(41,432392297834258477),(42,623979814880762219739010727981),(43,117112082702432),(44,1135023667216187489),(45,8634058123371465941032),(46,13758472236),(47,4949474969399534143742009458098200),(48,918813498284212269),(49,14228652129),(50,1135009365041324077),(51,83571407069208),(52,9298154425228381814848),(53,8375790200495231377510),(54,819754098429009974),(55,14228652116),(56,138546787385408),(58,15369789542),(59,116556755902524),(60,125358553686081),(62,1031430428882575404),(63,7084310916760978858048),(64,6247190151800804306102736048406532),(65,14832853205),(66,1031424932129742981),(67,137451504164908),(69,12080128025),(70,8449577160294441730144),(71,130307900235878),(72,8707921628427396628576),(73,1135023667216187518),(74,124830667691178069007491127),(75,14227873857),(76,6752269523437428449382),(77,117659824463924),(78,62870636657588969544032396),(80,2576175530063460963801932843360262),(81,1867817),(82,125357211844734),(83,129757741752422),(85,1072094461142447151843197124614),(86,125357211500608),(87,16040050790),(88,59546385810566066193186952),(89,604172774547398092518243467328),(92,125909316288644),(93,1031423831812808851),(94,8449437547608159698984),(96,12685107381),(97,959369535638675603),(105,103915996905512),(107,12013019161),(108,842272098378350644),(109,108863329386632),(112,16980599013),(115,1099004215307575398),(122,108862993801312),(125,120958896832652),(126,1032288),(129,12550627475),(133,8633995058687260172435),(134,12685107244),(135,864783494277496885),(145,103364831690892),(146,584362711161498060632718368812),(147,120958896832666),(148,563000534916046884),(150,959370087005331609),(152,990909028627816492),(158,9224480052670942191829),(162,106115086327859),(165,9076626847213796245663),(166,8043748807163761180769),(168,5111642635341589505936046535647276),(175,99517144965164),(177,12953329823),(178,1130534362044940390),(180,88521357598816),(182,12953329817),(183,2072702),(184,12953329809),(186,1108016365385072742),(187,16576921702),(188,12953395353),(189,74357940935341590908985527),(194,63477006094381798199058578649008005175),(202,6899884015571516547116),(205,8375637053915691892838),(207,314474552637015223978544291893),(209,609133904986599416346117660769),(210,761199607497867400),(213,138551351042145),(217,125905155678252),(224,14832738400),(226,125906229436460),(227,125905155432492),(228,990912327162749088),(230,9298023804345707298861),(231,8412471993069535789101),(233,8412526036265064235053),(234,11363577188362316185625),(236,1581152),(237,6641589058989466239028),(238,14295793760),(239,16376357077),(243,98966247743540),(244,990895284665188499),(246,117110135849004),(251,819752450236145767),(252,8449424030210529992807),(254,128657692524640),(256,15906676780),(265,828755251175825452),(271,16577634500),(272,102815814148140),(273,8671001142324062609452),(278,106115154387097),(279,1031424931324518553),(288,1031442524450005094),(289,1071982617677865062),(290,97318255829036),(295,53198639584143957704482860),(296,103915728248876),(297,135802304004277),(300,8707709976289287110700),(303,8707709972990349377580),(306,309504959495711182305943158790),(308,125905424130092),(310,761200156850913382),(312,6789194545578533494828),(325,125906699329699),(327,7121267455305999761459),(330,124259243704422),(337,11879653420),(338,138548666663009),(339,105563317854232),(352,125909249466412),(363,1099007517063938092),(371,1099004216314462310),(372,103366442524836),(381,8117553795110544859232),(395,1135012670488715328),(397,2072672),(406,128657491853511),(407,4686036000205548462125),(411,14765695155),(420,855787295844155546),(428,8449437544858776707205),(444,125908377051238),(448,15906480172),(466,105564391383104),(467,121510330736736),(469,1581182),(476,12080840756),(484,12214607926),(485,6494015111902113087532),(493,70730204146705235390537773),(502,1603406818917769252),(505,108312768168068),(514,1031427680909017221),(519,1712224),(524,14430036070),(541,121510733455456),(545,1098981675453816985),(552,869296443176157224),(560,11879563308),(562,100616656592998),(565,959382732328476774),(570,1031427680909017132),(578,124524045456307010006327346),(579,986391685037711405),(590,16980091061),(592,1135012663307706413),(596,14765695172),(606,1031448573777354885),(639,125907236102188),(647,1135012671696379949),(648,122060220833894),(650,118211795009632),(653,12953559084),(656,75564874330933330237825068),(659,125908376404012),(660,125906228920364),(665,117112149655684),(666,129205166456876),(687,8707800060926620917862),(689,130571663156617975836426300),(690,125908376911974),(692,288260065650212871),(693,16577388646),(694,10805780576),(696,16577650790),(711,129757741613220),(716,101166412406880),(726,14832853088),(731,3383611),(739,8449401515512002011272),(747,95668317397088),(757,106114214789273),(760,824251651548455014),(767,118211594076262),(770,125908511146086),(774,134701919838310),(816,1099008066819752038),(821,14832803936),(825,1031448574113259684),(836,13154451552),(858,8449577152048104521824),(872,3449141),(886,9297974257601974780028),(888,92919471218838),(899,8449577159745693040742),(921,130857052069990),(928,117660227215418),(939,756693807639068712),(949,3449189),(955,125356406538292),(962,864780198695960640),(966,1134996176338190460),(969,1098978926540390553),(974,959370087072440467),(1028,6789226070776260657254),(1038,1053962173800874068),(1069,986391133604241540),(1090,968391030155190374),(1115,74357276726433804014887014),(1129,16846069956),(1158,38388006873147058308923428),(1182,9003042553245571104865),(1184,14362542177),(1186,11879653534),(1191,128657491927237),(1195,3383607),(1213,11363464594523139973161),(1221,3547445),(1224,38388006913682203868504096),(1225,959382731456159913),(1231,3383679),(1233,828755251108757640),(1236,108312969625746),(1241,75566866754954021261688934),(1252,97318120980524),(1255,15369674916),(1257,134155184333013),(1281,14020097521898190503981),(1303,15235514581),(1311,134155184300245),(1324,129757741490339),(1336,1098981675722277045),(1340,1711437685778645052),(1353,134156191047876),(1357,119859250946199),(1363,11363757329598632009764),(1381,968371786755522707),(1389,869298094323605668),(1394,1720444885033271358),(1408,968361891486441608),(1428,92369178107928),(1439,101166412464281),(1440,93697986771819783837376562),(1441,16846127317),(1458,1053962173263904832),(1459,1053962173263806516),(1486,1031423831544315944),(1495,138552693424252),(1511,12953559221),(1525,1062970472097415308),(1530,1031430430157873321),(1533,6863004039872313966650),(1534,1391679361644118066),(1542,828762947488784531),(1547,125908847091925),(1550,134154714497117),(1578,6789226065828525580424),(1581,828762947018973320),(1583,9002880406064584663187),(1592,14020097521898190544941),(1628,15369789653),(1629,15839568085),(1634,130307497607292),(1657,125358554021972),(1661,7084410011900531949695),(1666,6715430087282637553718),(1691,15369691349),(1702,95668116070537),(1723,14295793757),(1728,1135009372758876221),(1729,4685765761137155350569),(1736,9297969753445880012840),(1751,7822234731705210650708),(1760,14363033697),(1762,105564391399488),(1765,116559507677268),(1766,117661972045908),(1785,138552827412577),(1787,73751559392992931215515712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xec03685ab0049 0x1ccc03584ac804b 0x2bc4a08657091a 0xa94012803f0b56) (w 0x3f400080ad0012 0xe0b78003014a 0x78c167814b1345 0x9616483f28013)) (q (w 0x2001c3ab0005 0x13a454d403b8b56 0x9c07680fb0246 0xba416481cf0046) (w 0x2f3c0b682ed14e2 0x13b409340238646 0x32404c40278106 0x13c00481d31012))) (q (q (w 0x2618f856b0be2 0xc008807f1071 0x1adc2f5884c80d7 0x1ae01d806b02da) (w 0x44035831b00e1 0x1354153406b8006 0xa92039c00300db 0x1ae03580730d6e)) (q (w 0xc6c001801100e1 0x1442035c06b00e3 0x1aa013c14d004e 0x1343d8406b8146) (w 0x7426683c90102 0x262c553832f09a2 0x69c3b583ed0f32 0x280c3ca84d50ba6)))) (q (q (q (w 0x1ce001800106d2 0x1ee00184d5054e 0x1cc3f6802f0fe5 0x262c55385ab00f6) (w 0x280c26a81a70f32 0xc035800106d2 0x128c0ee806e805f 0x69c19782e307f6)) (q (w 0xc50187991316 0x202039c00106d2 0xcbc171801d0946 0x1dac1f687991316) (w 0xda40018a030f2a 0x15a400085d3034e 0x2a9c06f807307a6 0xda450187991316))) (q (q (w 0x400185b1034e 0x1bc1fd81dc803b 0x69c15381d5065e 0xc50187991316) (w 0x740ec800106d2 0x403585b1005e 0x221c35b8872803b 0xbe00e80030022)) (q (w 0x13341dc804d0eed 0x2cfa035c68b039a 0x16c40b6883308a2 0x74017806b0002) (w 0x1ac26a87f080d7 0x7640e6406b803a 0x42d587770012 0xbc00e83b90d16))))) (q (q (q (q (w 0x37dc1d2400980d6 0x233c1538651093a 0xc00880010012 0x7606380f08023) (w 0x133442689210dda 0x2f3c19182e902da 0x4400086b70b62 0x1adc405402f8012)) (q (w 0x4626a8011005e 0xc944c986570071 0xe62d880d2805f 0x401c802f00d9) (w 0x254682402f8006 0xba43c7819b17f6 0x31c4015879d04a6 0xc0008df7064a))) (q (q (w 0x2b92015c12d0cae 0x267c4c8839d0aa6 0x31c42d8878f106a 0x4096802b062e) (w 0xbc01d868b0006 0x24001806f00da 0x243a008c4d10022 0x36bc0b684cd003a)) (q (w 0x2f3c56d83211002 0x1e744d484ac803b 0x6b400e86571326 0x765e7832115b6) (w 0x24268801119e6 0x195c0118b288057 0x1344000801d0056 0x4626a80090022)))) (q (q (q (w 0x1fb406984431069 0xc940088598803b 0x6c41c40238012 0xa9c011801b8b62) (w 0x76400080110006 0x6a011c4d30022 0x19ac02b84a908d6 0x8c03780090002)) (q (w 0x440ec803b0022 0x460d184be8013 0x1344421817900dd 0x8e26788c68037) (w 0xa9a015c03b0a29 0xac01181ed0116 0xc0ec8009054e 0x316c05886888047))) (q (q (w 0xa8c18f804f0426 0x1482015c0230012 0x33ec04e88a510b6 0x183408581850bae) (w 0x10ec4e983371686 0x16dc4cf83f316ca 0x12141e5846b0032 0x21cc15b81510076)) (q (w 0xa8c18d8001111a 0x103c004815f0006 0x13c34484090802 0x33ec290809c805f) (w 0x1a1c42d860d0bae 0x30c5b3843b13a6 0x994438853501b2 0x103c0ed88750f72)))))) (q (q (q (q (q (w 0x16ac1e583f30802 0x764015802f02be 0xa8c00080710006 0x13c34484090012) (w 0x175c007402b8046 0x274c19b860d0216 0xac00c832d0876 0x10242d583cb07e6)) (q (w 0x13c07a86890802 0xa8c0ec8023081e 0x3e00480030002 0x20e400581ed1065) (w 0x3c00487ed03b2 0x3c0ec88388047 0x2ac1cb85628057 0x16a017c0010006))) (q (q (w 0x253a01cc43b074e 0x7742b6810d0392 0x1ec4004802f106e 0x3644011840f00e2) (w 0x16ac00c80390636 0xf4c00788330002 0x20da017c02b0006 0x67c12882450692)) (q (w 0x14b40a7814917d6 0x344a7805b0c36 0xbc230816905f6 0x36442d580190072) (w 0x2400180011066 0x8c20780710636 0x66007802b07a6 0x8441b85ab0a69)))) (q (q (q (w 0x195c00e813104ca 0x37c015801901a6 0x3c41d87b10046 0x28c004800100e2) (w 0x6626982a6801f 0x3c03c883902be 0x7600181d90012 0x2724127856d0031)) (q (w 0x76443988390012 0x1c400e800f00f2 0x600085b10006 0x3c00ec1d900dd) (w 0x3e26880018002 0xa00dc01b0001 0x5b428d8001004e 0x5e442240218012))) (q (q (w 0x4266801b0042 0x9b414a401b8146 0x58c0b88083145e 0x40018027029a) (w 0x3c40080090a36 0x1fb400084cd1006 0x2601d80a30036 0x2600484d50001)) (q (w 0x2400181ab0001 0x20c60b4001802a 0x2fd2001c001029a 0x2004c001179e) (w 0xde4000400f8a52 0x133400189208037 0x2011c1d90043 0xc43f40278a4e))))) (q (q (q (q (w 0x7c000402b899a 0xae1d5802b005f 0x6c01581cd004d 0x194c247817a8057) (w 0x90443f40398002 0x400f8001099a 0x29c549813c803f 0xee0008653080e)) (q (w 0x7e015801f0771 0x2015c6530001 0x100c0004057880e 0x1ae32a800080b7) (w 0x2038c1bf0001 0xb0400040738402 0x1ee49e800080f3 0x203fc58f0001))) (q (q (w 0x102c00040818bce 0x2260da80008107 0x2045c1af0001 0x12f400040958b16) (w 0x2765fa80008133 0x204fc2230001 0x32ec00040a3998a 0x2a652c8000814b)) (q (w 0x2055cb9d0001 0xb5c00040ad89fe 0x2d630280008163 0x205bc9cf0001) (w 0x159400040bf8e0e 0x31633080008187 0x203ac0750001 0x10140004085810a)))) (q (q (q (w 0x33654980008193 0x2067c3590001 0x1400040d18d6a 0x2ee05d8000800b) (w 0x206ac6730001 0x90c000408d811a 0x37e0fc800081bb 0x2070c0e10001)) (q (w 0x29c000405f80be 0x38e1738000814f 0x2072c22f0001 0x4f400040e781ce) (w 0x3ae0d9800081d3 0x2076c1c50001 0x32e400040f188ea 0x1f603e800081e7))) (q (q (w 0x207bc2690001 0x171c00040f9838e 0x3fe69b800081f7 0x2016c02d0001) (w 0xa2c00040bd817a 0x41612080008203 0x201ac0350001 0x2e4000405180a2)) (q (w 0x7e00d801e8003 0x1e5453c85cb014d 0x51416e80b98da2 0x7c061819706d2) (w 0x28fc03d4107804e 0x1ee015890d09ea 0x30c0cb80b9154d 0x253a05cc02706d2))))))) (q (q (q (q (q (q (w 0x2c601580950162 0x43a011c1070045 0xa9c00580c301ee 0x24342998c1c820f) (w 0x26406181970116 0xadc08384a1021e 0xa9c005888d119e 0x7c01180750056)) (q (w 0x2c401581de8017 0x5c03d409980ea 0x3ac07c83170a66 0xadc04c819701ee) (w 0x284463407b803e 0x13d44ab8a3f0066 0x65c553890d0e2a 0x133403d84a10186))) (q (q (w 0x8c0158499056e 0x8e01783c9003e 0x860118021005d 0x3f2011c0ff1281) (w 0x1a2c019c0230042 0x1ec26a87f880f7 0x21d40ec81068143 0x28403d809901da)) (q (w 0xadc5fe8aa68133 0x30c0cb801b10ea 0xfc41f786690132 0x3f203dc07b111e) (w 0xa9a03dc07b0142 0xc6c00584d50d6e 0x5bc019400b8016 0x1adc45e400b8016)))) (q (q (q (w 0x133446d89b301ae 0x23ac070802b00ea 0xc6c00587f900f6 0x2e005807b11d6) (w 0x352001c0031281 0xba002c00507b6 0xf6c07140038006 0x1ee05780dc8067)) (q (w 0x5d407e84191281 0x2c2b58075015e 0x6c43a40038006 0x84475888f0172) (w 0x25ec025828e8017 0x1e64422898b00ae 0x29c2e58a79099a 0xda40018885045a))) (q (q (w 0x2c00f802703b2 0xc4428df28037 0x6e005801b03b2 0x1d02010c02d0005) (w 0xcc0cb81290072 0x22140618d77019a 0x15ac001802b00ae 0x1d401a802105b2)) (q (w 0x12001c02f003e 0xe40158075006a 0xc4268d831172 0x7c16c8021021e) (w 0x2c2b5801b004e 0x59401d400380ea 0x5dc03a80af006a 0x312001c0150006))))) (q (q (q (q (w 0x15c403a8419116e 0x2e001803e800b 0x9fc0658d4d01b5 0x1ccc20c80b50bfe) (w 0xc6e0849300ea 0x18cc008401b8016 0x15c40288419000a 0x2072002c01b0016)) (q (w 0xc268808f0102 0xc6e0801b000a 0x317c05582e8800b 0x18a008c06b01a6) (w 0x141d5401b8006 0x7e02d807e800b 0x764002c0050035 0xa8c2af820c8043))) (q (q (w 0x1cc027840f01ea 0x734269806701ee 0x9e001806f10e6 0xc016c01900dd) (w 0x5e00b80768067 0x5c01980510081 0xc0028021004e 0x1da013c00501fa)) (q (w 0x7045b340339b02 0x34404d40398b5a 0xee001806f03ce 0xec025c017021d) (w 0x9c00180050042 0x8400280fc8043 0x1dc01b80188043 0xd9c059402780de)))) (q (q (q (w 0x1ac073802706aa 0x24007800300e2 0x1da013c021000a 0x2446784d300be) (w 0x245c035807103f6 0x2601080270006 0x8200ec0030039 0x39c3c2400f801e)) (q (w 0xb1c165850f00ee 0x1ac001810105e2 0x132c06888c6804f 0x64013835500ee) (w 0x2400e81d90006 0x6600780050042 0x231a013c36700ed 0x22401384cb017e))) (q (q (w 0x740ec800f0032 0x2401080050006 0x7f404880608013 0x7a409180a30382) (w 0x3243c68103090e 0x1942b682c70202 0x2ebc03b835500f2 0x1d400481d9119e)) (q (w 0x2601080050006 0x3f2007c2cb01e1 0x1418d80050012 0x20c07c807e800b) (w 0x2e00581d88013 0xc5a00cc003005a 0x64002809700f6 0x6407e80030016)))))) (q (q (q (q (q (w 0x4140018dcc8017 0x76400584d1000a 0x6c046809a8033 0xc025800300de) (w 0x1400584650032 0xc00c80928037 0x2e002800b08ca 0x2f3c17640198036)) (q (w 0xb4162806b062a 0x6e00c80050006 0xc5c3c2856d1819 0xd545e7808900ee) (w 0xc6404284430f26 0x1ac001801b08ca 0x5400580050032 0x3dc1c0801e8007))) (q (q (w 0x2e011803e800b 0x2a403f800907e5 0x372a00cc0ed00e6 0xc03e8073014a) (w 0x234c10f80e88037 0xac02b80a5019a 0x3340ef83da803b 0x15c0798035016e)) (q (w 0x16bc0bc88430056 0x2c268801b0006 0x2742d780108037 0x2c00d8bcf0646) (w 0x2482005c1d90006 0x2c03640118636 0x6e005802d005e 0x3f200fc023005d)))) (q (q (q (w 0x6e00d801f007e 0x6c43980551065 0x9404a401f8016 0x1c41928001017a) (w 0xc00d80bb01be 0x74005806e8003 0x832011c4d10043 0x3dc0218029024a)) (q (w 0x3ea012c01b0006 0x6c225803d009e 0x1a400640298006 0x3bc1aa84bb00ee) (w 0x4c02385d7013e 0x13c00280f501f6 0x103c30f80fd0052 0x2b4011802507e6))) (q (q (w 0x2c00e80730546 0x162002c0030036 0x1d5a006c01d0016 0xa600180258b5e) (w 0xa4004c0730011 0x37140014029800a 0x962016c00b0057 0x884086819503ee)) (q (w 0xb400b803301b2 0xc075800700e6 0x3401480fd003a 0xfca002c015000a) (w 0x2b418f80e504e2 0x3714003c01b0546 0xa60058003000a 0xc00280070049))))) (q (q (q (q (w 0x17400940098012 0xd54343868504be 0xcc03b8221010e 0x2407e801d01d6) (w 0x1c039800d0052 0x1a22002c015000a 0x1e00d80430106 0x2c043918b410349)) (q (w 0x104022856d009e 0x223415b87c5117a 0x7400580210036 0x1400387850116) (w 0xac010800b09a2 0x2c00281cd119e 0x25c00b80fc800f 0x2c00281cd000e))) (q (q (w 0x13240264007803a 0x8400d8007001a 0x25142eb8c548013 0x1e1402180cf0536) (w 0x2c00d831f01ca 0x2c00380091b8a 0x1dc07e40078006 0xc2d7801e8013)) (q (w 0x1c04b800d80a6 0x5400e8021000a 0x1e00e8008800b 0x1042b680c70de1) (w 0x1400e800b0036 0xc0058dc50046 0x15b401c81268007 0xcc08681030062)))) (q (q (q (w 0x3f400e801b002e 0x740028003012e 0x840018097001a 0x6a001c015003a) (w 0x132c0104005818e 0x2e005850e8013 0x62006c01d004d 0x3e0018049001e)) (q (w 0xc03581fb0001 0x8c07e4001805a 0x36000800f001a 0x8c00880051595) (w 0x343c681030012 0xb1c06080c90202 0x8c00340038006 0x3c001800b0002))) (w 0x2a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h59 h60 h74 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R (R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u52 Z977 52),(R u100 Z1749 100),(R u120 Z2834 120)⟩,⟨⟨Z334,Z4027,Z334,Z334⟩,(R u71 Z1175 71),(R u100 Z2055 100),(R u121 Z3143 121)⟩,⟨⟨Z629,Z4121,Z629,Z629⟩,Z1373,(R Z2351 u14 14),Z3509⟩,⟨(R u1 Z814 1),Z1540,Z2577,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3970 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1054,(R u100 Z1851 100),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z389 1),Z4048,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,(R u44 Z2130 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z698,Z4145,Z698,Z698⟩,Z1431,Z2375,Z3572⟩,⟨Z878,Z1563,(R Z2642 u116 116),Z3883⟩⟩,⟨⟨⟨Z178,Z3989,Z178,Z178⟩,Z1103,(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R u57 Z1250 57),(R Z2218 u108 108),Z3319⟩,⟨(R u71 Z739 71),Z1487,Z2414,Z3632⟩,⟨Z906,Z1594,(R u101 Z2736 101),Z3907⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨⟨(R u44 Z550 44),Z4090,(R u44 Z550 44),(R u44 Z550 44)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3386⟩,⟨Z785,Z1509,(R u128 Z2471 128),Z3756⟩,⟨Z944,(R u128 Z1641 128),Z2786,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R u100 Z1753 100),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,(R u57 Z2074 57),Z3155⟩,⟨⟨Z637,Z4129,Z637,Z637⟩,Z1388,Z2361,Z3524⟩,⟨(R u65 Z840 65),Z1546,(R Z2590 u116 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2928 57)⟩,⟨⟨(R Z436 u74 74),Z4052,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u120 Z1224 120),(R (R Z2165 u74 74) u108 108),Z3263⟩,⟨⟨Z702,Z4151,Z702,Z702⟩,(R Z1442 u124 124),Z2380,Z3578⟩,⟨Z884,Z1571,Z2646,Z3895⟩⟩,⟨⟨⟨Z184,Z3993,Z184,Z184⟩,Z1108,(R u101 Z1899 101),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4072,Z525,Z525⟩,(R u121 Z1270 121),(R u44 Z2224 44),Z3325⟩,⟨(R u71 Z746 71),Z1494,Z2430,Z3663⟩,⟨Z910,Z1601,Z2748,Z3914⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4012,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57)⟩,⟨⟨Z578,Z4094,Z578,Z578⟩,(R Z1335 u74 74),(R u101 Z2311 101),Z3422⟩,⟨Z791,Z1518,Z2488,Z3776⟩,⟨Z950,(R u128 Z1652 128),(R u120 Z2792 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3961 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1021 u116 116),Z1757,Z2850⟩,⟨⟨(R u71 Z363 71),Z4037,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4133,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1392,Z2367,Z3548⟩,⟨(R u65 Z849 65),Z1554,Z2594,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R u37 Z1876 37),(R u121 Z2932 121)⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,(R u120 Z1228 120),(R (R Z2169 u74 74) u108 108),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u7 Z707 7),Z4157,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,Z2392,Z3593⟩,⟨Z895,Z1582,(R u60 (R u52 Z2662 52) 60),Z3899⟩⟩,⟨⟨⟨Z188,Z3999,Z188,Z188⟩,Z1116,(R u37 Z1910 37),(R u121 Z2979 121)⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R u121 Z1277 121),(R u60 (R u44 Z2235 44) 60),Z3333⟩,⟨Z754,Z1498,(R u44 Z2436 44),Z3670⟩,⟨Z914,Z1605,Z2770,Z3922⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4018,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57)⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4102,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R Z1339 u74 74),(R u101 Z2322 101),Z3443⟩,⟨Z798,Z1531,(R u121 Z2525 121),Z3810⟩,⟨Z961,(R u37 (R u1 Z1678 1) 37),Z2796,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3965 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),(R u100 Z1799 100),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1213,Z2117,(R u128 Z3198 128)⟩,⟨⟨Z687,Z4139,Z687,Z687⟩,Z1423,Z2371,Z3566⟩,⟨Z866,Z1558,(R Z2620 u59 59),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3984,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1083,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121)⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,(R u57 Z1242 57),(R Z2196 u59 59),(R u128 Z3306 128)⟩,⟨(R u7 Z716 7),Z1474,Z2408,Z3615⟩,⟨Z902,Z1589,(R u37 Z2710 37),Z3903⟩⟩,⟨⟨⟨Z290,Z4003,Z290,Z290⟩,Z1124,(R u101 Z1933 101),(R Z2998 u124 124)⟩,⟨⟨Z541,Z4086,Z541,Z541⟩,Z1288,(R u37 Z2278 37),Z3341⟩,⟨Z775,Z1502,(R Z2459 u64 64),Z3745⟩,⟨Z922,(R (R Z1629 u28 28) u64 64),(R u120 Z2780 120),Z3926⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4023,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u120 (R u100 Z2049 100) 120),(R u121 Z3136 121)⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,(R (R Z1364 u28 28) u59 59),Z2335,Z3473⟩,⟨Z802,Z1535,(R u52 Z2542 52),Z3824⟩,⟨Z969,(R u101 (R u65 Z1704 65) 101),Z2806,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z991 u28 28),(R u100 Z1750 100),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z336 7),Z4028,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1177,(R u120 (R u100 Z2056 100) 120),(R u121 Z3144 121)⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,Z1375,(R Z2354 u14 14),Z3512⟩,⟨(R u1 Z817 1),Z1543,Z2586,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3971 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1056,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z392 1),Z4049,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1221 120),(R u44 Z2132 44),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z699 u74 74),Z4146,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1432,Z2376,Z3574⟩,⟨Z879,Z1566,(R Z2643 u116 116),Z3884⟩⟩,⟨⟨⟨Z181,Z3990,Z181,Z181⟩,Z1104,(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z520,Z4069,Z520,Z520⟩,(R u57 Z1251 57),(R Z2219 u108 108),Z3321⟩,⟨(R u71 Z740 71),Z1489,Z2415,Z3635⟩,⟨Z907,Z1595,(R u101 Z2738 101),Z3908⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1129,(R u101 Z1939 101),(R u121 Z3040 121)⟩,⟨⟨(R u44 Z553 44),Z4091,(R u44 Z553 44),(R u44 Z553 44)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3388⟩,⟨Z787,Z1511,(R u128 Z2475 128),Z3759⟩,⟨Z945,(R u128 Z1642 128),Z2788,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1018 u116 116),(R u100 Z1754 100),Z2843⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1193,Z2086,Z3158⟩,⟨⟨Z638,Z4130,Z638,Z638⟩,Z1389,Z2362,Z3534⟩,⟨(R u65 Z843 65),Z1550,(R Z2591 u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3975 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z443,Z4054,Z443,Z443⟩,Z1225,(R (R Z2166 u74 74) u108 108),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z703 u74 74),Z4152,(R Z703 u74 74),(R Z703 u74 74)⟩,(R Z1443 u124 124),Z2381,Z3579⟩,⟨Z891,Z1572,(R u60 (R u52 Z2649 52) 60),Z3896⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3994,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1109,(R u101 Z1901 101),(R u121 Z2945 121)⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,(R u121 Z1271 121),(R u60 (R u44 Z2226 44) 60),Z3327⟩,⟨(R u71 Z748 71),Z1495,Z2432,Z3665⟩,⟨Z911,Z1602,Z2753,Z3919⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4015,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57)⟩,⟨⟨Z580,Z4099,Z580,Z580⟩,Z1336,(R u101 Z2313 101),Z3424⟩,⟨Z795,Z1527,(R u121 Z2516 121),Z3778⟩,⟨Z952,Z1653,(R u120 Z2793 120),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3962 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1022 u116 116),Z1758,Z2858⟩,⟨⟨(R u71 Z365 71),Z4039,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,(R u121 Z2102 121),(R Z3183 u58 58)⟩,⟨⟨Z680,Z4134,Z680,Z680⟩,Z1393,Z2368,Z3550⟩,⟨(R u65 Z851 65),Z1555,(R u52 Z2595 52),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3981,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R u37 Z1879 37),(R u121 Z2933 121)⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,Z1229,Z2170,(R u128 Z3300 128)⟩,⟨⟨(R u7 Z710 7),Z4160,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1469,Z2394,Z3596⟩,⟨Z897,Z1584,Z2700,Z3900⟩⟩,⟨⟨⟨Z284,Z4000,Z284,Z284⟩,Z1119,(R u37 Z1913 37),(R u121 Z2980 121)⟩,⟨⟨Z535,Z4083,Z535,Z535⟩,(R u121 Z1279 121),(R u60 (R u44 Z2239 44) 60),Z3335⟩,⟨Z758,Z1499,(R u44 Z2442 44),Z3675⟩,⟨Z915,Z1606,Z2771,Z3923⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4019,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4114,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R Z1340 u74 74),Z2325,Z3449⟩,⟨Z799,Z1532,(R u121 Z2529 121),Z3820⟩,⟨Z964,(R u101 (R u65 Z1692 65) 101),Z2798,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3966 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1050,Z1817,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1215 120),(R u44 Z2118 44),Z3209⟩,⟨⟨Z688,Z4140,Z688,Z688⟩,Z1425,Z2372,Z3568⟩,⟨Z869,Z1559,Z2639,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1088,(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨⟨Z503,Z4064,Z503,Z503⟩,(R u57 Z1244 57),Z2214,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u7 Z720 7),Z1478,Z2409,Z3616⟩,⟨Z903,Z1590,(R u37 Z2716 37),Z3904⟩⟩,⟨⟨⟨Z291,Z4004,Z291,Z291⟩,Z1125,(R u101 Z1934 101),(R u121 Z3036 121)⟩,⟨⟨Z544,Z4087,Z544,Z544⟩,Z1296,(R u37 Z2281 37),Z3382⟩,⟨Z777,Z1504,Z2463,Z3746⟩,⟨Z926,(R (R Z1631 u28 28) u64 64),(R u120 Z2781 120),Z3927⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4024,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R u120 Z2051 120),(R u121 Z3137 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4118,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1365 u28 28) u59 59),Z2341,Z3501⟩,⟨Z803,Z1536,(R u52 Z2545 52),Z3825⟩,⟨Z970,Z1712,Z2824,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,(R u100 Z1751 100),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z337 7),Z4029,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1182,Z2064,(R u121 Z3149 121)⟩,⟨⟨Z632,Z4123,Z632,Z632⟩,Z1381,Z2356,Z3515⟩,⟨(R u1 Z823 1),Z1544,(R Z2588 u116 116),Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3972 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R (R u100 Z1867 100) u116 116),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4050,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,Z2160,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z700 u74 74),Z4147,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1434,Z2378,Z3575⟩,⟨Z881,Z1568,(R Z2644 u116 116),Z3885⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3991,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1105,(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,(R u121 Z1265 121),(R Z2220 u108 108),Z3322⟩,⟨(R u71 Z742 71),Z1490,Z2420,Z3641⟩,⟨Z908,Z1597,(R u101 Z2742 101),Z3909⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4010,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1132 7),(R u101 Z1940 101),(R u121 Z3041 121)⟩,⟨⟨(R u44 Z559 44),Z4092,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1316,(R u101 Z2307 101),Z3390⟩,⟨Z788,Z1513,(R u128 Z2477 128),Z3762⟩,⟨Z947,(R u128 Z1647 128),(R u120 Z2790 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1019 u116 116),Z1755,Z2845⟩,⟨⟨(R u71 Z361 71),Z4035,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1196,(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z644,Z4131,Z644,Z644⟩,Z1390,Z2365,Z3545⟩,⟨(R u65 Z845 65),Z1552,Z2592,Z3868⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3978 u14 14),(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1072 u69 69),(R u37 Z1873 37),(R u121 Z2930 121)⟩,⟨⟨Z450,Z4055,Z450,Z450⟩,(R u120 Z1226 120),(R (R Z2167 u74 74) u108 108),(R u128 Z3293 128)⟩,⟨⟨(R Z704 u74 74),Z4153,(R Z704 u74 74),(R Z704 u74 74)⟩,(R Z1445 u124 124),Z2382,Z3589⟩,⟨Z892,Z1580,(R u52 Z2651 52),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3997,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1110,(R u101 (R Z1904 u69 69) 101),(R u121 Z2977 121)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R u121 Z1274 121),(R u60 (R u44 Z2229 44) 60),Z3328⟩,⟨(R u71 Z749 71),Z1496,Z2434,Z3666⟩,⟨Z912,Z1603,Z2758,Z3920⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4016,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57)⟩,⟨⟨(R Z593 u74 74),Z4100,(R Z593 u74 74),(R Z593 u74 74)⟩,(R Z1337 u74 74),(R u101 Z2317 101),Z3427⟩,⟨Z796,Z1528,(R u121 Z2519 121),Z3780⟩,⟨Z956,(R u37 (R u1 Z1666 1) 37),(R u120 Z2794 120),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3963 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,Z1763,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,Z1421,Z2369,Z3563⟩,⟨Z859,Z1556,(R u52 Z2598 52),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1077,(R u37 Z1880 37),(R u121 Z2934 121)⟩,⟨⟨(R Z462 u14 14),Z4059,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1235,(R u44 Z2171 44),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1470,Z2401,Z3613⟩,⟨Z899,Z1585,(R u37 Z2703 37),Z3901⟩⟩,⟨⟨⟨Z285,Z4001,Z285,Z285⟩,Z1121,Z1931,(R u121 Z2981 121)⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,(R u121 Z1280 121),(R u60 (R u44 Z2242 44) 60),Z3336⟩,⟨Z764,Z1500,(R u44 Z2448 44),Z3706⟩,⟨Z916,Z1614,Z2773,Z3924⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R Z597 u108 108),Z4115,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1341,Z2329,Z3469⟩,⟨Z800,Z1533,(R u121 Z2532 121),Z3821⟩,⟨Z966,(R u101 (R u65 Z1698 65) 101),Z2799,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3967 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R u100 Z1845 100),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,(R u120 Z1217 120),(R u44 Z2121 44),Z3211⟩,⟨⟨Z693,Z4141,Z693,Z693⟩,Z1426,Z2373,Z3569⟩,⟨Z873,Z1560,Z2640,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1089,(R u101 Z1890 101),(R u121 Z2938 121)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,(R u57 Z1245 57),Z2216,(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u71 Z733 71),Z1479,Z2411,Z3619⟩,⟨Z904,Z1591,(R u101 Z2729 101),Z3905⟩⟩,⟨⟨⟨Z293,Z4006,Z293,Z293⟩,Z1126,(R u101 Z1936 101),(R u121 Z3037 121)⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2285 37),Z3384⟩,⟨Z778,Z1505,(R u128 Z2464 128),Z3752⟩,⟨Z932,(R (R Z1632 u28 28) u64 64),(R u120 Z2783 120),Z3928⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4025,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),(R u120 Z2053 120),(R u121 Z3138 121)⟩,⟨⟨Z626,Z4119,Z626,Z626⟩,(R (R Z1366 u28 28) u59 59),Z2343,Z3505⟩,⟨Z809,Z1537,(R u52 Z2554 52),Z3830⟩,⟨Z971,(R Z1734 u36 36),(R Z2829 u56 56),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u100 Z1752 100),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨⟨Z635,Z4128,Z635,Z635⟩,Z1384,Z2359,Z3519⟩,⟨(R u1 Z827 1),Z1545,(R Z2589 u116 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3973 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1060,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4051,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1223 120),(R Z2164 u108 108),(R u128 Z3247 128)⟩,⟨⟨(R Z701 u74 74),Z4148,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1437,Z2379,Z3577⟩,⟨Z882,Z1569,(R Z2645 u116 116),Z3886⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3992,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1107,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z523,Z4071,Z523,Z523⟩,(R u121 Z1268 121),(R Z2221 u108 108),Z3324⟩,⟨(R u71 Z745 71),Z1493,Z2427,Z3661⟩,⟨Z909,Z1598,(R u101 Z2745 101),Z3910⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4011,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1135 7),Z1957,Z3105⟩,⟨⟨(R Z567 u28 28),Z4093,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1325,(R u101 Z2310 101),Z3412⟩,⟨Z790,Z1515,(R Z2483 u108 108),Z3763⟩,⟨Z948,(R u128 Z1651 128),(R u120 Z2791 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3960 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1020 u116 116),Z1756,Z2847⟩,⟨⟨(R u71 Z362 71),Z4036,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4132,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1391,Z2366,Z3547⟩,⟨(R u65 Z847 65),Z1553,(R Z2593 u116 116),Z3873⟩⟩,⟨⟨⟨Z88,(R Z3979 u14 14),Z88,Z88⟩,(R Z1073 u69 69),(R u37 Z1875 37),(R u121 Z2931 121)⟩,⟨⟨Z454,Z4056,Z454,Z454⟩,(R u120 Z1227 120),(R Z2168 u74 74),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,(R Z1446 u124 124),Z2388,Z3591⟩,⟨Z894,Z1581,(R u60 (R u52 Z2656 52) 60),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3998,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1112,Z1905,(R u121 Z2978 121)⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R u121 Z1276 121),(R u60 (R u44 Z2233 44) 60),Z3331⟩,⟨(R u71 Z751 71),Z1497,Z2435,Z3668⟩,⟨Z913,Z1604,Z2762,Z3921⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4017,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57)⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4101,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R Z1338 u74 74),(R u101 Z2320 101),Z3439⟩,⟨Z797,Z1529,(R u121 Z2523 121),Z3789⟩,⟨Z958,(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3964 u14 14),Z35,Z35⟩,Z1032,Z1765,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1212 120),(R u121 Z2109 121),(R u128 Z3186 128)⟩,⟨⟨Z686,Z4138,Z686,Z686⟩,Z1422,Z2370,Z3564⟩,⟨Z864,Z1557,(R u52 Z2601 52),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1080,(R u37 Z1885 37),(R u121 Z2935 121)⟩,⟨⟨Z493,Z4060,Z493,Z493⟩,(R u57 Z1239 57),(R u44 Z2177 44),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u7 Z714 7),Z4167,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1472,Z2404,Z3614⟩,⟨Z901,Z1588,(R u37 Z2706 37),Z3902⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,Z1123,(R u101 Z1932 101),(R u121 Z2982 121)⟩,⟨⟨Z540,Z4085,Z540,Z540⟩,Z1282,Z2276,Z3339⟩,⟨Z768,Z1501,(R u44 Z2453 44),Z3722⟩,⟨Z917,(R (R Z1628 u28 28) u64 64),(R Z2776 u56 56),Z3925⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4021,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2011,(R u121 Z3132 121)⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4116,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R (R Z1363 u28 28) u59 59),Z2332,Z3472⟩,⟨Z801,Z1534,Z2541,Z3823⟩,⟨Z968,(R u101 (R u65 Z1703 65) 101),Z2804,Z3945⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3969 u14 14),Z61,Z61⟩,Z1053,(R u100 Z1848 100),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z387,Z4045,Z387,Z387⟩,Z1219,(R u44 Z2128 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z694,Z4142,Z694,Z694⟩,Z1428,Z2374,Z3570⟩,⟨Z875,Z1562,(R Z2641 u116 116),Z3882⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z1102,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4066,Z515,Z515⟩,(R u57 Z1248 57),(R Z2217 u108 108),Z3317⟩,⟨(R u71 Z736 71),Z1485,Z2412,Z3620⟩,⟨Z905,Z1592,(R u101 Z2732 101),Z3906⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4007,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1127,(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3385⟩,⟨(R Z780 u14 14),Z1507,(R u128 Z2469 128),Z3753⟩,⟨Z940,(R u128 Z1639 128),Z2784,Z3929⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4026,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R u120 (R u100 Z2054 100) 120),(R u121 Z3142 121)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,Z1369,Z2346,Z3506⟩,⟨Z811,Z1538,(R Z2566 u58 58),Z3833⟩,⟨(R u52 Z974 52),(R Z1736 u36 36),(R u120 Z2833 120),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
