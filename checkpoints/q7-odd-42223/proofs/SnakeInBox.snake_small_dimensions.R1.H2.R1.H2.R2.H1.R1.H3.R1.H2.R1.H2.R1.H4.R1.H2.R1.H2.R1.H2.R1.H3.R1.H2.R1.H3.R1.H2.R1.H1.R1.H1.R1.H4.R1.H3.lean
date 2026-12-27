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
private def s2480546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 14362992726) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 9003056068993060733092)) (node (node (lf 647215) (lf 3309935) (lf 647215) (lf 647215)) (lf 95119232770189) (lf 1925339) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 135804116066455) (lf 974903)) (node (node (lf 1318945) (lf 13087703092) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 139103053717661) (lf 2072801))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 7047274597)) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 101715094462601) (lf 12215091254) (lf 101715094462601) (lf 101715094462601)) (lf 12685058213) (lf 6510288921) (lf 966744)) (node (node (lf 123705863938201) (lf 116560447045686) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 140202833862875) (lf 3490053))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 15369674949) (lf 7449976939)) (node (node (lf 10403111059) (lf 11543830572) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 1712273) (lf 1007699)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 7010591510958326464662) (lf 6376087635) (lf 17114816731)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401697964) (lf 12986944728738600517664) (lf 3375385))) (node (node (node (lf 11342585993) (lf 3408225) (lf 11342585993) (lf 11342585993)) (lf 102816082649251) (lf 1044953874094915720) (lf 68726792233005)) (node (node (lf 14295670917) (lf 14362402902) (lf 14295670917) (lf 14295670917)) (lf 11879686289) (lf 12544200349672429731908) (lf 2056371)) (node (node (lf 6375612447) (lf 102266124582956) (lf 6375612447) (lf 6375612447)) (lf 864792845495992472) (lf 68725987057749) (lf 14093884496544902529118)) (node (node (lf 125905692565667) (lf 14227767363) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672815) (lf 15772442787) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 15302516836) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 61029942616163)) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 97318390243469) (lf 6241755205) (lf 13503516619794991923246)) (node (node (lf 6715326495144419672198) (lf 10201194520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 35736342700049) (lf 117659824472116) (lf 35736342700049) (lf 35736342700049)) (lf 1548349) (lf 9298167940976811344028) (lf 139654889996480))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 57727112241161) (lf 138552827412566) (lf 57727112241161) (lf 57727112241161)) (lf 811075) (lf 1621353597059760168)) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 1712335) (lf 1941737)) (node (node (lf 1269787) (lf 1597596) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 119311441764505) (lf 8523849851)) (node (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021045) (lf 140202699612375) (lf 3178761))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 125907840311429) (lf 109412288176133265261609002)) (node (node (lf 12147990675) (lf 12214919222) (lf 12147990675) (lf 12147990675)) (lf 11215841098488869093392) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 121508719730843) (lf 13087604776) (lf 121508719730843) (lf 121508719730843)) (lf 9076653869361651826838) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 55528894275619) (lf 13087801408) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 123710025212065) (lf 3522841))) (node (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430763) (lf 745551) (lf 15906726061)) (node (node (lf 954862087519223940) (lf 15301927012) (lf 954862087519223940) (lf 954862087519223940)) (lf 12953460881) (lf 16443449557) (lf 9224480056518695862450)) (node (node (lf 6375596055) (lf 11543371820) (lf 6375596055) (lf 6375596055)) (lf 33539064422427) (lf 123709890978005) (lf 14093884494345342271550)) (node (node (lf 125905692598437) (lf 15033172035) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 59930430971973) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 16913129596) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 131407143297191)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 8707655931444491223180) (lf 14027432133) (lf 17114718443)) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (lf 1482805) (lf 53332287348821) (lf 17114783959)) (node (node (lf 10625756950164884619280) (lf 138550545711156) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 33539064504365) (lf 69825498701915) (lf 3227907))) (node (node (node (lf 1351813) (lf 3162443) (lf 1351813) (lf 1351813)) (node (lf 10920940892388331929636) (lf 138553498501216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1859779) (lf 1908967)) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 1513254010252525584) (lf 1908913)) (node (node (lf 102814874558611) (lf 14362574934) (lf 102814874558611) (lf 102814874558611)) (lf 11437512780695877238806) (lf 15101272277) (lf 8523833451)) (node (node (lf 6644097059) (lf 12482797626) (lf 6644097059) (lf 6644097059)) (lf 106115557138605) (lf 9371954918371161129118) (lf 3260687))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 58827831877675) (lf 12027664488512300269574) (lf 16846282987)) (node (node (lf 12147990681) (lf 1597447) (lf 12147990681) (lf 12147990681)) (lf 106114751783081) (lf 14295916691) (lf 2007251)) (node (node (lf 14832345229) (lf 117659019165736) (lf 14832345229) (lf 14832345229)) (lf 101717107974297) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 8302034753247350751392) (lf 3277089))) (node (node (node (lf 918820095555379332) (lf 3178857) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926672416811) (lf 1695949) (lf 16980484325)) (node (node (lf 47832447000599) (lf 16912539772) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 52232775721043) (lf 16443547861)) (node (node (lf 14966595743) (lf 123156845821996) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 139103053766813) (lf 17114587327)) (node (node (lf 99517413499013) (lf 15435874371) (lf 99517413499013) (lf 99517413499013)) (lf 140200686117047) (lf 13134550210374361710628) (lf 3326257)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (lf 1441187618913386528) (lf 9076843046387410583718)) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (lf 1433647) (lf 15906480325) (lf 17114718383)) (node (node (lf 10330573015638421454856) (lf 139648178307096) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387141674136125476) (lf 5973401625) (lf 16577650871)) (node (node (lf 106113677910169) (lf 12214362166) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 73735) (lf 3293515) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 139653278580836) (lf 128104447402149) (lf 128104447402149)) (lf 11953940565910645915652) (lf 15638241449)) (node (node (lf 1237139) (lf 1278087) (lf 1237139) (lf 1237139)) (lf 1450033) (lf 123709085556881) (lf 974947)) (node (node (lf 981886983952621714) (lf 16912711804) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841255) (lf 1794139) (lf 16980599019)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (lf 103915996946589) (lf 53332690018337) (lf 3162391))) (node (node (node (lf 10268778629) (lf 3162463) (lf 10268778629) (lf 10268778629)) (lf 102816082665643) (lf 14564335813) (lf 68726792478821)) (node (node (lf 14295670937) (lf 1695879) (lf 14295670937) (lf 14295670937)) (lf 97318390276241) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 1810525) (lf 16980599005)) (node (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 15772459235) (lf 3309863))) (node (node (node (lf 253959) (lf 3162479) (lf 253959) (lf 253959)) (lf 97318390292645) (lf 1794255) (lf 16980484269)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 103367511432038389123694614) (lf 2023543)) (node (node (lf 12819095703) (lf 139649520484396) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 123709890863261) (lf 17114833121)) (node (node (lf 6641602578041397330052) (lf 17047249022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 130307497435301) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 15033172047) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 9003074083391570215076)) (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 118208171532435) (lf 105563317338136) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 9076798002144061571270) (lf 8523800679)) (node (node (lf 35736342749209) (lf 12080242740) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150619963546) (lf 139103053652125) (lf 2072769))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 123159664394326) (lf 26940786663461) (lf 26940786663461)) (lf 565315) (lf 57731273498665)) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 647239) (lf 1958125)) (node (node (lf 10805780617) (lf 12483526714) (lf 10805780617) (lf 10805780617)) (lf 16443154597) (lf 12691792317210438565912) (lf 7919698008)) (node (node (lf 106113677893777) (lf 117659958689846) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187741) (lf 123710025195679) (lf 3514795))) (node (node (node (lf 1237127) (lf 3342675) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 14295801989) (lf 7315742819)) (node (node (lf 10537345171) (lf 12080021511) (lf 10537345171) (lf 10537345171)) (lf 26941055115281) (lf 1728595) (lf 1007667)) (node (node (lf 14832345243) (lf 102265856147496) (lf 14832345243) (lf 14832345243)) (lf 9076653869361651925158) (lf 6376087579) (lf 17114816699)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401632412) (lf 12986944728738332016672) (lf 3408153))) (node (node (node (lf 11342651529) (lf 3440993) (lf 11342651529) (lf 11342651529)) (lf 129205167055019) (lf 1044953874766020744) (lf 13429720636300764741676)) (node (node (lf 810733705035399300) (lf 15033171975) (lf 810733705035399300) (lf 810733705035399300)) (lf 106114751733905) (lf 1531274456747122770) (lf 1859795)) (node (node (lf 2080595991) (lf 105564659515436) (lf 2080595991) (lf 2080595991)) (lf 864792845495894168) (lf 68725987057741) (lf 14093884496544902529086)) (node (node (lf 125906229436579) (lf 14228676692) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672799) (lf 1876069) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 15435874383) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 61029942616103)) (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (lf 130303739076749) (lf 7315497029) (lf 13503584176538449985582)) (node (node (lf 7895918115861830975622) (lf 13892780056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 9076798002144061472918) (lf 7986798647)) (node (node (lf 53328528744465) (lf 123157382692916) (lf 53328528744465) (lf 53328528744465)) (lf 35738222026805) (lf 9298154428528259072156) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 139652339056726) (lf 57727112224777) (lf 57727112224777)) (lf 1614019) (lf 15638257893)) (node (node (lf 14026940553) (lf 3441023) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 1695943) (lf 1941713)) (node (node (lf 1270064574955216914) (lf 1278031) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 11437260579116744491030) (lf 15101272279) (lf 8389615723)) (node (node (lf 123708011454617) (lf 138550679928886) (lf 123708011454617) (lf 123708011454617)) (lf 103916399599773) (lf 140202699612319) (lf 3162383))) (node (node (node (lf 22541666164741) (lf 3490133) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 125908377182341) (lf 16040960235)) (node (node (lf 14295474323) (lf 12482723847) (lf 14295474323) (lf 14295474323)) (lf 97318524526761) (lf 102157552558725185994768402) (lf 2023669)) (node (node (lf 10805813389) (lf 11274936360) (lf 10805813389) (lf 10805813389)) (lf 9076653868811560468630) (lf 14832853147) (lf 2072701)) (node (node (lf 29140078370853) (lf 12885549120) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 15101321425) (lf 3195163))) (node (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 876623) (lf 139104127639781)) (node (node (lf 1237015) (lf 15435874311) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 134705007206597) (lf 16980549861)) (node (node (lf 6375858207) (lf 13892943916) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 17114816735)) (node (node (lf 99517145063557) (lf 15033983072) (lf 99517145063557) (lf 99517145063557)) (lf 106115691405471) (lf 59930430971941) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 17046683727) (lf 127005875314855) (lf 127005875314855)) (lf 1441187619047702576) (lf 9076870068535266394310)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 8707709976289488486540) (lf 14832771277) (lf 16040943791)) (node (node (lf 1261025489527685128) (lf 125354526933016) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 5973401685) (lf 17114783927)) (node (node (lf 88521357631641) (lf 139650057355316) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 69825498701911) (lf 3252619))) (node (node (node (lf 1613957) (lf 3195211) (lf 1613957) (lf 1613957)) (node (lf 10920940888539839889416) (lf 139653010145376) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1613893) (lf 15638257833)) (node (node (lf 1204243) (lf 10200743943) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 1712333) (lf 1712305)) (node (node (lf 120409073885339) (lf 15033663584) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503480342) (lf 123709622493337) (lf 8523833435)) (node (node (lf 87650737709102135901454371) (lf 13087752250) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 9371950412022486253726) (lf 3293455))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 92918464454789) (lf 92918464454789)) (lf 58827831861283) (lf 15503909063) (lf 16040943787)) (node (node (lf 14295474329) (lf 1105987) (lf 14295474329) (lf 14295474329)) (lf 11879702697) (lf 14698602707) (lf 2007219)) (node (node (lf 14832607389) (lf 123156577386536) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 29140078338053) (lf 123158187999296) (lf 29140078338053) (lf 29140078338053)) (lf 35738356211743) (lf 1859683) (lf 3293473))) (node (node (node (lf 918828891648401540) (lf 3228009) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055082509) (lf 1679555) (lf 15906676941)) (node (node (lf 47832447049751) (lf 17046683655) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 52232775720983) (lf 16443547829)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 123709890928845) (lf 140204578824415)) (node (node (lf 125906229502117) (lf 15436636262) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 13134568224772871192612) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 125358553464916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953575601) (lf 9076870068535266164902)) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 15906611405) (lf 140203773485287)) (node (node (lf 1261056276323049480) (lf 11275567144) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 169328817643556) (lf 6510288981) (lf 7986815065)) (node (node (lf 123705863954585) (lf 13087719478) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 105784551419033653416149022) (lf 3416479))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 138553901154406) (lf 101716705222823) (lf 101716705222823)) (lf 14295867589) (lf 15638241449)) (node (node (lf 1269907) (lf 11274616839) (lf 1269907) (lf 1269907)) (lf 26941189365801) (lf 14027432081) (lf 974931)) (node (node (lf 10805813403) (lf 17046929534) (lf 10805813403) (lf 10805813403)) (lf 100617327796375) (lf 6376104027) (lf 16980599003)) (node (node (lf 15235063971) (lf 117660227125306) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 53332555800609) (lf 3211543))) (node (node (node (lf 11342520453) (lf 3211615) (lf 11342520453) (lf 11342520453)) (lf 102815948431523) (lf 14564237449) (lf 68726792478765)) (node (node (lf 12147990661) (lf 14227767303) (lf 12147990661) (lf 12147990661)) (lf 11879686313) (lf 1744981) (lf 2023603)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 53332555817045) (lf 16980484285)) (node (node (lf 99517145063587) (lf 139650862661696) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 15369789603) (lf 3326247))) (node (node (node (lf 385031) (lf 3211631) (lf 385031) (lf 385031)) (lf 103915728511147) (lf 1925327) (lf 15906480301)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 118211661586583) (lf 1040503)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 138001260044443) (lf 139103322218653) (lf 2089185)) (node (node (lf 8412526037914533249156) (lf 14227767375) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866551) (lf 9003074085041039229124) (lf 3506485))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (node (lf 56628540137507) (lf 15034081376) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 9003074085041038983332)) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (lf 130303739125901) (lf 1679437) (lf 1957999)) (node (node (lf 118209782145171) (lf 10201096216) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 8191327264458147414166) (lf 8523800663)) (node (node (lf 53328528793625) (lf 13893009460) (lf 53328528793625) (lf 53328528793625)) (lf 9224218816401005428890) (lf 9298167940976811344076) (lf 16980385985))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 125358687682646) (lf 57727112241189) (lf 57727112241189)) (lf 581699) (lf 7047274537)) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 778319) (lf 1958097)) (node (node (lf 12416393353) (lf 12886179904) (lf 12416393353) (lf 12416393353)) (lf 9002857885867424759972) (lf 123709622509781) (lf 852056)) (node (node (lf 123705863938193) (lf 123157516910646) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665325) (lf 140202833862871) (lf 3547567))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 15369543813) (lf 7315742763)) (node (node (lf 12147957907) (lf 12080701492) (lf 12147957907) (lf 12147957907)) (lf 35737416605713) (lf 5839167571) (lf 811059)) (node (node (lf 103914386186381) (lf 105564391079976) (lf 103914386186381) (lf 103914386186381)) (lf 9076653869361651925142) (lf 14967087323) (lf 16846250171)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 12986944727638820388896) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 1044953874766004360) (lf 15906726117)) (node (node (lf 954848893111255172) (lf 15033491552) (lf 954848893111255172) (lf 954848893111255172)) (lf 12953460905) (lf 1531272257522516036) (lf 1859763)) (node (node (lf 4228112411) (lf 11543273516) (lf 4228112411) (lf 4228112411)) (lf 864792845361676440) (lf 68725718556749) (lf 14093884496544902398014)) (node (node (lf 99517413531813) (lf 14362001475) (lf 99517413531813) (lf 99517413531813)) (lf 96114251522628260181950494) (lf 59930430972003) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 15436734566) (lf 127004935774371) (lf 127004935774371)) (lf 9371806279240076607646) (lf 108203214755541699262988326)) (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 6936768500368374268044) (lf 7315628109) (lf 13503584176538181550126)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 53330676293657) (lf 125356405981236) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 9298167940976408625308) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 125359358771296) (lf 57727649128457) (lf 57727649128457)) (lf 1630403) (lf 15638257893)) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 1827023) (lf 1941681)) (node (node (lf 102815008792731) (lf 1695900) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 123709622509721) (lf 8389615707)) (node (node (lf 8265006124671624741008) (lf 139650191573046) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021037) (lf 140202699579551) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 8412670172895966150788) (lf 15906726115)) (node (node (lf 14295670931) (lf 12483354682) (lf 14295670931) (lf 14295670931)) (lf 106114751783085) (lf 14430150867) (lf 2056437)) (node (node (lf 14832378013) (lf 13892911144) (lf 14832378013) (lf 14832378013)) (lf 106115288719541) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 55528357437477) (lf 13893107776) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 15101321377) (lf 3326235))) (node (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 876635) (lf 130307900350637)) (node (node (lf 17044108140563) (lf 15436144742) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 9003002018649834406084) (lf 16980549845)) (node (node (lf 10805829783) (lf 116559775957036) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 17114718431)) (node (node (lf 125906229469349) (lf 15301640259) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 57731139018789) (lf 3260721)))) (node (node (node (node (lf 1204359) (lf 3326271) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 17047347326) (lf 127005338427555) (lf 127005338427555)) (lf 1441187619047702560) (lf 9076870068535266394278)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 15906513101) (lf 17114718439)) (node (node (lf 1261056276323049494) (lf 126454038577176) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 169328817643570) (lf 48934106603545) (lf 16577781975)) (node (node (lf 106113677910173) (lf 102266795671606) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 69825498701855) (lf 3285391))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 126459138850916) (lf 97318121824421) (lf 97318121824421)) (lf 55531042021381) (lf 15638257833)) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 14027432081) (lf 1071986469257216176)) (node (node (lf 120409073868947) (lf 15302099044) (lf 120409073868947) (lf 120409073868947)) (lf 101717107957927) (lf 14564368537) (lf 8523833403)) (node (node (lf 11208532131) (lf 12482895930) (lf 11208532131) (lf 11208532131)) (lf 106115557073053) (lf 1843297) (lf 3326223))) (node (node (node (lf 9731907717) (lf 3178841) (lf 9731907717) (lf 9731907717)) (lf 10994736874783114616866) (lf 8486466157489704943750) (lf 9224444023324234498218)) (node (node (lf 12147957893) (lf 1597575) (lf 12147957893) (lf 12147957893)) (lf 12953460911) (lf 14430134419) (lf 2056439)) (node (node (lf 121508719730829) (lf 125355600674856) (lf 121508719730829) (lf 121508719730829)) (lf 106115288719513) (lf 16846119067) (lf 1711436585126035516)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956087) (lf 6913040483) (lf 3506467))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (lf 59926672416805) (lf 1794253) (lf 15906676909)) (node (node (lf 84023517438318590189256710) (lf 17046757502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187603) (lf 103367511432038939215151174) (lf 16443416757)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 139103322218709) (lf 9408965512754617893054)) (node (node (lf 125905692565637) (lf 16913031292) (lf 125905692565637) (lf 125905692565637)) (lf 140200686117023) (lf 13134568226422339960868) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 126458065109076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953575585) (lf 9076870067985174806694)) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 14832738445) (lf 131407411994799)) (node (node (lf 10268893321) (lf 11544002604) (lf 10268893321) (lf 10268893321)) (lf 12148170917) (lf 53332287332377) (lf 7919698008)) (node (node (lf 88521223381137) (lf 12214460470) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810925) (lf 105785658223678075989245982) (lf 3449251))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 139653412798566) (lf 128105521160359) (lf 128105521160359)) (lf 15369609413) (lf 1908905)) (node (node (lf 1466515) (lf 11275395112) (lf 1466515) (lf 1466515)) (lf 35737416622125) (lf 1843409) (lf 974899)) (node (node (lf 88521223397517) (lf 94569274638376) (lf 88521223397517) (lf 88521223397517)) (lf 105015642742935) (lf 6241869907) (lf 16980598971)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 139100905906333) (lf 53332287299617) (lf 3227927))) (node (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498147) (lf 1044953874766020804) (lf 68726792429645)) (node (node (lf 14295474309) (lf 14228185172) (lf 14295474309) (lf 14295474309)) (lf 106114751766673) (lf 51133264076883) (lf 2056419)) (node (node (lf 2214846487) (lf 98967589650476) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 68725987057755) (lf 9335178535360133824700)) (node (node (lf 125905424130211) (lf 1597519) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 15772475619) (lf 3375401))) (node (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (lf 97318390292621) (lf 1794243) (lf 139104127590573)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 135804653068487) (lf 974951)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 139103053717709) (lf 2089153)) (node (node (lf 8412526040113556504708) (lf 14228774996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 9003074085041039229092) (lf 3522869))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 15301640271) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548574) (lf 1892455)) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 103915728511141) (lf 5436448837) (lf 69826438291503)) (node (node (lf 118209782210711) (lf 13087473688) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 9076798002144061571222) (lf 8523800631)) (node (node (lf 53330676293663) (lf 116560312827956) (lf 53330676293663) (lf 53330676293663)) (lf 9224227823600260169882) (lf 8265136760400524181660) (lf 1843393))) (node (node (node (lf 9592613182895642705925) (lf 3195205) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 57727649128487) (lf 126458199326806) (lf 57727649128487) (lf 57727649128487)) (lf 680003) (lf 7047258153)) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 909391) (lf 1958065)) (node (node (lf 7969822190145161576584) (lf 1278019) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 14564384981) (lf 2056315)) (node (node (lf 106113677861009) (lf 125356540198966) (lf 106113677861009) (lf 106113677861009)) (lf 103916399665309) (lf 123710025162911) (lf 3383707))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 125908377247941) (lf 7449960491)) (node (node (lf 14295441555) (lf 12214255623) (lf 14295441555) (lf 14295441555)) (lf 35737416572945) (lf 6107603027) (lf 679987)) (node (node (lf 121506572230797) (lf 11274838056) (lf 121506572230797) (lf 121506572230797)) (lf 9076626847213796245654) (lf 14832853203) (lf 16846119099)) (node (node (lf 29140078338083) (lf 12885450816) (lf 29140078338083) (lf 29140078338083)) (lf 1564735) (lf 123710025212113) (lf 3490073))) (node (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (lf 1053937981860438178) (lf 647245) (lf 16980484331)) (node (node (lf 954862087250788484) (lf 15301640199) (lf 954862087250788484) (lf 954862087250788484)) (lf 11879653521) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 4228112407) (lf 13087637548) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 12839366271999406669900) (lf 14093884496544365527102)) (node (node (lf 95119098552453) (lf 14362894422) (lf 95119098552453) (lf 95119098552453)) (lf 106115691405495) (lf 57731139264549) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 16912449615) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 108203214782563297027211302)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 100344827939109294114897932) (lf 16040943847)) (node (node (lf 48930482233367) (lf 117657945423896) (lf 48930482233367) (lf 48930482233367)) (lf 6863008549520194945170) (lf 1777753) (lf 17114783975)) (node (node (lf 53330676293649) (lf 126455917625396) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311931) (lf 1826911) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 10920688686960707141640) (lf 126458870415456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1728707) (lf 128108608659625)) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 1958095) (lf 15906513073)) (node (node (lf 120407194837147) (lf 14228357204) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578646) (lf 14564384921) (lf 8389615675)) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3244303))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 32438747504683) (lf 1630279) (lf 15906726059)) (node (node (lf 10537345157) (lf 12886007872) (lf 10537345157) (lf 10537345157)) (lf 11879702701) (lf 14698586323) (lf 2007267)) (node (node (lf 12684861581) (lf 116559507521576) (lf 12684861581) (lf 12684861581)) (lf 101717107974313) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 29139809902597) (lf 116561118134336) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956091) (lf 15101305041) (lf 3178785))) (node (node (node (lf 112711552966797) (lf 3457383) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 16912449543) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 1761367) (lf 16980549813)) (node (node (lf 12819112095) (lf 117659287601196) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550600218) (lf 121510733455517) (lf 17114718399)) (node (node (lf 125905424130181) (lf 15302418532) (lf 125905424130181) (lf 125905424130181)) (lf 106115691372703) (lf 13134568226422340206628) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 117661971955796) (lf 127005875298467) (lf 127005875298467)) (lf 1441187619047604256) (lf 8781695141208057757862)) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 14832738501) (lf 16040911023)) (node (node (lf 1261056275853262856) (lf 138548666662936) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 169328347856932) (lf 6510288983) (lf 16577781943)) (node (node (lf 123705863954589) (lf 105565330604086) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 69825364451415) (lf 3326211))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 138553766936676) (lf 101716168335525) (lf 101716168335525)) (lf 11953940561512599404548) (lf 1908965)) (node (node (lf 10109185075051814371347) (lf 1277959) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 16040583343) (lf 15101206733) (lf 1007735)) (node (node (lf 981871590655615122) (lf 15436316774) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 15101272217) (lf 17114833147)) (node (node (lf 11476967587) (lf 13893058618) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 53332690051161) (lf 3391763))) (node (node (node (lf 92919001325701) (lf 3277149) (lf 92919001325701) (lf 92919001325701)) (lf 96218878664867) (lf 13356277897) (lf 1941613)) (node (node (lf 14295441541) (lf 1105999) (lf 14295441541) (lf 14295441541)) (lf 106114751766697) (lf 14698569875) (lf 2023651)) (node (node (lf 8117414157133615939724) (lf 126455112319016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107875993) (lf 9224371956933029675162) (lf 16980599021)) (node (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956079) (lf 15504023779) (lf 3227943))) (node (node (node (lf 647185) (lf 3178861) (lf 647185) (lf 647185)) (lf 90673421238059478307651620) (lf 1925325) (lf 16980484301)) (node (node (lf 84023517546408279781031942) (lf 10470227992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 103367511432038939215151126) (lf 1135041811574325428)) (node (node (lf 14966579355) (lf 138550008840236) (lf 14966579355) (lf 14966579355)) (lf 138001528610971) (lf 123709890928797) (lf 2089213)) (node (node (lf 125906229436549) (lf 17046683715) (lf 125906229436549) (lf 125906229436549)) (lf 105015911309487) (lf 130307497681061) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 1908841)) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 101715631349911) (lf 12080873524) (lf 101715631349911) (lf 101715631349911)) (lf 16443187381) (lf 5973385241) (lf 966760)) (node (node (lf 106113677893785) (lf 13893025846) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 123710025195735) (lf 3482023))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 139654889193596) (lf 101716705222821) (lf 101716705222821)) (lf 13758931077) (lf 1925227)) (node (node (lf 1728659) (lf 11543085063) (lf 1728659) (lf 1728659)) (lf 35737416622121) (lf 15101206673) (lf 1007715)) (node (node (lf 121506840682651) (lf 98967321215016) (lf 121506840682651) (lf 121506840682651)) (lf 135802505322663) (lf 6241869851) (lf 17114816747)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 12986944728738600517712) (lf 3277079))) (node (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (lf 129205167038635) (lf 1044949476048404616) (lf 68726792429613)) (node (node (lf 14295670941) (lf 14362001415) (lf 14295670941) (lf 14295670941)) (lf 12953460909) (lf 51133264076869) (lf 2056403)) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 68725718605909) (lf 2089087)) (node (node (lf 99517413499043) (lf 1695939) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 15504007331) (lf 3408169))) (node (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (lf 103915460059301) (lf 1925315) (lf 130307497500845)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 122609976533143) (lf 974935)) (node (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029098) (lf 121510330736797) (lf 17114603713)) (node (node (lf 1368103) (lf 14362001487) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 8707908163813707907236) (lf 3359031))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31406a81db003d 0x11042764a41864a 0x143c28b8a171487 0x285c28b8a18948b) (w 0x145c290890e948f 0x11fe23f801e9493 0x922525c1b704ce 0x252526c6330426)) (q (w 0xa4a527c1a5032e 0x1fa2528c3ab06ea 0x20c16487ab1126 0x294e44d87f48fd3) (w 0x1e5a52ac6210e3d 0x1d3a3cbc00b0f32 0x1e743fb4a578e5e 0x296e240858a94b3))) (q (q (w 0x120a52ec89b108d 0x208252fc56d0afa 0xbbc18a48218f4a 0x298e178831294c3) (w 0x1fe4532c88510d5 0x2c3c9879094cf 0x1e3c44a87ac8f23 0x20723c9c00b0106)) (q (w 0x229c3ff4a699122 0xcb4536c81914d7 0x21b6453886c94df 0x2262538c6fd0e3d) (w 0x29d640d8a739136 0x105253bc4150ea2 0x63453b4a7994ea 0x15a42b9848294ef)))) (q (q (q (w 0xa4c0db826a94f7 0xbc418a4a7d852e 0x2a063d1884a94ff 0xc4a541ca591139) (w 0x1741244a8583a2 0x19d42fe4a8785ce 0x19d40f985fc9513 0x2a360de821e9517)) (q (w 0xe74547c1d50625 0x2a4e03480b09523 0x1ed254ac1cb0625 0xa5a3ccc0830f32) (w 0x224c3d447b580d2 0x14604180510f56 0x1b2254bc0490231 0x6a404a4a99910e))) (q (q (w 0x2a7654087fa9537 0x17ac2f4831309c2 0x2a7e3a887550d86 0x212418985ed09c1) (w 0x2a7c44e879d0fee 0x1fd444d87c28bdb 0x2a7e26685028feb 0x120a550c7a50ff9)) (q (w 0x2062551c5790ad6 0x111c2fd4aa5914e 0x22ac4488850954f 0x1d5c553848290a3) (w 0x200e44888028eaf 0x16043ae4aa79156 0x1ce439d87569553 0xc2400f47578dba))))) (q (q (q (q (w 0x2ab62c787609557 0x2abe1818301003d 0x2ac62eb862f0c29 0x2292559c8911155) (w 0x1e944034ab5914e 0x2a9655288a4900f 0x218255bc4cd0a11 0x22662e088991136)) (q (w 0x42a432c86710c9 0x2ae61a1834702f2 0x11bc3d688951065 0x224c3dc47ad8106) (w 0xd740f682468f73 0x1bd450f4abb8c76 0x6ac0934abd8dde 0x233400f4abf8a6e))) (q (q (w 0x31c00f4ac19366 0x2b1628787209587 0x2b1e46e89fd0129 0x118a564c5130e41) (w 0x278c00f4acb897a 0x2b36529881a93c7 0x2b3e0f4863b0489 0x2b4616d82e512c5)) (q (w 0x1eec3e5c8950f95 0x2b5629a812695a7 0x141a56bc4530c31 0x176c5614ad98e22) (w 0x176c062801e95b7 0x1184248844c95bb 0xc041924adf88c6 0x10ac218860095c3)))) (q (q (q (w 0x2b960ed832495c7 0x7f2520c35d1481 0x2b9e1258249036a 0x252434c89b10d1) (w 0x2b6c3004ae985a2 0x22143f34aeb8882 0x12a425584628fcf 0x2bbe3cf87f895db)) (q (w 0x2bc6168820f0491 0x252579c3ed0681 0x2bde1568af582de 0x2be610583070681) (w 0xfb457dc6db0691 0xfac04a4af395e6 0x2bf6104809487d7 0x118257fca670be1))) (q (q (w 0x7c580c42b085a 0x175431085f09607 0x2c1e1778316960b 0x2c261058307068d) (w 0x76416582090489 0x1bc422086009617 0x275c58289d4961b 0x2c3e442889e960b)) (q (w 0x1d42588c6110ee9 0x2c562738b138d82 0xe1a58bc72f0ea1 0x254241816f0e8e) (w 0x199423183c30956 0x6f421e86af0ce2 0x7c52086010bfa 0x1bcc0f68aaf15ba)))))) (q (q (q (q (q (w 0x3140938abb0556 0xf0e37981ed15c6 0x12f435a85f908c9 0x29063788aea8d5f) (w 0x2abe52081dd1585 0x2b76394865f0e9d 0x2b8e22987150a11 0x1aba575c743070d)) (q (w 0xb4c124824b056a 0x12f423184ab012a 0x2c6610982468d5f 0x1bfc48a8453121d) (w 0x100c1a24b1b8dfa 0xb6c1254b1d8e26 0x19c42fe4b1f83ca 0x2c8e32b86b49643))) (q (q (w 0x2542592cacd0635 0x1bf437f895708a6 0x7cc33e85fc964f 0x2cae2eb85fa9653) (w 0x1062596c7010e3d 0x7741234b2f959a 0xc34185801e9663 0x14dc0d081269667)) (q (w 0xb6c0f4824a966b 0xe5c1cc8976966f 0x2cee1cc89169673 0x25259eca9d09c9) (w 0x82c1a34b3f841e 0x2d0e1f383449683 0x2d1612481b50495 0xfce1f983f50129)))) (q (q (q (w 0x25821facab5112d 0x1c825a3c3970716 0x18ec5574b498dfe 0x2d2e28b8720955f) (w 0x2d3639c873b0905 0x2d3e10783f70681 0x2d463d388a50ec9 0x2525a9c3fb0689)) (q (w 0x164c3b24b558596 0xfae1f483ea96af 0x2d6639e8743147d 0xe125adc1330905) (w 0x1b7c2834b5d84b6 0x2d8628d872096bf 0x2aaa5b1c12d0129 0x12f42e84aab860e))) (q (q (w 0x2d9e33889d496cb 0xff61fe83ff0129 0xd121ffc7010e41 0x211c2724b698e26) (w 0x1c8440d86bb0f36 0xe6c4b8479b8832 0xe344e148479462 0x2db6142815696d7)) (q (w 0x18625b7c3f706fd 0x11ba5b8c4530e2a 0x176c2fe4b739066 0x2dde229850c96eb) (w 0x18125bcc7190689 0x1bc422081e90cea 0x2df622085fa96f7 0x2d8a5bfc3b311ed))))) (q (q (q (q (w 0x9645b74b6384b2 0x4b41fc838096df 0x2e0e5b780951703 0x1d425c2c5a70129) (w 0xf6c1974b878d86 0x212c58a4b898e0e 0x1fec3ce87a3113a 0x2244424479d8fee)) (q (w 0x139c58ac89d0f47 0xc6436186c70ea2 0x6844e94b8b8f3a 0x1e0450c4b8d833e) (w 0x2e465338312971f 0x1a45c145f18be2 0x1d925c9c6d30d9a 0xdaa5cac6bd0d86))) (q (q (w 0x1adc3b34b978e6a 0x131427b47678ed2 0x5dc2a885b089ef 0x2b8c37186188ed3) (w 0x224444e4b9988a6 0x2e76541874e9737 0xbc41c98b9f8632 0x2e8e394874e9743)) (q (w 0x1dec49c87291275 0x18d422a4ba58f02 0x1e3e44a878e974f 0xc4a5d4c5d50bdd) (w 0x14225d5c2f10716 0x13345d6c10108a6 0x24dc4988921125e 0x1bfc380850f0a36)))) (q (q (q (w 0x1c7c39286f90dfa 0x1c9429088f6975f 0x20c42374baf975e 0xb5404a478d8f1a) (w 0x1dec49d42d585d2 0x24ca5d8c71f0df6 0x18525d7cbb1175e 0x246a5d8c6950426)) (q (w 0x175c10989350c4e 0x1a5422986130c36 0x24ec49b89311242 0x1bec37e86ff0e02) (w 0x11825d9c61f0df2 0x24d25dac0590886 0x6d448d8a410c4e 0x7c2ef8619041a))) (q (q (w 0x1c5457180fb176a 0x187c49488b908a6 0x35c5574a41899a 0x1894310891b126a) (w 0x23dc4988a41126e 0x146c2908517125e 0x29065d987210a1e 0x114c557c2130c31)) (q (w 0x24a445c8a40976f 0x17642fd4a41975e 0x29ec5ddc6651773 0x1334378844109da) (w 0x2efe3c08932977b 0x2efc49c839d1715 0x7b40f4891f123a 0x2ef449785fd038a))))))) (q (q (q (q (q (q (w 0x11942198929125a 0x156449984bd00c6 0x2efe3ce83149717 0x31448f839d05de) (w 0x3ec28387191242 0x2afc17383c29783 0x7c074835d168a 0x24bc219891d1782)) (q (w 0x1194222892d177a 0x22e449484bd00c6 0x6fc35682448787 0x7c1e185010dd2) (w 0x15142a4854b1782 0x17e449c858b123a 0x15645c586710cea 0x24b45de892f1172))) (q (q (w 0x10f421984631252 0x12f40318465088a 0x2bf412243c39266 0x1744356819b0352) (w 0x17f433284830b3e 0x182c3b1450183ba 0x1ffc452832d157f 0xe6420a88190f4e)) (q (w 0xd741ea891f05de 0x24e449286af1242 0x66c0d487191276 0x1e043c38ba50302) (w 0x22e42e885070ef6 0x1e9e03184bd0c3e 0x1ba257ec2d30129 0x8fc05e86b50ca2)))) (q (q (q (w 0x19942fe85cd024e 0x1e9c2cf84fd0906 0xf0c280801f01f6 0x118c49689291172) (w 0x18c2328445087a 0x8fe30f8933097a 0x120c07d859f0a0d 0x1b5c2ed85d9003e)) (q (w 0x6a408f86ae8787 0x29ac44b44fd80c6 0xf543a8832f0a03 0x156449d89250732) (w 0x17443bd8787174a 0x3fc49082ef09fa 0x22e428380eb0202 0x229c3f944fd897a))) (q (q (w 0xbbc3b28315114a 0x2494490839907aa 0x1ca4093878706ae 0x169427f893b0b9a) (w 0x24e448f84fd0b1e 0x8fc36586eb0de6 0x24a449688b90786 0x1194222843d08c6)) (q (w 0x187c49984bd00c6 0x19940ee85fc847f 0x134c26a8483003e 0x111411f86d10dc6) (w 0x23dc0318465087a 0x22e45de892f0a3e 0x143c30f892d1252 0x24d4312891b0e36))))) (q (q (q (q (w 0x8fe49984bd0c42 0x144c22e8441125d 0x12f411f893108aa 0x22e449b8621126a) (w 0x24cc30f892d1252 0x133c276423f8a1e 0x199453d84830787 0x1bc422085fb0ce6)) (q (w 0xf5420944fd8bae 0x22e41068ac28b9b 0x36448f46519252 0x1d94279832f05de) (w 0x2472357c7ff114a 0x7140ea824505b6 0x1fcc06c891f160e 0x1ffe5d289328f4f))) (q (q (w 0xf543d388a70d5d 0x249432889350ffe 0x18c23284430f0e 0x144c497892909fa) (w 0x146447b84bd125a 0x252357c9330a1e 0x1a5c17387a781fa 0x2aac30a8249068e)) (q (w 0x1abc490871706ae 0x110c328877b1276 0x146447b806308ca 0x24bc49984bd0a1e) (w 0x22e4494892d0a26 0x19442ef8ac28ca3 0x246c03184650886 0x12f427e89350c4e)))) (q (q (q (w 0x187c49689291172 0x8fc38d850f1266 0x144c497851911ee 0x1946269850289fb) (w 0x18c48d46af8b3e 0x24d428f862711ee 0x1c6e21d843d125e 0x120c34785dd0c25)) (q (w 0x117423186af0e36 0x24c42298715097a 0x24a4287823f09fa 0x8fe499861f125a) (w 0x1c8227ec6fb0e41 0x1bf4390471b8df2 0x8fc5d987208fff 0x180211fcbaf1482))) (q (q (w 0x24b637881ef0896 0x1ce439d84470905 0x18b43004a4189da 0x13b253dc5d70882) (w 0x1b7c5204ac3888e 0x7d40f0801e9483 0x5c40568094960f 0x2e960f782469717)) (q (w 0xf943d8887f1025 0x193c2414baf8106 0xe741894bb38936 0xc141f38380977b) (w 0x213e453884e9783 0x2f0e31182030461 0x17bc5e2c6bf0e9d 0x28742898a26978f)))))) (q (q (q (q (q (w 0xcb25e4c7170e32 0x1862385c70b0406 0x175c38a84530c5a 0x2f3608083469797) (w 0xd1c09380291555 0x66c54d4bcf8202 0x2f461788a949537 0x2f4e1d6825f0529)) (q (w 0x1f125e8c39117a1 0x11143004a6994d2 0x19d458385fe97ab 0x1f1e43387c697af) (w 0x13b25ecc7811465 0x1b7c366843b0a4e 0x2f76037829697b7 0x1e562378795106d))) (q (q (w 0xe34209483790ae 0x180e223860290af 0x2b8a5efc20b0685 0x1c0451e89ad0202) (w 0x144c5a44be18dfa 0x28e421e85fa97c7 0x2f9e57f8baa97cb 0xd125f4c1c5062d)) (q (w 0x17f25f5c10106ae 0x1b743668bed8c76 0x28f45db89ac97df 0x1b7436a86fd0e02) (w 0x1bf451e4bb78e42 0x187c31a872317e3 0x189c5f24bb7976e 0x2edc4ad87250c3e)))) (q (q (q (w 0x28ac5a686dd0d9a 0x1cdc4fc8a1517c6 0x27e450a8b4d0cee 0x146c5ec4bb78e6e) (w 0xd125dbc737176e 0x63408a4be58202 0x4042844bf38a3a 0x2fde43487de97eb)) (q (w 0x11ba5fcc7010e45 0x1c044d64835906a 0x2ff6082834697f7 0x17f25ffc0d11275) (w 0xd641924c018c56 0x18dc2fd4c0383da 0x84c1a14c05887a 0x30261548268980f))) (q (q (w 0x2f72605c6210e45 0x224c3d54c0d8d02 0x12c4607c083107e 0x1e7e3cf87e09823) (w 0x24ea609c51f0e49 0x143c3924c1581be 0x1e963d287c8982f 0x1d5c520861f182d)) (q (w 0x2edc5108a5f0d9a 0x1cdc50a873913f2 0x1bfc5ed8a2a8eaf 0x288452f8b4d0e42) (w 0x285439c89f9176e 0x297c276850f0e6e 0x1b7c50a873913f2 0x1b3439b8bb71442))))) (q (q (q (q (w 0x2906069893a8f93 0x28545a6843b0f91 0x1cdc5db8a2113f2 0x1f1644887c48f93) (w 0x252435cb0f10d5 0xcba52fc2dd059a 0x2ae2587c0f10e1a 0x1d1c2414ab98416)) (q (w 0x2c542714b4d8e8a 0x1f8260bc75317b7 0x158451947e195de 0x29fe1c98a7e95df) (w 0x300a60cc2ef1779 0x17742414c038de6 0x306e22986af0c26 0x118260ec56109c5))) (q (q (w 0xe9c1924c1f80c6 0x21ae43585ee9843 0x33c611c0c3003d 0x309e0318b45184b) (w 0x2c5a614c38f14ad 0x1d145e04c2b8726 0x307458a87509783 0x15142e485b0962b)) (q (w 0xacc57a45c982e2 0xcc257ac347068a 0xe2c18a4c2d85de 0x1fd418a4c2f85e2) (w 0x2fdc2f74c318236 0x2fde2ea86231786 0x1d52619c1ff0695 0x14746184c358cae)))) (q (q (q (w 0xc543fa81129863 0x20ee41d846e8feb 0x138a61bc39913b5 0x30e618a8a9d953a) (w 0x142428584d30b61 0x1c3c2ef86e89877 0x1c3c34a8612987b 0x31060318464987f)) (q (w 0x20a2621c0630491 0x1e2c0054829911e 0x1ca43b2478b9126 0x1b2c3678aae988b) (w 0xbc41c98318955f 0x311e19e82488633 0x312617380610491 0x844625c6970c29))) (q (q (w 0x70a626c6cb0d9e 0x96c1464c4f84b6 0x7bc2fe4c5183b2 0x17643504c538dd6) (w 0x2acc3b04c558bae 0x174418a858f0fee 0x141a559c50f0ab2 0x2efa62bc0eb0b1e)) (q (w 0x265c54d82ef1566 0x11941ab82b50866 0x240c031824b048a 0x1ca446789cd0a3e) (w 0x1a825dfc50f0d0a 0x19d4147825904be 0xe741c98963135e 0x1c8262cc9cd0712)))))))) (q (q (q (q (q (q (q (w 0x2e6c3a84c5b8d7a 0xc5435b8c5d8fee 0x1c8262fcc5b0e42 0x219c42584e30d76) (w 0x31862ac851f0ff6 0x3184631cc5b0629 0x252630c39d0a3e 0x175c61f48cd919a)) (q (w 0x319e62e831498cb 0x30e635e86bb1871 0x2e92634c77d1465 0xd0c5558ba580b6) (w 0x1622635c62f0426 0x184a2c4c58d08ea 0x1df44e9458d8bae 0x1c8435b875098db))) (q (q (w 0x1fdc448889d18df 0xe7462d8a9518e3 0x316c638831298e7 0x11cc23e858498b7) (w 0x31d637e871c98e3 0x181630286cf0bfd 0x1b063a886c109c1 0xe0263bc51b0e49)) (q (w 0x316a63cc3050746 0x1df41ce89d503aa 0x31ee2ac8c6d0a36 0x31f61f883ff1281) (w 0x3f41a280cf1555 0xb9c16980950806 0x275a555c71306ae 0xd5c4678c6b0ffe)))) (q (q (q (w 0x1745a2801e98d7 0x100c04a80cf0186 0x233c4e68c6b0802 0x2aac38983570c72) (w 0x2aae46789cd0a36 0x265a635c89d1869 0x25145558c7f87fe 0x31c463d877d1206)) (q (w 0x1624636851b18e6 0x31842ac84db0e96 0x296e23b8a5a9557 0x3106287863d1881) (w 0x2aaa63dc05d0161 0x3fc04a4aab8ef6 0x320e08081269903 0x321620084030129))) (q (q (w 0x246a574c2e315d1 0x2a52643c9491546 0x72c4aa4c8985de 0xfb404a4c8b83aa) (w 0x1a1455643ed87de 0x175c309850b155b 0x1172646c71508a6 0x324624b8c8f8926)) (q (w 0x12fc34e8c810a15 0x118c60d84830b8e 0x1c5422986af1922 0x18c09345c78a6e) (w 0x2fc637d8bf08d3b 0x306e2a385450a05 0x1c542298c910b0a 0x1a143b14c818a5e))))) (q (q (q (q (w 0xc40744c93878e 0x67c0d5858881d3 0x18f41728c26992b 0x162463888e512a6) (w 0x31763948c5c992f 0x189464b835f12a5 0x288c6408c97945e 0x187c28d85130f0e)) (q (w 0x136c3a5871f0e42 0x32645b089109933 0x8645c24c998f0e 0xd545e7850b00be) (w 0x320422981010b8e 0x26b43188c950a5e 0x27e447a89191456 0x1bfc3808bf1142a))) (q (q (w 0x32645c2c6f90df6 0x2cfa5e7c74b09b6 0x2cfe1a2834301fa 0x325624b849b0bfd) (w 0x274429781010a0d 0x182436484c3098a 0x32663b287630b1e 0x40428385c9024d)) (q (w 0x130c26289d10a5e 0x130e1ab8063139a 0x3104261843309cd 0x274c4e884bd0e32) (w 0x13f42ac851b0a26 0x1d4444e88911092 0x240c4ed839d0e52 0x31845558bcf0ab2)))) (q (q (q (w 0x275c0808c8c8987 0x189c31289d113aa 0x1c7c28785130c3e 0x240c261894509fa) (w 0x225c45388a50df6 0x15641ce87290ea2 0x2aac6308bcf13b6 0x130c53089968987)) (q (w 0x1d4445188230ffa 0x2aac5e789db0e52 0x130e2ac839d18c2 0x1dec62c8bbf13b5) (w 0x12f40f486750d6a 0x275c3108ad113aa 0x274448180630b8e 0x146c289851f13a6))) (q (q (w 0x258c46789cd1392 0x17fa273c61f0986 0x1c822e3c1e90bae 0x139e4cb870109ce) (w 0xe122e4c0fb0a0d 0x51e03681471666 0x2cb22ffc7450905 0xc5a273c99709ce)) (q (w 0x8c2555cbc30fc2 0x146c1ff42318fc2 0x19525e7c9d3177f 0x17f400f86cd04ba) (w 0x19d45eb8b07088a 0x17f413c865497af 0x86c30a86cb0daa 0x1ad41678bd70032)))))) (q (q (q (q (q (w 0x161424184bd0d1e 0x86a5ebc5d70cea 0x310635a8615059e 0x2f2c62ccac913a1) (w 0x1b2c62086970436 0x124c64a85fb03c2 0x187c38088cf092e 0x175c26189630cea)) (q (w 0x189c4ea862513ae 0x139c4a28997165a 0x1c5422985029883 0x1c84287851313a2) (w 0x31045eb85470a8a 0x27344e484db0e96 0x275c30f8701119e 0x2cb431389d50c4a))) (q (q (w 0x258c2738945132e 0x189c39144e78986 0x26cc55189228a8f 0x1136215844c9367) (w 0x2c424e80690b15 0x162e2608a92893b 0x2a4e37f87011345 0x2f5e23884790b09)) (q (w 0x31062a4854b0701 0x30aa630cb630525 0x144c5114b9b9736 0x326e3908c958a36) (w 0x1c8438f851b192d 0x320264bc4db0e96 0x2e1464d8c970c62 0x1d2c26d810d0efa)))) (q (q (q (w 0x7444b94b858f0e 0x146c28f89109903 0x2fee37d8bfa992f 0xffc4644c9b8e42) (w 0xe0c370837c993b 0x1c043be89ac8707 0x327e64b87210df6 0x327a650c657052d)) (q (w 0x257a5c2c787170a 0x325c3904c9f87fe 0x1dd434f80949947 0x1ec643f87b0994b) (w 0xe0c653c25b1849 0x114c2854ca9825a 0x1ca43a84cab8e2a 0x141436c850a995b))) (q (q (w 0x142e07f85a70a0b 0x1f3a273cb8509cd 0x2e1604187ab1126 0x187c657c6750c09) (w 0xa4c1d581469963 0x51e551825f0e8a 0x317a659c51f0e41 0x32de28f8cb58726)) (q (w 0x25e265cc1bf0dd1 0xac24e4cbb89fa 0x161414b801f0926 0x96c5d9813f0262) (w 0xe0462082e100d2 0x1d0c1fd8b8306fe 0x2f5c63883050756 0x2ece2198cae893b))))) (q (q (q (q (w 0x187c2f684e113aa 0x316c39286bb038a 0xe4c178851b0e42 0x30ac44e88911092) (w 0x156424e89af0bdb 0x233c3a584db09ce 0x2d844e9449d93a6 0x127624e89db0df6)) (q (w 0xc5a424c45313ad 0x1c8435e86bb153a 0x107c1aa8c97153b 0x15645ee81c5029a) (w 0xc1462085850936 0x1d2c26d83b507ce 0x32d44e24c5b85be 0x13f42ac877d18e3))) (q (q (w 0x17c1f64c5b98b6 0x2e341aa841f024e 0x146c64a8c970202 0x2f5c62d8cb58a1e) (w 0x12741da874b09b6 0x1a5430d4bd789ce 0x23d439288ed0c3e 0x1c8427e86f90dfa)) (q (w 0x11402388e50a36 0x316c16f8bd698b7 0x29fc4d7449d893a 0x2a8c33488cf028e) (w 0x1fda5ebc9cd1392 0x51c5eb89af1736 0x2a8c33488cf0ab2 0x1ad20a3c9cd1392)))) (q (q (q (w 0x1bec38f861f097a 0x2e6c3bd89da9737 0xc4c0e282910ca6 0x30ac45188230ffa) (w 0xeac0aa89af05e2 0x156433481470712 0x12744e689c91546 0x1d1412f837e828f)) (q (w 0x194a5cdc3050ca7 0x1ad2329c3050756 0x326442445cf8b9e 0x229438c85050e3e) (w 0x229c4e88903110e 0x225c28785130a3e 0x26bc61582f10e42 0x5f40bc87290df6))) (q (q (w 0x321404a89db07f2 0x233c4e684e70ab2 0x51c15682e1078e 0x208c3fe8a7e828f) (w 0x212661588a30ffb 0x194c4d78bd78ab2 0x27344e48aa3028e 0x23320a3c4e7093a)) (q (w 0x1141a044e7936e 0x139c04a83050086 0x2a8e0808504919b 0x51e24e8787028d) (w 0x275224ecbdb0ea1 0xd2a5edc71f0c4e 0x10c02288f50e26 0x3266541831a98b7))))))) (q (q (q (q (q (q (w 0x41c1a24cbd8ea2 0x147c4874cbf8e32 0x51c11f4cc18a26 0x330e30f8724828f) (w 0x25c428d877d1975 0x130c0a389630f0e 0x1fb443f87d0828f 0x55c1ba828c8987)) (q (w 0x2efc5c643758756 0x1fb629b8b648fa3 0x1a24419889510f5 0x2c2c612483388de) (w 0x1fb42c5817d012a 0x12fc2e8487b80c6 0x275243fc77107fa 0x189c15989d71796))) (q (q (w 0x5f44a2840b0c4a 0x274443f87ed10f6 0x1c7c28785130c3e 0x27344e481470e42) (w 0x274c4cb8701119e 0x101243dc561171a 0x1dec202c4070122 0x101e2b089d310f6)) (q (w 0x1c7c3a6861f1645 0x229415b88a7112e 0x163c0be87650816 0x276c39484bd0fda) (w 0xf1c4cb8701028e 0x101c4cb8bcf0ef6 0x6741fe8788880f 0x27343a584070342)))) (q (q (q (w 0x2e343f64407919e 0x1c843b8851b13a6 0x1c040a38407080a 0x2d341c24407932e) (w 0x1bc13e806d1666 0xeac0b7817502ae 0x21ec170809490f7 0xab446789cd1392)) (q (w 0x21fe12e81c290f7 0x10145df877b13a5 0x101c4cb814710f6 0x101e21984e0880b) (w 0x308a2c5c05f0b15 0xa5c147806d04b6 0x1d141bf487b8756 0x4cc5b68382914b))) (q (q (w 0xeac33d86690906 0x55c5b1828c9617 0x4cc2ff4b4d8756 0x17fe599838306fe) (w 0xa4a142c06d050a 0x2d8e1d58069194e 0x2db61d58c6102ad 0x1bc03682810bfd)) (q (w 0xeac43d8b6316da 0x2db612d837e90f7 0x51c43dcb0b10f5 0x1f4446789cd1392) (w 0x31143fe88b08fa3 0x163c2d289db07b6 0x51c28989d10fda 0x1c845df89d30e02))))) (q (q (q (q (w 0x26bc5df8b8d0e02 0x2523e8c7d11617 0x32a45e7c2e1059e 0x233c3e889c90756) (w 0x1b42ff47d1939a 0x17fe1d5806f04fa 0x2c2a54cc8a71531 0x10164cb84050fa2)) (q (w 0x240c3e8c51f07fd 0x4c43a383809617 0x1b400f84831666 0x2f7414b825b04be) (w 0x2c2599c3ab051e 0x39c2418029092a 0xa3409981310c9e 0x2d361d58b4d02ae))) (q (q (w 0xa161d5806f0509 0x55c611c12d179d 0x274c1678a4e984b 0x265c2028b0a859f) (w 0x19a45ad4405924a 0x1a45b181570cf6 0x21ec1fb83f9012a 0x27240a389250756)) (q (w 0x2c2e20288cf139a 0x1d0c5adc4fd13b5 0x2e340ce851b1706 0xc1446789cd0756) (w 0x2c2e5858405124a 0x10222f6c5610bd9 0x2d8e04480870ef6 0x1fcc5a8c58f16a1)))) (q (q (q (w 0x276c37d8a7f0fda 0x27340a38b63190a 0x274c3978405119e 0xf1c58589af0bda) (w 0x1b7c588834a98c3 0x169456c85050dce 0x27444eb81010a5a 0x1bec37f86fd13b6)) (q (w 0x21dc3314ad98df2 0x198e23788311126 0x1c7c3a786430bca 0x2244443889d0d92) (w 0x29fc3f987f7114e 0x157c2b2872109ba 0x1cbc17889cb138e 0x190e56c88490726))) (q (q (w 0x274c202826d18c2 0x20c658589af0bda 0x21de2f68b8d1249 0x20c658589af1062) (w 0x39a443cb631909 0x2b660ab80310262 0x254585c06906ea 0x2c461fb83f90756)) (q (w 0x274c37d888713b5 0x2c444d785ed0e42 0x27340a384db0622 0x240c28f8405119e) (w 0xa145a648879062 0x4cc1be42859666 0x2b6403782810906 0xc141d58653050a)))))) (q (q (q (q (q (w 0xdf608283448503 0x17ec58383650da6 0x275430285c70bae 0x139432b84330bd2) (w 0x275c44e884b0e9e 0x1bf4448886713a2 0x187c37c86bb0dfe 0x1c9439087f70ff6)) (q (w 0x26bc397839314fe 0xc4449288870502 0x27344e4814709b6 0x240c28f8405119e) (w 0xfec5ad45c79062 0x20c4481851f080a 0x69464289da910f 0x17b439089d30df6))) (q (q (w 0x233c4e68887135e 0x24942e3851f080a 0xe02443c8311206 0x13f44ed87430276) (w 0xeac18285c70a3e 0x20c44818925110e 0x19ec1494ad9880a 0x1dd436e86149623)) (q (w 0x275c2d282190d3e 0x187c52789db13a2 0x1be437d86ff0dfa 0x17b4390872513a6) (w 0x24944438ad9135e 0x147c20288cf139a 0x171e2e388311206 0x233c4e683f9179d)))) (q (q (q (w 0x26ba418c5c7080a 0x2f3a443c8310bda 0x1acc2e84ad98806 0x102427e817d0a1e) (w 0x2b64156814713b6 0x171c20288cf139a 0x1ace44389d31062 0xd0a418c5db0385)) (q (w 0xb2c15586d506ca 0xeac18280951706 0x171c2ff8c24910f 0x27340a383ab119e) (w 0x55a2ffc9c90d66 0xa241438b070176 0x10cc2f489d50c0a 0x212c3a784e50cae))) (q (q (w 0x1aec4488867113a 0x1c8430f87f70ff6 0x240c28f8725062a 0x51c2f689d30c86) (w 0x101446789c904da 0x1cbc17886b30b8e 0x24942ff89af0726 0xd0c08f834a850f)) (q (w 0x2e0c1fb82ab0daa 0x26bc04a83050756 0x233c4e688770326 0x171c14380ad080a) (w 0xa260568af6823f 0x2bd41a5823b06c9 0x2e0c44386d502da 0xa2405683050756))))) (q (q (q (q (w 0x26bc2f682ce82db 0x2734188811f02da 0xa1c2e38405119e 0x1aac63d411f924a) (w 0x158428d8a9c82db 0x2c1c3138a2c8477 0x26944f58953165a 0x5b411d8787050f)) (q (w 0x55c06181c514a2 0xed41f5806906ea 0xe4c33a89be859f 0x8ec63e8c5f03a2) (w 0x20221bac5610a36 0xdb43f98405914e 0xbbc397839314fe 0xdd43bf89a5137a))) (q (q (w 0x4e42408a7d02da 0x10340ab80c30252 0xed4044808700d2 0x2d82094c2cf078e) (w 0x18f4613416d97f6 0x5b43c3835f13d6 0x27121bac12907e6 0x189c38f440d89fa)) (q (w 0x17b633a8a2d0b8f 0xa1c1b5824d051d 0x1fcc45380c31012 0xe4c4d282ef14fe) (w 0x208c4074287937a 0x224444e874e8bff 0x29fc14387f70cae 0x28cc4de87290726)))) (q (q (q (w 0xb3c1e383b502da 0x47c1ba812907e6 0x4a608f8787028e 0x13f2167c1c50475) (w 0x27ac4fc83758a36 0x1df4094814710f6 0x17b44a943f3823e 0x17b63be8bfb16c2)) (q (w 0xa3a321c6271659 0xf6c14346ab84ba 0x269451989bd0e52 0xd7c1f985ed02da) (w 0x47c1da8129083e 0x47c3c3811f0efa 0x107c2c583ec8253 0x47c09483b506aa))) (q (q (w 0x281428785d08253 0x12a42568bbf07fe 0x146c2e88a0482db 0xfc450a84fd0a1e) (w 0x5b44cf8355083e 0x51c09484ad0952 0xa3a094c11f076a 0xfaa0b6c24d0cae)) (q (w 0xffa143c3b51616 0xb3c14243f3992e 0x136c188899b134a 0x136c188828707e6) (w 0xe4c61c8720850b 0x325c4d289950ac2 0x51c64b828507fe 0x47a142c129023e))))))))) (q (q (q (q (q (q (q (q (w 0x242a142c2850f0e 0x4a4142899f0fa2 0x6c00980e6850b 0x136c18883e70502) (w 0xa14094811f028e 0x1df45778c7081cf 0xed465a87210df6 0x39e0738285023e)) (q (w 0xbd417981cf0f21 0x47c3c380e6839f 0x283436e861281cf 0x1bf430f83f10eea) (w 0x1c843928a150df2 0x12ac485851f09fa 0xa1407384af095a 0x1eea073c129023e))) (q (q (w 0x20a005c00b0f1e 0x114c60f411f8f62 0x1c5422986128253 0x39e073823e8503) (w 0x1a82142c4ad0ed1 0x10b422a4287895e 0xfce25685ae859f 0x136222ac4ad0b65)) (q (w 0x12b42d844d9885e 0x16c664a8a468b5f 0x86a10fc045043d 0x11410e421b808a) (w 0x16ce1578a8c843b 0x42a084c0430211 0x104032410b8086 0x17b62568b8a80cb)))) (q (q (q (w 0x3152350c6f114f5 0x18cc62646b3895e 0x1e3e3798a8a8ed3 0x3da07ac03b01e9) (w 0xfc22840f78076 0x13e01c804e807f 0x166a21cc4230871 0x12942ce4451894a)) (q (w 0x167625386888b37 0x12c221bc423086d 0x129c34544b18942 0x132e21384ca8d13) (w 0x1a32103c03d040d 0x18c55d468b894e 0x1ec61a98af08d1b 0x2e223fbc639166d))) (q (q (w 0xc145a7480985ee 0x212e1828b6e901f 0x2ea243bc42d174d 0x19bc5e9487b8c42) (w 0x291e29a8bb4910f 0x321a4d9c9b71365 0x18f462449b7929a 0x2a2e1f38c7894f7)) (q (w 0x2e62546c6fd14a9 0x146c5224a9d8e2a 0x14601c8050948b 0x2b6a55dcb0115bd) (w 0x1bec5f04ad98862 0x2b7e1d58b9295b7 0x2e0a419c4a71065 0xd5c59f4aef860a))))) (q (q (q (q (w 0x2bde3168c8c95e3 0x20a013c7a1004d 0x1eac04147a18f5e 0x20e3d980828f57) (w 0x6ca05bc7b7016d 0x20e423741b38faa 0x123e41e848e88df 0x1922265c8430995)) (q (w 0x2224364464990ea 0x1ece44586c88f5f 0x1922364c88d0d91 0x22144374649914e) (w 0x123e442848e8f6f 0x9a3eac86710a5 0x226c405402790ce 0x2de44d80b69017))) (q (q (w 0x1eca3d7c89b0f5d 0x208c3f147b39122 0x208e44988588fc7 0x1eaa41cc89310f1) (w 0x225441347ab9126 0x20f644a8b72904f 0x1ef2416c88f1059 0x223c3eb47bd911e)) (q (w 0x210e44788728faf 0x20a3e9c85f0fa5 0x217c237408390be 0x1f3640b87cc88df) (w 0x1f923edc8170fb5 0x205c3f847e5902e 0x205640b88148fe3 0x7a218c431003d)))) (q (q (q (w 0x11cc00f442b8856 0x10be217801e88e7 0x7a210c421003d 0x11f400f442d885a) (w 0x205e468801e88fb 0x7a429c9dd003d 0x259c00f485993be 0x219e4a4801e90bf)) (q (w 0x7a437c9f9003d 0x24a400f487393de 0x21e64f9801e90eb 0x7a442c9e7003d) (w 0x272400f48899302 0x22364cd801e9117 0x7a447c907003d 0x27ac00f489193ea))) (q (q (w 0x6e00d8482803f 0x120a009c0130905 0x2354241401d803a 0x128c212803e8907) (w 0x216646c8858807f 0x16ca167c4ab059d 0x234c21045b3808a 0x10b6023842c8843)) (q (w 0x214a40bc037102d 0x2364241485391ae 0x21de25588768907 0x219a42fc8c110bd) (w 0x23d44374867917a 0x21ce474887290df 0x21e243ac8b910e9 0x2384442487991da)))))) (q (q (q (q (q (w 0x224e46e89e2910b 0x222a444c8c51111 0x2324446488b919e 0x223e45a888e911b) (w 0x7a448c8f11121 0x1cbc5d0401f91ca 0x226e2978ada912b 0x222a453c3ab15dd)) (q (w 0x273412d825f0036 0x22e64e6825f0026 0x19d400e801303f5 0x2346149828d0cd2) (w 0x4c469c01b1125 0x23564fe825b04be 0x186a46ec13508f9 0xe1230bc6170dae))) (q (q (w 0x1d1c23e88dd061a 0x24a6177832c920f 0xe124a4c2ef065d 0x1d1c48389678616) (w 0x4b41c1454b8a96 0xb74483c3eb012a 0x2c2166c3a1059a 0x1d0c1bf42dd80a6)) (q (w 0xe0a4c0c30507f6 0xe024cdc12d07f2 0x21ba46ec74711ba 0x272637d8bf1042e) (w 0x277617982f50f21 0x277e09987471515 0x2c24f1c6f11485 0x11f24f3c05f0982)))) (q (q (q (w 0x2f3a4f5c30d0616 0x2baa4f7c5d10b4e 0x1ba24f9c30507f6 0x28024fac6f10bb2) (w 0x145c51549f98a2e 0x1d1c2ab4a439466 0xc5452988009517 0x244256dc2ef1292)) (q (w 0x2bae5248a230a32 0x2bbe00f8521111d 0x2c0648c85211465 0x2c1e4d2852111fd) (w 0x2c2e44785191109 0x242a4fcc9f91409 0x72599ca050a42 0x107a59bc25b114a))) (q (q (w 0x1e4a59fc2d706be 0x1ed2210c42110a6 0x49412147938756 0x1a41464125848a) (w 0x189c4a947b58756 0x1a6c3094b4d945a 0x1c1c1964b4f8e1e 0x24741c6892296b7)) (q (w 0x234e00e88d296c7 0x140a42bc2c110ad 0x114c3098b6f8dc6 0x4ac56980f496e7) (w 0x6c00e885e95a7 0x55c06481389707 0x135400e842e8273 0x1414283804709a6))))) (q (q (q (q (w 0x2e2e37186129713 0x2e4e18081df0649 0x2e2a5ccc8810b39 0x1db628285090eda) (w 0x2e2e40d8a531529 0x222a5d0caa70ec5 0x2e9e00e801b0026 0x7400d80131111)) (q (w 0x2ed600d88729753 0x46a5c1c0131705 0x2d5a5e9c04d0316 0x214427a4b578e0a) (w 0x7dc5ea48518ec2 0x307e39a8b5697c3 0x309608385af0a05 0x74009801b1119))) (q (q (w 0x6344994c27933e 0x5e405c810a9893 0x17ba626c343068e 0x26145d44c55839a) (w 0x1cd41e78b569753 0xf5c1ec87a098c3 0x113c342861298e3 0x3096612850898f3)) (q (w 0x2cbe617838b165d 0x31ee01d8039022d 0x104a63ec1cb1901 0x27345d34c81959a) (w 0x234e00988d2974f 0x1d72643cacd0625 0x17ea646c7390cd6 0x1d92653c43d0c5a)))) (q (q (q (w 0x156c27143df87be 0x206c209455b898e 0x2a9655284149953 0x4c00e801b10cd) (w 0x33161e78764996b 0xf7a65ac94d1969 0x2a621efc7350b2a 0x1d82214c4270852)) (q (w 0x1d922cac4a7094a 0x3da663c15f02c2 0x5a408a400b8016 0x216c2284cc98306) (w 0x333628f84fc9997 0x19f633e86eb0eb9 0x276a667c9791472 0x2cba668c7830eee))) (q (q (w 0xbc40c68c31045a 0xf2c2094b2f8716 0x3dc08b4cd3857e 0x1efc21b80030096) (w 0x31ec3d5811f104a 0x31ee3c08a02822f 0x33560c183cd0829 0x2cbc6698c7b022e)) (q (w 0x2a0440d84e50912 0x1aec37f87010f8e 0x30e43fd8a530c4e 0xe2c61787250e42) (w 0x1ddc4c94b2f8a3e 0x6243e3811a99af 0x30bc59787fb009a 0x333428f8cd119ae))))))) (q (q (q (q (q (q (w 0x109c21184e4965f 0x1eec3e5812a99af 0x13923ddc0b501ee 0x170a3e5c4e30912) (w 0x105a66cc4a1094a 0x1ba266dc2bf0796 0x170a66ec42f0862 0x20fc42e84b10b36)) (q (w 0x20fe66d87ab023e 0x166c25888650b85 0x105c4118841103e 0x10dc1e58825104e) (w 0x1c94313822d022e 0x45e0c6851f0236 0x1f1440f8863107d 0x147c08b859b8f8e))) (q (q (w 0x1ddc4794117831a 0x12c2cd811a9047 0x33440c68823022e 0x139438086ff0ab6) (w 0x147c65986bb0f96 0x166e3bb8a12822f 0x1e2c43282530365 0x3b411582290b86)) (q (w 0x1e45f9811b1992 0x5a405b40ed830a 0x10542e1878b06d2 0x192440f886304a6) (w 0x1f043e187c70f8a 0x210434584b101da 0x209c32b88390f1a 0xeec21b875d104a)))) (q (q (q (w 0x1bbc392823f0c4e 0xf3403e8079176e 0x333a03cc51f030a 0x10541c480b78eee) (w 0x46c3e3881f10ae 0xf3403c804b086a 0x61428f859b176e 0x13943e5811719a2)) (q (w 0x1adc35c86bb0dfa 0x335c2ad8cb30d7a 0x2da03cc51f0b36 0x10641c480b7871a) (w 0x33440c6811b045a 0x20843d287250c4e 0x2edc28f8079109a 0x3b63bb8bd880f3))) (q (q (w 0xeec05b407980f2 0x3344163823f0832 0x1f1c40f87250c4e 0x2edc28f818b17a6) (w 0x2cbc666807901da 0x2de313872480f3 0x45e01d80390231 0x223a08cc3cf10ad)) (q (w 0x24620b4c0c901b6 0x2f7400e41858eee 0x1e04651418b83be 0x1e603c81850df6) (w 0x46a0d9c7771389 0x30ca026c04d0312 0x13f40d94229878e 0x2b020d9c9010a3e))))) (q (q (q (q (w 0xc92115c0c901b6 0x20d2129c2fd069a 0x1e40d9436993ba 0x6ce380897a80f3) (w 0x2ed221ac67112e5 0x282433b801d0026 0x1bec38f455b8ce2 0x170e4fe88d28b37)) (q (w 0x19263bb859b1441 0x170a345c18d0829 0x1bac646875d0e76 0x1e3634282808f17) (w 0x2ad46308763142e 0x1e2c1c484151032 0xf3c0c686fb0e6a 0x1e0c3bb89cf1442))) (q (q (w 0x1bac33885d7194e 0x189450d8a1d171e 0x26e4324861f0c4e 0x1e2e2c787648c93) (w 0x24323e0c3bb125d 0x224203cc0790c92 0x284400e80130036 0x207e037849e8c93)) (q (w 0x1e448b8c13143d 0x20965a48a289047 0x1e82413cc3f08a6 0x209c51f48398312) (w 0x28ec2eb84fd0a3e 0x187c3138625146e 0x287c48b851f1046 0x1c545bb407980f2)))) (q (q (q (w 0x209e26986e89047 0x25643bb84fd12b5 0x1e44a788f90a3e 0x27b447387ac907f) (w 0x25943d64841940e 0x3002426c969117e 0x108c27048578bae 0xc0c4464423884e)) (q (w 0x128425285be884f 0x217c064891c8943 0xc940fb81f303c6 0x7a42ec34d05fa) (w 0x218e49980c901b6 0x2472469c16306d9 0x2da21d8c3b30762 0x20dc2b3496587e2))) (q (q (w 0x28b43bd8a388acf 0x2cbe31b85fc906f 0x2da649983b912e1 0x2dde16381890831) (w 0x288242ec6f310b9 0x148437d8a190ef6 0x2ed660987250e3e 0x2f4e1c7839312fd)) (q (w 0x12fc0838c851949 0x140c2e885050dbe 0x23fc48a8b1b0b4a 0x1bec38086fd1232) (w 0x143c64b8cc10df2 0x242c45a87250e3e 0x18525dacbb5121a 0x2f6638b85df042e)))))) (q (q (q (q (q (w 0xf5c2094c018c62 0xb7c0734c13857e 0x22dc49387ac9867 0x31860ad836c924f) (w 0x323606d80c91125 0x1052652c3b3125d 0x215a630c3cd18c2 0x3326379867503e6)) (q (w 0xe544ea89d712c6 0x121c2584ccf871e 0x6342b085c509c2 0x24dc06488788963) (w 0x337e2298c6499b7 0x1dec670ca23145e 0x1114052806499c7 0x117423185a70272))) (q (q (w 0x14ac2298b650d5e 0x1e245f88a2b097a 0x158411f883719c6 0x1bfc37d86f90e96) (w 0x12c408b8c0e814b 0x4e65bb8cd5031a 0x2742258c453187d 0x29460b4c0f99be)) (q (w 0x1cbc30f87210d76 0x147c3138625199e 0x20dc5a48ce2982f 0x3072672c75f0a3e) (w 0x22743d187210d76 0x1cbc2b08ce78ea2 0x13f441b4ce98a3e 0x2943904ceb8a3e)))) (q (q (q (w 0x189c312851f0c3e 0x101a052c83f176a 0x175c39085fb0d76 0x13f444e8a3d0f46) (w 0x33ac37980a50ea2 0x305c32b8ce919ca 0x1894667872f0c3e 0x20fc5da851f0c4e)) (q (w 0x101e2298a22814b 0x1c8260bc6850ec1 0x1dec61f8c971636 0x143c5a885d0999f) (w 0x13f41e784bd1032 0x1e245a8c6fb0232 0x1cbc3a58ccf1232 0x1e3c47d8ce99206))) (q (q (w 0x29448989150bae 0x1894313861f107e 0x13f451c40a5976a 0x336a676c77d0a3e) (w 0xa5c2eb85db005e 0x7cc3c78675195e 0xbe30f82df19da 0x158467383951975)) (q (w 0x28ca1cac51f0e5e 0x1e1c017839509fa 0x189c312851f0efa 0x2a4c66f89a8805f) (w 0x325c27e43958e02 0x1df43c3891919bf 0x20fc5da80a5005e 0x1bfc2298a16805f))))) (q (q (q (q (w 0x13f45108721187e 0x175c676c521014b 0x1e2c5b24cef943a 0x1dec5a88a208f17) (w 0x1e1c5a8c96d139e 0x175c3c78cef1432 0xbc4868a1b143a 0x2ed431286270c3e)) (q (w 0x4e2017c83f0e5e 0x228c3d2882119a6 0x2194250889d0f46 0x158439787511142) (w 0x275c60789da8273 0x8fc1d9813913aa 0x2d8427e86bb0dfe 0x33ac09cc51f0712))) (q (q (w 0x128630f86270c4a 0x1894313861f19c9 0x10ac21e801a981f 0x1abc22e868f005a) (w 0x114c10b861308c6 0x175c25e852b1796 0x2fec47a8a151456 0x1be437d86ff17e2)) (q (w 0x1d2c3c4872119cb 0x4e42508c0f0a3e 0x187c3138625005e 0x8fa09cc83f176a) (w 0xbc09c84a18766 0x23ec5bf8ce88273 0x244c48a85d70f1e 0x189c30f883f0272)))) (q (q (q (w 0x4e60178bb50c4a 0x175c5a88ced1431 0x28742eb878f194a 0xbc09c890d1436) (w 0x2ed431286270c3e 0x17ea017c83f0e5e 0x187c67141398da2 0x33945194b518dfe)) (q (w 0x187c37d8b5116ff 0x32da607c72116a3 0x12c44c44ca58ac2 0x2d8437d86ff1326) (w 0x32944c6898f0bae 0x33ac28f8c0e994b 0x189c312861f194a 0x2c6c61f8918981f))) (q (q (w 0x2c6e28d8b6109fa 0x22a45598a730ea1 0x163c35a8c450d0a 0x143c6608b6513de) (w 0x333c48c84fd079e 0x33a45a888fb0cea 0x242c45a872f1206 0x244425e839305e2)) (q (w 0x189c48985d71636 0x27be30f8625122a 0x27ba559c50f09f9 0x175c58d89110f0e) (w 0x303c47e8913122a 0x27be31286270c3e 0xf3c458850f0f15 0x1cbc4e787fd014a)))))))) (q (q (q (q (q (q (q (w 0x1e1c5108ced1432 0x33b450c877b19ca 0x261c50d8a1d0bae 0x20fc01789ef121a) (w 0x2ed431286270c3e 0x135c18186e8805f 0x114c5f189ba814b 0x147c20685d7187e)) (q (w 0x26e448089bf1382 0x187c3138625005e 0x158453b402f976a 0x1e2e28e8c1c881b) (w 0x1ff608284d515c5 0x27be49080db1119 0x29de49b80db19b5 0x20ea42ec3b110b9))) (q (q (w 0x1914095c12b0f9a 0x2d4322c36b06da 0x176c3c747cd86da 0x2d460f98cae9637) (w 0x31525b2c2b50435 0x31e43b04bb58cbe 0x1c144278ab509ea 0x30765418312981f)) (q (w 0x315638285930ec1 0x197c532889f0e9d 0x1c1c3b2489f976a 0x10aa5dac72907aa) (w 0x70a63cc3070612 0x40455b4ca584ca 0xd441a34cb78e32 0x8643d34ccf85fa)))) (q (q (q (w 0xd541f68343068a 0x336e36187628f4f 0x20d2671c4bd08c9 0xc5a416c03f105a) (w 0xc145a14b3d967a 0xbfc1d283249687 0xf541974ce983ca 0xb9c57e4ceb85de)) (q (w 0x33b60de826695fb 0x33be18681310701 0x22445b6c30b16d9 0x8c59e4cf199de) (w 0x75c18b40218042 0xc5c01284e48047 0x46c3e18a5314ba 0xabc67640218042))) (q (q (w 0x33b63688502967b 0x25f2618c18d1861 0x1052679c399071e 0x2c820c3c3d3030e) (w 0x175c30c4b218c72 0xc041a78ab899eb 0x112c01886049573 0x2a161778a8499ef)) (q (w 0x13b2399c7330f59 0x131427a4cf9899a 0x1cce398873289eb 0x30ec373817d197d) (w 0x42267dc5050a12 0x1424281817b0172 0x1d7436e85fc99fb 0x1c5c10b834a99ff))))) (q (q (q (q (w 0xe6c2094d01860e 0x2e8c1ea8a789a07 0x1b8c36b8bf49a0b 0x342626689e29a0f) (w 0x342e3b782b70811 0x34360148031048d 0x2c5244cc8990ea1 0x73c18a4b158ac2)) (q (w 0x7145d941cf8636 0x343e4ee83149767 0x63c3d64d118f42 0x104c20c818707a2) (w 0xcb411183129a27 0x12342ae88348447 0x1d4268ac7510e9e 0x24a268bc55d0e5a))) (q (q (w 0x184c0ff86851742 0x104a5d0c7070c32 0x208455088070446 0x2a9c199422385de) (w 0x15842e04d198ec6 0x1b1c27c4d1b8a3a 0x1db2078c0f1161e 0x5ec08444f988a6)) (q (w 0x1b1e29d85668213 0x29742b08b130f15 0x63420c476d94e6 0x1cac32d874e9627) (w 0x347e17783129a3b 0x1c7a097c12f0aad 0x348e37e8d218c4a 0x32da5bec6f116f9)))) (q (q (q (w 0x18ac6324cb788a6 0x2f2c5b2828098cb 0x18844e04d258bae 0x34a60ca80949a4f) (w 0x26ea590c6eb1641 0xb6c5ee4d2b9796 0x34be30f82809a5b 0x250c22982130c2d)) (q (w 0x34bc2eb89bf0c4e 0x26ec4ca89c50d2a 0x1bfc38086fb1382 0x34c630f87210dfa) (w 0x34ce34785dd0c29 0x34d617283590485 0x34de34785dd0501 0x1d72694c1a31a51))) (q (q (w 0x17d269cc5830cee 0x1bac2fd45f583a2 0x34f63158d3b8bae 0x140a69fc1c90f21) (w 0x1e826a0c5a50e22 0x2bfc18d4d438fae 0x293257fc4ed0866 0x3f40934d4586ae)) (q (w 0x7fc1224d4786ae 0x206c5298c629a93 0x2c661ab8b1898c7 0x2b723d3c7170f4d) (w 0x14843904d4b90d6 0x1c642948ab69a9b 0x3f41a44d4f8202 0xb8c16883ed012a)))))) (q (q (q (q (q (w 0x19643a7434986be 0x19a43554d518e56 0x120c1878cdc8d57 0x2502187c01b0026) (w 0x38a6a9c95f0396 0xc3a6aac01b0026 0x78c570430f803a 0x1c444134ae18de6)) (q (w 0xacc0e14d578e82 0x1d1c3244d598562 0x114c30d4d5b8e7a 0xd0230dc7150c6a) (w 0x1b0c3a9434195f6 0x2bee5298a730626 0x7bc0ee842d0c31 0xc245fe4d5d8bae))) (q (q (w 0x90c054824697fb 0x3c00c81fa8153 0x357e183842c83f7 0x1d426b0c02d0899) (w 0xa40934d638ac2 0xc1c10b83469acb 0x42e0b9810a9acf 0x92a6b4c0610495)) (q (w 0x358422e4d6b80c6 0x358623884a90956 0x35b602080450491 0x10aa6b7c2b104cd) (w 0x11826b8c4ed019a 0x34a420f4d7388a6 0xe6c56e4d758746 0x21cc06489349aef)))) (q (q (q (w 0x2b961808ae49af3 0x35ee0ed81eb10dd 0x16c6bec1ef0495 0xf5c34387629aff) (w 0x2ab428146878e06 0x99a556c4530502 0x25448381731782 0x82c6ba82d705c6)) (q (w 0xe8c1a28343041e 0xfb20b9c30507ce 0x35b41a1824900c2 0x42e060810a920f) (w 0x17ea5e0c213068d 0x111422f4d6d8cae 0x2e41a24d7580b6 0x2f7e1838bde9b03))) (q (q (w 0x9226c1c1e70495 0xd0a6c2c2430056 0xd1a6c3c20f0802 0x1b026c4c043008a) (w 0x1ba2360ca5d14e6 0x36c6bc44d989b2 0xe644814d8b926a 0xd0a6c6c91711fa)) (q (w 0x34520bcc34702f2 0x4142864d159aa2 0x83430a4d8f89aa 0x1b9c2814d918bbe) (w 0xcc05c84309b27 0xfdc1a14d9589da 0x2526cbc305041e 0x366637283ed197e))))) (q (q (q (q (w 0x2ee267ac62f19e9 0x366e2208bb98c76 0x1b5c1098635120d 0x18ec5d249078dca) (w 0x164c2c8882c974b 0x18d44838ad68b23 0xb446cc482d8426 0x114c416861905c6)) (q (w 0xb4631a87170426 0xd0a171c7190215 0x33d2416c3e7060a 0x17f2483c2130e2e) (w 0xe126ccc6d70d96 0x3c24088dd1ade 0x4d609a830d0032 0x23760be854d0b5d))) (q (q (w 0x2c424f813f026d 0x9fc13c82830702 0x19c00780350056 0x15841cc8c5e80cf) (w 0x6c437413f8a3a 0x1d5213fca15003a 0x29a408a4d6f9506 0x367e3388b7c9b3b)) (q (w 0xe126d0c0ab00c9 0x6f410e4da384be 0x338e29b8ce29b4b 0x9fe50a801304fd) (w 0x21da167c047059d 0x1d146ad4877808e 0x2e0e4b58b829ab7 0x10d25a7c5dd169d)))) (q (q (q (w 0x3440b444358cf2 0x323606f8c8c82d3 0x34da69ec6711a79 0x1c646c74d378c62) (w 0x2ff638c8bfc9b1f 0x30124e4c9c917f5 0x175c6534c058ce6 0x32961858ca4994f)) (q (w 0x361a5fac71917e9 0x18ec6bf4d878e26 0x35d631d8d749aff 0x366a6b0cd6115d9) (w 0x1d1c09a4d9b8de2 0x369e37f8b4a826b 0x33fa692c62d1a49 0x19ec6964cff8dd6))) (q (q (w 0x35763178d5c9a5b 0x2bd25d6c52f1759 0xc2c59b4af59b12 0x309638c8c24966f) (w 0x2fea493c92b124d 0xeac6784395872a 0x2ae600c8ab899e3 0x5ca27cc70f09f1)) (q (w 0x1bd46b8417386a6 0x36563718d949ae3 0xb422c8c4a50b21 0x205c21042d186a6) (w 0x205e38288508843 0x3c20c5c3b90315 0x1c5455640f18e1a 0x2842438c1090a3))))))) (q (q (q (q (q (q (w 0x129c01d85c10b7e 0x2d5c15384f702ce 0x1e8c27088a110ca 0x13143828593113a) (w 0x2ad462a8511109e 0x15843948751112e 0x12ac25786168143 0x16fe2f08ca489ef)) (q (w 0x2eb209ac0150269 0x1bf41ca45c18e32 0x2ab600b8ab8872b 0x164255cc6cf1b29) (w 0x1b8c09c4425884a 0x16460998a8a8273 0x97c334868f0ca9 0x19ec33486489517))) (q (q (w 0x31563838cea975b 0xc2c2ef81d9189d 0x2e165c28190989f 0x329633986650c91) (w 0x337423f847d0e91 0x70c158840899d7 0xc6a6cac1790686 0x36ae1cc8da994a6)) (q (w 0x1d4432e855d0f59 0x36b63948d511746 0x2f746d7c4bb00cd 0x96c46a88930cf6) (w 0x229c677837f0266 0x56462d83ab0702 0x2ebc176892f0e86 0x2eac18989a11372)))) (q (q (q (w 0x27f44fd88db150a 0x36c651081d1078e 0x96c46a8daf1125 0x33bc1bf81330f26) (w 0xeac62d8381114e 0x26e44d083050e86 0x1eb40ac83cd07a6 0x195c32e855d125e)) (q (w 0x22746a8874f0ea2 0xb044b68db114b2 0x2c4c5bb82b9057e 0x27ec46d8dab1036) (w 0xe641e389e113fa 0x170a6d8ca2103a2 0x964563825f1b5e 0x7ee12d81fb1126))) (q (q (w 0x7ec6d7c67b17b9 0xdfc1c081330b86 0xc1449783ab0ca6 0xf1c0ac83d31342) (w 0x158c3aa41fb8622 0x25b40fd87ad0cba 0x2ddc15c82bf0582 0x296440e889d1626)) (q (w 0x1cac39683131372 0x236c36187270e5e 0xe6411089e113f6 0xc6a0fdc1d10bc6) (w 0x32646d642bf9542 0x206c1eb83d916ee 0x7440fd8dab1b62 0xe644f089fb11b6))))) (q (q (q (q (w 0x36b61cc831a83f7 0x36c651c83d5134d 0x36ce08f87bf01ed 0x17226dac52109f9) (w 0x193c45245c989aa 0x1d1c09983808c9f 0xc645418752914b 0x19942fe43198e5e)) (q (w 0x259e3a289668ea7 0x1c8a541c1bb03f1 0x22026dbc62717e2 0xdd44d04db98106) (w 0x1d9415387609b77 0x109e18084269b7b 0x2d826dfc06d052d 0x2c1c3904dc18dfa))) (q (q (w 0x2d844d080d3160f 0x370e3c389a517f6 0x326a6e2c2f11521 0x4cc0ab4c9b8a3e) (w 0x370e3be8dc29b8f 0xc6c52c889d15b9 0x372e13289669b93 0x2e8a6e6ca6510f5)) (q (w 0xfa41c14dcf983a 0x1b8c3688bec87d3 0x1d1c4f58b5c97db 0xc525aec3ab0266) (w 0x2e1e5298a73170e 0x1d3a6e8c3db16b5 0x2b345424dd38d6e 0x15fc2764a858826)))) (q (q (q (w 0x299c18d4dd58876 0x37660a184ec9baf 0x23426edc67f0039 0x72468c2930cf6) (w 0x252337c6810cde 0x17844b38d5902ea 0x31443da806f003a 0x2d741d5830b03b2)) (q (w 0x1ed612d80170022 0x356415b828b0ca9 0x1d140ba88a70816 0xfac1fe85e112ce) (w 0xc2c0378069003a 0x5c0088b5d0756 0xbbc587428b84b6 0x274c1cc8a84856f))) (q (q (w 0x28b44a9898b134a 0x2a163368dda8bc3 0x55c4b3857f0039 0x5c0088b5d0756) (w 0x1ca45ab4ddb84b6 0x78433f860296af 0x1ed63da88d08c07 0x5c0088b5d179e)) (q (w 0xdfc1c281750516 0x3776185825b0756 0x26ac51b8bf71475 0x2bec40d4ddf92b2) (w 0x263a57dc3990826 0x26344bd893f17ee 0xa5257dcddf15f6 0x1742542c1e1150a)))))) (q (q (q (q (q (w 0xa243da4bf78aee 0x2d7412d828b01be 0x1ed61d580170022 0x1ed46ed83771bb9) (w 0x2d523dac0df0516 0x2d5600b8c5105b2 0x4b45aa80df11a1 0x2cdc037825b0706)) (q (w 0x5c0088b5d0f6a 0xe0c0968bcf0756 0x96c00b83ab0f6a 0x313e1068c4e8f6b) (w 0xeac037828b166d 0xa2e00b801116ba 0xe0a59bc399132d 0x190c4d54c239846))) (q (q (w 0x1cf46ee4c51946e 0xa2c1d5829503be 0x266c6284ddb84b6 0x7646ed8959179e) (w 0xa2c54282950526 0x5c0088b5d04b6 0x19bc5d64c518756 0x5c0088b5d18a2)) (q (w 0x315e62b876498a3 0x376e36286b90659 0x23426efc49b02ad 0x313c145828d03be) (w 0x445ae825b059a 0x286a6f0c3ab002e 0x23426f1c94f0c4e 0x5c0088b5d0516)))) (q (q (q (w 0x70c0ef83ab189e 0xc2c12d85df042e 0x5c12d899b179e 0x320418d4de58756) (w 0x51c4e74de78732 0x7140ab8de71bd3 0xe0c14a83c70512 0x2f3c00e812d0cf6)) (q (w 0x377446887450572 0x5c0088b5d0756 0x31443da828b04b6 0x1ed66f08c4f0622) (w 0x2964532889d178d 0x1af419548d18ff2 0x19a400e432b8666 0xcce00b801116ba))) (q (q (w 0x4b41998bcf0525 0x96c145801d12ce 0xeac00b801116ba 0x183421287648667) (w 0x2f0c3ee886d156a 0x1c0c2ea86230406 0xe645c38ca8884b 0x264c32c84248c1b)) (q (w 0x18344c7897b131a 0x1096110874b15f6 0x275c4cb82ef1555 0x1784212897f13aa) (w 0xddc0ab85590af2 0x77c6ee87270e86 0x96c1458a85038a 0x31441d5801116ba))))) (q (q (q (w 0xf1c1108333090a 0xdde00b82890572 0xddc212c67b0529 0xccc1d5825b0516) (w 0x96c1458b1086ef 0x308a242c3330756 0xeac00b848506ee 0x2f3c588437784b6)) (q (w 0xa2c1c1812d090b 0xccc1d5801704b6 0x183612d8b108bc3 0x104c3eecacd14c1) (w 0xa540ef893f0732 0xf1c4a289410cf6 0xccc1bb860d0572 0xeac145825b18a2))) (q (q (w 0x4b46ef43778bc2 0xddc0ec8b55052a 0xa2c2f0860d0512 0xccc1d5801704b6) (w 0xddc1668b1086ef 0xeac00b825b0516 0x266c24243778666 0x96c145833306ee)) (q (w 0x10921bbc3ab002e 0x2cb44bd442583be 0x96c1458333084a 0xddc3da8de50756) (w 0xbc3 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,1744450650320982405170890815881220),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1008895386771816544),(16,217903139613398485610763853829),(17,1387164214124494853),(19,15827612679809471152133),(23,66498742336053757865033769),(31,21878194247),(38,10330573033781437079569),(39,1188963496839159812),(40,23575750763100529028571140),(50,756688309946753156),(51,22838394147670992534588661047346903572227323732101),(60,8117522257817988202537),(65,14942214005766452543494),(80,4686035998007800537148),(82,75566940623001157109194899),(84,8560118005452542083217),(91,6778716201),(115,435807185773713844138603446325),(116,954862088123285650),(118,16979574880),(120,846844682090599979304085807129),(122,10256777031044749778962),(123,10256777044239291965458),(132,1004402782663532690),(133,117658147291287),(139,1261056276323049479),(140,11806488200064876781609),(143,14794640053176776130566),(146,8560081976655523119257),(148,70126220906306276112539801),(149,262470492037476332791312637970),(151,75566055071195379098968221),(154,986391685037916307),(156,1062977070777917636),(159,4612122914324849532953),(163,995364242830393397),(180,99516675235864),(182,6936768500367971164203),(185,609128766129402734851728318598),(188,9076626847213796245663),(194,139098422493208),(195,11806353092076122857503),(197,4787228088294237820824163638861981),(217,100067638698036),(231,119997251088371914985775110),(253,35227077439593934576872123788106735641),(259,10847144907794660253730),(269,819750800968704162),(270,1035923583082487970),(271,1035927981531652258),(273,1072091739731173935371474346025),(276,9076622340863509913639),(277,837769047366148154),(280,11400556238304780271652),(285,563003285439946788),(287,156),(297,9002880406064719110308),(319,1144042962843959422),(320,1071984270166999255),(322,139653010940059),(323,1144045712696983726),(324,927846538478362758),(325,7600900826617349382285),(347,11437373172956055117849),(351,238048294379556),(358,510089633756252594936701231238),(359,15436792007),(360,69823399110544168339185798),(362,927847637989965958),(366,62870636635070970534658181),(369,1112489723677573271),(391,41543364945226588714589561438342660276),(396,37782916774041237999493156),(405,1396149973036613654),(409,7600977395508267212957),(416,855785096552431766),(420,4989982852131919602931171549454470),(436,2150158270771006118239079124484100),(442,8523620437),(443,8486430118245580431517),(446,74356870862036485904154771),(449,855787295844155546),(458,127558718242935),(472,106115557138476),(481,9003002020299303198916),(495,14093884494344469569567),(500,7121289991997915218074),(501,7600927858112328761478),(502,7600927858112060326022),(505,1008928926708973726),(506,3137917),(510,9408767324131020636294),(511,720951),(514,3383611),(515,1040454672580345942),(518,309521885637894506920878243865),(528,3286111874179291240596150509764612),(529,1531274456747122755),(530,61964385046268111714803852),(531,819754649997312054),(532,1860053724232704050),(533,887298196832829572),(534,109412279795844),(535,950348591616016516),(536,1022406185653944452),(538,139104126533676),(539,1459221259950268420),(540,1459221260487139332),(550,1026937276964839556),(552,12913153249393756520478),(554,1144036915530088606),(567,14942340130748496445506),(569,923326993851793540),(574,986377388634980484),(575,1058434982672908420),(577,128657491853447),(578,510093260570586910923062083718),(583,128452353245149422426816524),(590,37783433282890696774795324),(592,12953559221),(600,1148545463832297687),(609,2498849),(613,15052948535398095282194),(620,5071211541165059919798140304507026),(627,837765198806908986),(634,103367511432038939215175750),(635,127558852665510),(636,9408884439713511563414),(638,1040472),(640,3121463),(642,999917878962077846),(645,8302007728899599098009),(675,64877964754985),(677,66801232054392092378579076),(685,1139541013557887076),(691,262472305979671137239970709570),(708,1135030266232471708),(709,6494033124652764831889),(710,9076870068535266418886),(712,8191345281055680061597),(714,1720444884832141391),(717,1040488),(718,1648378493627318318),(727,1144037465621479582),(728,123159665344601),(729,126456052408487),(735,1058448727910678691),(736,1040449725516931225),(737,1053962173800874068),(739,7919673385),(740,9076798002144061104275),(742,11806488200064943972400),(743,8781713156156256133296),(752,7600900826617349382248),(758,1004400035360940166),(760,257522057164172482776318492708),(762,107598382910851808959569961),(767,3547451),(769,73752924623208766164541603),(770,1062977070777794724),(779,1071984270166769830),(781,1071983719336976550),(801,6778445865),(802,28683330126454147512456834814838543505086860214290),(804,1135035763589218428),(807,8744815141316982169778),(808,9076798003793396162758),(809,8670825501389309190301),(817,269902968788186869195566759980),(823,9335119974269313196195),(830,9335178527112722612397),(835,14093884496543895527471),(836,1648386740300103726),(837,11806353092076257116185),(838,1031423831812915353),(846,7969822195093433688214),(848,127008962683044),(853,8670816488142069334179),(855,9076811514592278274246),(857,1144045712361414830),(864,126035128795223068785541180),(867,262472306053471624333691027522),(868,15938536383717355175986),(901,11437445230550093021225),(909,2023512),(921,2576170576490284032236265043787782),(937,9003069581441411858596),(939,139105067114622),(947,1720444884026638398),(948,134705677983913),(950,15385147560759206051865),(965,12544348973407935283225),(966,1044962122311327855),(967,1044961022799421613),(968,14647012050793696116740),(969,71333523232275341860118673),(970,14794766178158820032578),(971,15089733908562725355524),(972,15089787958356128956422),(973,26599504284294885283332128),(974,11400650838089163898940),(975,3481897),(976,14610172612439680614406),(977,3449173),(978,3547417),(979,571990564950823309456392192134),(981,14351918195407746891782),(982,2150158270771006118235229424582662),(983,15385134061506068627506),(984,8560158545546373832840),(985,15532708014095745040434),(986,69823066983571452188663861),(987,3481959),(988,3186967),(989,3320801272524500590615),(990,3252503),(992,1139527266642337876),(994,3449113),(995,3514649),(996,16980598910),(997,1531272257522516045),(998,28683330126454147512456834814838543505086860214295),(1000,5704704025),(1001,3318049),(1002,3514711),(1003,3252519),(1005,3350823),(1006,176475643240501),(1008,2531625),(1009,3547433),(1010,3350827),(1011,3481901),(1012,193133457167108237248782532614),(1014,1013431976714305689),(1016,3350833),(1018,18135842874288826065534984),(1019,1031425481348817032),(1022,1040450275608289427),(1023,843864),(1025,3449143),(1027,3547447),(1028,1396185707433091094),(1029,3416379),(1031,6899911046515867852950),(1034,3350847),(1035,314473646274691918979631038534),(1039,71334740861516989100040349),(1040,3547457),(1041,1040453574143393942),(1042,138552827412568),(1043,75566940623001157109473458),(1044,3252549),(1046,9076667381809868628134),(1048,8449410519962276364451),(1049,33551602663466231138893870),(1050,14610298737421724516418),(1051,125352782102624),(1052,980472087565787576298069237766),(1053,15053020595190753755202),(1054,14499618272979467206722),(1055,8117522257819062173820),(1056,564532698138107373520033136656),(1057,3252585),(1059,9298167914030587977789),(1060,68725651234869),(1061,9224218816401341014189),(1062,425883413369146834369548369936),(1063,3383639),(1064,63475342889754390547310885662106796150),(1065,89070240825423),(1067,1099008066954502308),(1068,113810326306948),(1070,1031430429822328876),(1071,774708206148550700),(1073,123157450342496),(1074,3514721),(1075,756693807639068712),(1076,3416421),(1077,14056905430107817787428),(1078,3383655),(1079,1144003375592931454),(1081,1026909785281298532),(1082,89070912028804),(1083,128107467563177),(1084,1035916984536039526),(1085,1603340847884836900),(1087,71032730632416633300484259),(1090,963859390498111574),(1091,9335110950025413558412),(1092,810737003167514676),(1093,864780198695960640),(1094,819744202422255670),(1095,729666712316706840),(1096,1134996176338190460),(1097,954852191243370580),(1098,563009331009069092),(1100,309521885637935054162676383776),(1101,1144032516946206839),(1103,309521885896220999688657412137),(1106,8080529691580627828893),(1107,619032286222306828269533659270),(1116,65893984305373307922112576),(1126,510088726951234441669277515834),(1128,93394131737694472273100836),(1129,777463219196383572383053897751),(1130,65894279507321682803384404),(1134,1144037465621422271),(1155,1040457421293019305),(1171,47152018080079915230937104),(1172,11437512784544503603238),(1174,8560320698775009304709),(1188,11437512784544503603222),(1202,9408708773487305965718),(1216,1148521271623344298),(1241,1053966022695403578),(1243,1053966022695256104),(1252,1144006124372000887),(1262,14647012061241271173124),(1263,986394433817075869),(1265,1031445275444158674),(1267,792721505616273548),(1269,986391134744920196),(1271,819754648856576054),(1273,1148520721598988442),(1274,75566940582470409327886514),(1276,123159665303641),(1312,139652272169086),(1313,1144037465016746073),(1314,73752924596187718491054169),(1315,1044952224827121797),(1316,117657945514073),(1317,52594619603403980974112900),(1318,8523224525002375504008),(1319,8301962670360853979270),(1320,584365431650461100515561529484),(1321,3416373),(1322,7919689829),(1323,1711436585125773371),(1324,3449141),(1325,1135036313546424476),(1326,3416405),(1327,7600927850414807957638),(1328,169328817659957),(1329,1387141674538803236),(1330,3481957),(1331,2924853),(1332,2629913),(1333,3383607),(1334,2629943),(1335,11843341154166113714214),(1336,852071),(1337,3416445),(1338,3121473),(1339,126455985225830),(1340,1715907196317302816),(1341,101166412513425),(1342,584378427639960483573290868876),(1343,169333179768885),(1344,3514709),(1345,8375632551966338752644),(1346,567042432050778493411266945164),(1347,8560118005452541993105),(1348,9003056068993060544676),(1349,9224430509775969018029),(1350,843877),(1351,11363649245956354228269),(1352,11363757354887399489581),(1353,14362787959),(1354,11363464594523139973161),(1355,10330793722806957973526),(1356,15237560108916392214578),(1357,8301962670360853946502),(1358,8560329700476840099990),(1359,9076798002144061595846),(1360,3547445),(1361,8191327264457341984921),(1362,1724914395572043808),(1363,3137847),(1364,76473782561670215822180509),(1366,74356833937021490886369432),(1367,9039949558238112309417),(1368,9076870067985375895718),(1369,1777791),(1370,3383679),(1371,9076770979996407218326),(1372,68614657803417266240544902),(1373,70126110225840184721735812),(1374,134702322122836),(1375,945824577910340330971661320231),(1376,837758600931737658),(1377,73752924596188818204934349),(1378,1777782),(1379,954858789118541908),(1380,7919558741),(1381,1044958823105216648),(1382,2629941),(1383,8449401514412490408072),(1384,97318120980524),(1385,27204003916432668312657938),(1386,7859141725702904266888),(1387,9076843046387410722982),(1388,8449631219982644854916),(1389,4353710857561391407126),(1390,14020097521898190503981),(1391,606652885829453025520542392454),(1392,1031427681110368419),(1393,1040450275608510614),(1394,9002857885867424686243),(1395,4706083584322330994628697533776004),(1396,7600927850414539522182),(1397,123159664853081),(1398,127557846032520),(1399,8264871011734195830873),(1400,4989982851225225242723798423306374),(1401,7121271975400382447766),(1402,609128765797343324377130909840),(1403,7748452466112061082368607945441398),(1404,7010591510957722460310),(1406,927838841360072838),(1407,332152148266247925844697762570082508513316),(1408,1144037460855996505),(1409,70125667260751747770007684),(1410,107602884474902175663259684),(1411,1008906382290632758),(1412,9076626847213192241302),(1413,7895936130260004798553),(1414,1044961022799683748),(1415,11437373172956055093273),(1417,11806353092076122800153),(1418,37783433305408694911647804),(1419,1711436584052031547),(1420,70126220757662197494259848),(1421,1044961019779457187),(1422,9408668240540568117398),(1423,8560118012050081652872),(1424,1139536614974103716),(1425,1071984268623085677),(1426,176475643224100),(1427,109412682227752),(1428,76473561146694288360775853),(1429,9003074085041173471428),(1430,852023),(1431,1099008066820260004),(1432,70126146975189502417723528),(1433,123159195091033),(1434,8301863581822666064008),(1435,7084369448160220069941),(1436,1135001668459929653),(1437,9297843596031196307480),(1438,128654404575399),(1439,58337681405925716353351833),(1440,74355727132375419045830806),(1441,9076667381809868628118),(1442,8560118009301034098824),(1443,837764093053476917),(1444,720983),(1445,7919640663),(1446,1026943871617933408),(1447,1148547113166889158),(1448,1044961020786155693),(1449,77078097640791172657332374),(1451,14093884498192760496190),(1452,138001259675772),(1453,11437553316941149913126),(1454,66195588485396870957416580),(1455,9261373532570816012438),(1456,7919640661),(1457,837764099160416317),(1458,1076460377775333538),(1459,1139541010738348096),(1460,1008910232527306796),(1461,9297996750854388424749),(1462,9224227824150619988131),(1463,9076820523440800456902),(1464,1044962122311327910),(1465,74357719601440902033899735),(1466,9003074085041038721187),(1467,11806208974137992618001),(1468,7932955736791659724950),(1469,1044961021926940841),(1470,1062977070778040533),(1471,9371990950460540248160),(1472,75564800543959785789448349),(1473,1053962173263740972),(1474,237708063293524588112805756934),(1475,1878069770264739893),(1476,4990052185540049432698621602742404),(1477,11843079940439588315177),(1478,725165861937872960),(1479,139102448779348),(1480,1607818055877279780),(1481,9002857885867424719011),(1482,1720444882952634419),(1483,94905362591999278646181930),(1484,1819515279467397166),(1485,8670825501939333521581),(1486,1391681012522385468),(1487,37783433354932895502188580),(1488,40878466961410820043467013833714229301),(1489,1711437685778645052),(1490,1031425481080356997),(1491,1053962173263904832),(1492,1053962173263806516),(1493,1387144423317872676),(1494,1135037412856406140),(1495,2555776747748960717202868393869318),(1496,77078097843478997297979561),(1497,1044961019241734181),(1498,14093884498192558989367),(1499,139105066270805),(1500,9003074086690306425001),(1501,1099007517265797316),(1502,11363757328498919055396),(1503,6510256183),(1504,74357461130824696754151574),(1506,1711436585126092860),(1507,940942028867007175288410308644),(1508,1112505668474814553),(1509,127008962699430),(1510,74356870835014338048475289),(1511,927838841628508294),(1512,1387141124380270633),(1513,864790092890742843),(1514,9003056068993060470917),(1515,121504423960629),(1516,1071984270166646947),(1517,1026926276076109865),(1518,71334187369106840803901597),(1519,9076653869361651851427),(1520,9003056068993060610181),(1521,712789),(1522,74356870862036485904154777),(1523,257522057164172485525500239908),(1524,169335864074290),(1525,74356870862035935812722841),(1526,1062975420302172324),(1527,1130533264211386532),(1528,17047535735),(1529,10330613577174810304534),(1530,7969961829224420925593),(1531,68010268680586249578479773),(1532,6980042807),(1533,17047142519),(1534,968375087236694163),(1535,139650124685438),(1536,130857387352227),(1537,8449478083853298319529),(1538,134155788370125),(1539,74357461157846844609806505),(1540,1053944579265757355),(1541,64878099079256),(1542,76472122102469014796402845),(1543,562187348620351752458918858299258488676434),(1544,24483625881570601938845702),(1545,11806488200064943906857),(1546,139652272398462),(1547,14094388902452215595102),(1548,11363757329598632009764),(1549,9076793500193768792262),(1550,1715904446934171684),(1551,14093884482798926413883),(1552,73751374907537796214587549),(1554,628941247846624910751009652919),(1555,1053962173263822902),(1556,1711436585125814331),(1557,1711436584052023349),(1558,11437512780696078565398),(1559,169329153237045),(1560,240186059693377558900690329608),(1561,477897147109416773485173669941),(1562,1711498158918041660),(1563,9371810749850529013813),(1564,4390739469092807737397),(1565,5152341173534668555024111376777366),(1566,77078245471474781429055651),(1567,1148545463832297670),(1568,8154447273364238590130),(1569,8560118009301034123417),(1570,14093884498194169839678),(1571,574461911225529120721575534728),(1572,1008892082800304153),(1573,9076843046387410395302),(1574,74356833941526190629372056),(1575,1040434329870999715),(1576,7600900826617349382268),(1577,76473265998789109007851653),(1578,11437553318590417379350),(1579,63475626806347315724374178415581315095),(1580,963875881293094976),(1581,855784546460819582),(1582,1391682112235208764),(1583,563000536862261301),(1584,792376530320781445275872280607),(1585,176477522329653),(1586,140203236565190),(1587,4612235508163488948274),(1588,123158255353952),(1589,1891642144012861500),(1590,140202765713472),(1591,1711436584052260924),(1592,119688341966159519812812806),(1593,4612100397975174750249),(1594,6980165720),(1595,6980116565),(1596,887309743919513732),(1597,16979329103),(1598,1026915276597567525),(1599,105565330800704),(1600,1391648023146627120),(1601,65289927187904618030112904),(1602,9408767324130752200838),(1603,1445688469291941924),(1604,11363464595622852927529),(1605,1026913077574344741),(1606,99516675235924),(1607,8560284664479895568580),(1608,1044956624082018502),(1609,14094388937636923261046),(1610,123159664336981),(1611,123155503587413),(1612,209460992057380),(1613,139650191237145),(1614,12214919256),(1615,100067101573164),(1616,6936768500367971418221),(1617,123155503824981),(1618,1135037413594972284),(1619,1099008066954502349),(1621,1040453574210543766),(1622,1711437685778513980),(1623,1044961020786090148),(1624,1031432078418542697),(1625,7919542297),(1626,1053962173263708200),(1627,8523368657785120546969),(1628,75566940623001156505100451),(1629,139649520173100),(1630,4612235508163488948260),(1631,7932955736791659724959),(1632,117657945448533),(1633,1908824),(1634,115457101795695840444555323),(1635,14093884496544901898271),(1636,127008962420909),(1637,14462679751585358856222),(1638,8523522073),(1639,9076622342513851834518),(1640,16979574848),(1641,11806208974139200757801),(1642,11806208974139200626713),(1643,186922882998339),(1644,1585320401054588960),(1645,14093884494345342009395),(1646,619044377583409274917980520580),(1647,123155503898709),(1648,77077581321130277935513686),(1649,1044958821762670728),(1650,1144041864070701175),(1651,37783433305410894136254524),(1652,9002853382267797348521),(1653,42208100642531449852036821725117202564),(1654,9076901588234093125830),(1655,9224227824150619857043),(1656,623997344674162589130818617468),(1657,837768495126552637),(1658,9076838541686392299686),(1659,1062977070777933957),(1660,9003002018649968648388),(1661,42207978893596004802757520400305283222),(1662,74356907868128918665347224),(1663,76473265998789108605354148),(1664,1040435979809480854),(1665,11806479192865823391789),(1666,38388006945207401595723808),(1667,8375794705194437501081),(1668,1031445275444175061),(1669,1076465876877131934),(1670,1044936279962468485),(1671,119997251088371914985488388),(1672,51176860029094566965616109320518287364),(1673,3568263527607189239452275158109090302256349190),(1674,8032775075259351700320075597234236),(1675,1711436584387829820),(1676,314473646569911867457222787094),(1677,106390084249006641368006681),(1678,1711436585058664493),(1679,1387141674270367780),(1680,7919689769),(1681,843817),(1682,8523427204578195865762),(1683,1035930175923855418),(1684,7600927848764735201414),(1685,8523427188634202849338),(1686,7564011842069960360093),(1687,1071983720075550825),(1688,102261628534842),(1689,1108014716520554662),(1690,8560158544446459527332),(1691,15772475607),(1692,9335178535358053187741),(1693,9335115478367945400516),(1694,139103724937412),(1695,982954919004746136508650536964),(1696,9408852906269715611846),(1697,10883930309550351187974),(1698,8523220017553987543176),(1699,65288746528717261757423752),(1700,8560081976655388672039),(1701,2576175537318417996189787459264548),(1702,7919640601),(1703,968391031162069145),(1704,1711436585059000380),(1705,6715389554328785559589),(1706,70730204155725629590044824),(1707,9408938480160462266546),(1708,8338788606713825362083),(1709,138002401026172),(1710,74357461333478982599090322),(1711,896316943174353028),(1712,1044960472372773071),(1713,14020088513049400090684),(1714,7969822190145161576581),(1715,9076838516946373992598),(1716,8560118009301034107025),(1717,8560118009301034107033),(1718,9003056068993060733037),(1719,1391681011582730300),(1720,544758907139085341769740632196),(1721,8560329700476840345736),(1722,1031438677166071941),(1723,14020097521898190544941),(1724,1026920231715504228),(1725,9371761233896812986494),(1726,70126146975193350909526149),(1727,1031425481550143621),(1728,9076653869361651925139),(1729,70124486732196270763475077),(1730,8560118009301034123397),(1731,9408668240540568248489),(1732,1107986675685277831),(1733,125356473598052),(1734,9298023803244316696600),(1735,999917328065290387),(1736,9076870068535265927331),(1737,9076798002144061472947),(1738,345767763136843860664083333211401401696419),(1739,9076640358562769789097),(1740,1112518865903722660),(1741,1062978720045375657),(1742,1445703861045239830),(1743,1139538264443338965),(1744,941344691298836612),(1745,75566534542408513138040986),(1746,1035923583283822759),(1747,794711),(1748,229252201357348),(1749,1878069768452743204),(1750,1387177409069359140),(1751,7564011843719496237213),(1752,9371972910221762240575),(1753,1744480360882367976155257424183302),(1754,8523620377),(1755,1144040755968016425),(1756,13540261456164526620678),(1757,954863185084293174),(1758,14093884496544902397999),(1759,71333560125763489279221893),(1760,6913007701),(1761,106115087179830),(1762,11363757354887802167341),(1763,66499000599488434414002316),(1764,38388006913679454955216932),(1765,1058449279075770522),(1766,1914089222173401124),(1767,38388006945204652346851364),(1768,11437553315291882471462),(1769,1711436585864364092),(1770,9002984002601856114845),(1771,196266852524068),(1772,73752444949314404688830619),(1773,1396170314471628838),(1777,1026937274548166740),(1780,8154415749262129758261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480546,get4 s2480546 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480546 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18364c68627127d 0xa2c54285e1084a 0x5c0088b5d04b6 0x1ed462783330756) (w 0x29d456e428b86ee 0x252199c39b1a06 0x721bbc1791b2e 0x1432212c5830ae2)) (q (w 0x143c6b045e18dc6 0x259e6da890a8f6b 0x266e2e68a751745 0x18c4fe851f1215) (w 0x29d637e8721161a 0x187c5384a85848a 0x2bee31984f69557 0x2952588ca8d141a))) (q (q (w 0x2e442f74b558e06 0x2d765508baa8bdf 0x1fe25c8c34f0649 0x2a342ad4bc39b9a) (w 0x2bec506847908f6 0x27f4220845c8ab7 0x1c8428785131847 0x1172654c4ab0952)) (q (w 0x2a1439085f90a1e 0x2834542c4ab0952 0x1be436b863915f6 0x2ccc3904d618d5a) (w 0x2bb43718a749b9b 0x1c84500850f0a06 0x12ac25686fd1952 0x358431c8afb141a)))) (q (q (q (w 0x29d623d84710d06 0x1bf431c86ad1509 0x29d42fb8afb141a 0x11ec238855b0d06) (w 0x17de2eb8ba08ab7 0x29d617783d516b5 0x28146da8d6b1215 0x2a163be8a150f0e)) (q (w 0x2bee5068213133d 0x18c22f85f91509 0x12a46da890b06be 0x281435486ad0956) (w 0x1a0c3be8a150f0e 0x2a1623d84710f06 0x35aa5adc5b51b99 0x283437e8b5b06ba))) (q (q (w 0x12ac2da878918ca 0x2bb25adc1ed0e96 0x147c6114d61958a 0x18c48587210a1e) (w 0x1bec25584a91ac2 0x2d6c502877b142a 0x308e16287ac96b7 0x11c43a58b5b0d05)) (q (w 0x2d6e35486ad08f6 0x2ccc6b0c06315d9 0x1bec3908dcd8a1e 0x37763bb8781142a) (w 0x2a143548b5b1422 0x37763548ddc96b7 0x28046c78d7510b1 0x29d44cf820b1952))))) (q (q (q (q (w 0x28545d1889714d6 0x12b43908dcd0ef6 0x32a60ff84ab0952 0x1bf450a8c651419) (w 0x32a46bac4ab0df6 0xe5c6ee8a110d06 0x2a144e68b5b130a 0x11c44b5855b0d52)) (q (w 0x11c64a6865708f6 0x11ee37e870115f5 0xe6453a85011745 0x1e1c3bd89cd142a) (w 0x11ec0ff87211b9a 0x84c52a8a0c8a03 0x2eb432b8501133e 0x19d450484790cf2))) (q (q (w 0x1aa44a6847b08e2 0x16c066885888f3 0x2954506820d15da 0x11ec504850f0f6a) (w 0x1aa423c89850e42 0x253423d84710cea 0x27f438c8a9e88f3 0x2c4450445019402)) (q (w 0x253423884790cea 0x11e61cc8ba288e3 0x156e160839b1335 0x1c82341caa313f1) (w 0x175c309871513f2 0x28324c2c4ab095e 0x1e1c4c28a859a46 0x319454249859aea)))) (q (q (q (w 0x1c5c2c64a858956 0x266c691899f141a 0xb041cd8a85142a 0x25ac5088985139a) (w 0x12ac25786750ce2 0x166a2c6c4710cae 0x163450489858c4e 0x1bfc38f4a8588e2)) (q (w 0xcf42868a0115f7 0x1b8c2ef87750436 0x30fc27b870f0dba 0x2a1450a8a8d141a) (w 0x12ac04984ad095e 0x163450486270442 0x147c391421b88e2 0x86e354821a867b))) (q (q (w 0x12ac256850f0d05 0x146428f850088e3 0x140625584ad0a1e 0x36fa2c6c2f71ba1) (w 0x18c4506468383ce 0x2a1630f871f0dfa 0x1bec588c77b1429 0x2dbe5b7861c96b7)) (q (w 0x2162588c3d51621 0x70a42cc1f503c2 0x1c645f24bad8dae 0x2bb408e850497cb) (w 0x12b408ec50f13f2 0x1e0450a84fd0956 0x281450a89670eee 0x259e54287770f02)))))) (q (q (q (q (q (w 0x1c946ba86271411 0x13dc50649f98e42 0x178223dc6fd08f6 0x283450086130202) (w 0x12bc37c86fd0dfe 0x1c8227bc4ab095a 0xd1a238c4f708e2 0x189459644f781f2)) (q (w 0x4741ff899e8bc3 0x2a1425584ad08e2 0x11c642c8d98823b 0x117422085c71411) (w 0x143c2548b5b0956 0x28346b0894c941b 0x33b42fe4a0d8a1e 0xbac42c85db08e2))) (q (q (w 0x358428280fb0856 0x2804576845d00b2 0x28344fe87b50a26 0x24c04584ad0a1e) (w 0x1e1c35a88d90956 0x11c625784a90436 0x11c4256cb5b0e41 0x19208eca85023a)) (q (w 0x143c576845d005a 0x12ac04582db095a 0x12a42578a850d6a 0x2822238c11d0436) (w 0x2c4422e83330882 0x147c28089fd133e 0x1c8425584a90a1e 0x273450a847112d6)))) (q (q (q (w 0xae43c38b5b0ef6 0x12a410d8a850d6a 0x242c4b38a11095e 0x11ec3904333823a) (w 0x24c045840f05d6 0x1df46da8a148117 0x2814485808b139a 0x27e44a6408b9666)) (q (w 0xccc0458b3305b6 0x12a410d8a850d6a 0x3112045c11d095e 0x20842e64093956a) (w 0x86e268842e823b 0x107a199c2f70659 0xd02238c355033e 0xdc2171c34305c6))) (q (q (w 0x67c59f425584aa 0x1c641828bea88f7 0x12ae1e484128953 0xe2c20a44ad871a) (w 0x10c2a28ab8895f 0x149c5718a9f184a 0x13462ef86e308a6 0x12ba280c305068d)) (q (w 0x321c20c44af879e 0x19d44bb47b58d7a 0x12f422e4435886a 0x29c03248598c62) (w 0x15ac2698590814f 0x242e29389e291b3 0x25362ee87451515 0x1ba24b3cc5d0625))))) (q (q (q (q (w 0xcc276496b8a9e 0x18d42298aae933f 0x4c2418cdc939b 0x27e60458c410036) (w 0x24924fecc37147d 0x1812500c9390732 0x12d42324a058892 0x258a02ac055087e)) (q (w 0x12d659c89d9073a 0x282603780310519 0x28364bc839d147d 0x28463a1830b1879) (w 0x35ca50acb371355 0x2812542c05b087e 0xe644eb4a058cfe 0x19d45be4a8b9476))) (q (q (w 0x22c5274aaf8bae 0x2560458094949f 0x229a1f5c08b07d5 0x22c54d48a78116) (w 0x2b7e0458ade9537 0x30ea16ac08b05a9 0x22c57a4aed8116 0x2c460458bce95eb)) (q (w 0x2bc2466c08b1199 0x22c1fe4af18116 0x2cce0458c8487fb 0xfb2144c08b0511) (w 0x22c00e43ed8116 0xb3604582cc803b 0x297a59bc08b1711 0x22c00d4a5f8116)))) (q (q (q (w 0x4e04580128037 0x2bf20c5c08b0315 0x22c3d34afd8116 0x2cfe0458d288f4f) (w 0x5ca5adc08b19f5 0x22c18741738116 0x2e260458d54861f 0x31421a4c08b0691)) (q (w 0x22c3374bcf8116 0x2ba60458ae88cdf 0x1212168c08b05a1 0x22c14544858116) (w 0xdde04583768517 0x242a045c08b0849 0x2fae2bb8425899a 0x2a260f485d71511))) (q (q (w 0x7a084c1090a05 0x31f449e4c37861a 0x294c18a4c3b9916 0x142628c6bd187b) (w 0x1852028c167053e 0x10f43024c5d8d2a 0x321616c88a698fb 0x314407587c30229)) (q (w 0x10546d5881a98a3 0x253c50d81fb03a2 0x28cc2bd893a83f7 0xc141fd89f88af7) (w 0x321e022834093f3 0x321a61cc5611871 0x30e45104c878086 0x273a645c6fb147e))))))) (q (q (q (q (q (q (w 0x7ea654c9d91872 0x7ee1cc813f031a 0x33b602180470a11 0x1344374833b0c31) (w 0xcee22986ed099a 0x1bac33881c510ad 0x189c5298a39062e 0x28845f987250f86)) (q (w 0x1e2431887c90676 0x2fc45fd86bd0df2 0x43458086ff1456 0x3ac37d89db1466) (w 0xcee05b8a38862f 0x1be4229831716b5 0x1bfc5158bf117f6 0x31e441343178df6))) (q (q (w 0x175c602844504fe 0x34dc47a86eb1a7a 0x2edc05b8a390f93 0x149c510813f147e) (w 0x28ac5f88bfb0df2 0x2c0418b86fb0dfe 0x1bec4ed810d1466 0x216421d827e862f)) (q (w 0x1abc29584531a6e 0x28ac5f884530a56 0x209e37c86fb0dfe 0x187c67dcce51471) (w 0x288428f8725016e 0x256c18b86fb104e 0x43418883650df6 0x209e2208d3c862f)))) (q (q (q (w 0x1c92694c0b71449 0x1ddc18b4d558a42 0x71432b8b9e9ac3 0x18b42eb86a116fa) (w 0x319a5cfc6b70d7a 0x2d644fc4c678ab2 0x19fc33684cd1216 0x285451489c303c2)) (q (w 0xe241cc838b1672 0x18b45be86a10de2 0xb0421a466d8bae 0x7143368b9f0f6a) (w 0x18b42eb86a116fa 0x317a336c5e30df2 0x19fe266890b0ab2 0x19b451d8a8b144e))) (q (q (w 0x19b638086ff0dfa 0x2d643dac3050dd1 0xe641c58a151386 0x1bec0c6866c9217) (w 0x3746d0466d8a42 0x149c229846108ba 0x1ed24fcc4410c5a 0x27e44924c5f8e86)) (q (w 0x43433689d713a2 0x19b637f86fd062e 0x274c5178399173d 0x1bf46b0866d1462) (w 0x35ce05b8a368cdb 0x14846944d758732 0x149c6288ae29b57 0x148437f8dab099a))))) (q (q (q (q (w 0x18c42584c51831a 0x36ae30f8c3e8963 0x28d26dfc631187d 0x31426e6c521016e) (w 0x1bf46e685211aea 0x33b455c828098a3 0x143c3188c01156e 0x1d443928559080e)) (q (w 0xc4c52c8695113a 0x2d341cc81d1099a 0x28b451789a51446 0x1af437c8c511462) (w 0x1bf46b083170d6e 0x314633687010dfe 0x274c6bac521016d 0x19b63368c5113aa))) (q (q (w 0x30043fe80dd10cd 0x250448d86950a4e 0x1bfc380895712a2 0x19b618b866d0dfa) (w 0x285c628c45318c9 0x318c11684189b9b 0x6342908c310e4a 0x318e6e68a1c845b)) (q (w 0x3144514422d845a 0x1bf418b83991516 0xc5c35e822d0dfe 0x358437f86fd0cda) (w 0x8b40fd8d72845b 0x7ee290866d1ac2 0x253c09f877712b1 0x7ee336831703f6)))) (q (q (q (w 0x2e9a116c6fb19a1 0x222c099861f140a 0x33bc1c087250ca6 0x1d0c145830507f6) (w 0x7444d7896313aa 0x28041c9839d038a 0x2764654823b0712 0x273c4a28997045a)) (q (w 0x19b418b852103f6 0x187c67041fb8e02 0x147c05b8725145a 0x1bfc0fd8a1912a6) (w 0x7ee18b866d0dfa 0x7ee0fd877b062d 0x2d4a116c8d10625 0x176c3744317860a))) (q (q (w 0x23462c0867c8cdb 0x2c045f889f90675 0x24ec37f8a2b021a 0x27e637d8a210df6) (w 0x6c00e801310f1 0x2c063be81fa940b 0x7421549f993f2 0x35862418b538036)) (q (w 0x117a223c44b088e 0x329c24a86010056 0x135421785c3088a 0x114c31685d709a6) (w 0x7e2225cbcb008a 0x103c6684dcd8026 0x1bec51f86fb03f6 0x187c63e4b019602)))))) (q (q (q (q (q (w 0x1d34392827f0cae 0x22741f389df0ca6 0x7143d189c51472 0x1e2c5068393016e) (w 0x28cc645823b0ac2 0x1bec35d86b717f6 0x1df43a5851f09b6 0x277e0fd89f91602)) (q (w 0x6c009801d003d 0x277e4ef823e93f3 0x4c00d801d1109 0x31f610c80949603) (w 0x277e4ef878703f5 0x7ec37d877d12b5 0xc246af41fb93be 0x13342938dd493bf))) (q (q (w 0x13462688ad69917 0x2fec10986f90c66 0x1bfc51581fb17e2 0x2fa41224ad78df6) (w 0x33743e1805b14a6 0x1be4075810517e6 0x1d725f4c1fb0d7a 0x16bc49d83af0ae2)) (q (w 0x208c1a5817d1a16 0x23d435386a317d2 0x1b9437189cd0c36 0x28ac22986190bbe) (w 0x1be45fd82130dfe 0x4fc51f8bb70c66 0x276c5198ad71442 0xb4437d8bf103f6)))) (q (q (q (w 0x2fec5f886ff1456 0xb460fd86fb11ea 0xe02411c10b0695 0x16a42c84ad7875e) (w 0x1eec00482548b23 0x2741f2811301ee 0x1fc440a82c900ea 0x15743de883b0fca)) (q (w 0x354414f848d0cbe 0x10543a787511a2a 0x1f1c40e889d1626 0x1fcc3fd8a59080a) (w 0x1bec35b86bd062a 0xe640c681fb0442 0xc144118ad68013 0xe2c49889bb07f6))) (q (q (w 0x277c67a40f78e6e 0xc141a542558426 0x4cc4fc47bb87f6 0x1f962be89f88f7b) (w 0x289c514821301ed 0x1bfc37e86f91526 0x1fc63bb8a2881ef 0x84c30d48158dfe)) (q (w 0xb4440a88238d2a 0x1ddc4d5481583f6 0xb44380881515af 0x20543bb8a3a902b) (w 0x289240ac6fd05a2 0x27945118b9f0012 0xe6438086ff13fe 0x2a140094be9902a))))) (q (q (q (q (w 0x1dcc37285df19ba 0x140c30c8b4f0b52 0x114c31a861b19da 0x133429389cd0ffa) (w 0x2fa437c87738426 0x33f2542c2d103f6 0x342e266852708a6 0x43437c8be9150a)) (q (w 0x19fc0048a34950b 0x282c4f887010732 0x148437f86fd144e 0x205437e8a85145e) (w 0x27443b989968013 0x1bfc380800913ae 0xb440fd86f90dfa 0x243be82d08013))) (q (q (w 0x18646c289de8013 0x289a33fc6e50426 0x20b240ac6fd0dfe 0x5ce1a98173008a) (w 0x27c6548865f1739 0x3de37f80f713a1 0x26e2542c77705a1 0x186a5cec9cf0716)) (q (w 0xe2c5604be98d2a 0x273c1cc8a1e9a2b 0x14c66182449abf 0x229c67882d903ce) (w 0x4fc1c58b391386 0x1a46504d858a42 0x2274453874d05b2 0x7143d189af12c6)))) (q (q (q (w 0x15843c58bd3073a 0x1adc6c289d90476 0xe240fd83110d76 0x357c3808a151402) (w 0x4fc445423b8012 0x54006801711e2 0x1e2e1c589c28e9b 0x2f4c4d74ca1827e)) (q (w 0xfec6508d8593b2 0x84c6af874d0476 0x7ec1888a85142a 0x8ee380800905a2) (w 0x1cdc3a1890b1b09 0xc4436e86cd0dbe 0xb6460680128e9b 0x21e4453813303ce))) (q (q (w 0x2e6c6778c5b0702 0x27045e783fb060a 0xe5c1c5893712ea 0x275c4d48a8b027e) (w 0xe243a6823b143a 0xb440fd86fb0df2 0x4fe38086fd0012 0x1420b5c16b175d)) (q (w 0x8466c8415013a 0x6346188bf30832 0x21943e381fb0442 0xc543fd8a59103a) (w 0x8635d85210d7a 0x1c0400489971342 0x2fa450b4051827e 0x84c5428ca90042)))))))) (q (q (q (q (q (q (q (w 0x1bfc00482d103f6 0x146028813f0a42 0x14450e802113ad 0x2637e8009027e) (w 0x28bc51188231349 0x1bf416881fb0012 0x2482004c7010dfe 0x1df400440219b86)) (q (w 0x12e413f400985a2 0x21bc0f382dd110e 0x1a40ab81330262 0x313c45381a505b2) (w 0x15ec4bc89c516b2 0x276c1cb838b1276 0x1d2c1c485b511ea 0x24941c5892280a3))) (q (q (w 0x1bec3bc8050827f 0x3da028c00903f6 0x3de37f89d10732 0x4cc05884b90c91) (w 0xe04036805305b2 0x270c1828cf1114e 0x28041c489d90716 0x32144d7423b896a)) (q (w 0x8ec5e9839901ce 0x1dd434d869f149e 0x1dcc6af85a50622 0x276211dca01096a) (w 0xe644d742d18f16 0xb4618882d117a6 0xfec1828c5b0475 0x27f43a680f705a2)))) (q (q (q (w 0x43437c832700a2 0x14600481fb0df6 0x1445fd87790011 0x3dc3808a1481ef) (w 0x1de4545405180a2 0x1445f880090dfa 0x3de2da80ec80a3 0x2ae211dc6fb0012)) (q (w 0x17742ef827f0ae6 0x114c54e86190d5e 0x1be429288f50c6a 0x28ac0fd82130012) (w 0x28e225cc6fb0dfe 0x13946e985e91796 0x1fec52c8a81113a 0x288428f83150e4a))) (q (q (w 0x28fc37f8a2b0972 0x14437d86bb0d7a 0x14611d81fb0426 0x7ee31986950c2d) (w 0x14411dc77b0011 0x187443b861480a3 0x14411d8bfa8973 0x8ee3bd8bf080a3)) (q (w 0x22028c0510012 0x240a004c0510f0e 0x30c44540519676 0x18765398cac8af7) (w 0x8a62098229045d 0x9022e5c5cb0d69 0x15c6b282890062 0xd5c1098d0c8513))))) (q (q (q (q (w 0x1dce2b8827e8d37 0x2523bcc05f0129 0xd0c1a2821901fa 0x17c23c5cd891666) (w 0x278a2f8c6b90d7a 0x1adc35e84cd18ce 0x1fee1058b308f8f 0x208e6c48b3315e1)) (q (w 0x21de04a8b33197d 0x162a443c2170c31 0x12e22c5c2e1033a 0x254372869f8d3e) (w 0x242e10983571046 0x72540cafd1499 0x1adc6b14a85887a 0x6760ce80949663))) (q (q (w 0x25259dc01b111d 0x33ba0d3c1a70332 0x16a43ba4bd38e86 0x21ac3a74bf38e82) (w 0x84c1a4824890d7 0x303607e8b1c8693 0x30c61ab82130681 0x1bec4fe8b31147d)) (q (w 0x32164ef834698cf 0x321467a4ca196b6 0xd1c183886e990b 0x1f1c5154ca997fa) (w 0x13823e3c6fb0dfe 0x1e8c4bc83131766 0x228c44e8c731542 0x288428d8c670ac2)))) (q (q (q (w 0x1af44fe8a3f0f8e 0x1f223e3c6fb0d76 0x2fec37c87c70eae 0x1bec31586ff1456) (w 0x84c34d8c848f8f 0x1f1c5bf47c986ae 0x1be431587c912b6 0x1bfc5158bfb0202)) (q (w 0x1f1e37d80091232 0x1bec0048a411231 0x2ece2c588a696ff 0x189c5bf8c771441) (w 0x28825bfc6fb1472 0x1a6c6504c679482 0x256c1ab82130c66 0x40437c8a3316fe))) (q (q (w 0x246437f8a2b17f6 0x1f1c3c086fb0012 0x1c9426f8c6696ff 0xc4c52c889d0ea2) (w 0x2dfc4fe8a3f0be2 0x1adc35e862703a2 0x1f1c51c80091232 0x1a6c65445f18df6)) (q (w 0x4041ab82130c66 0x17c629785f08f8f 0x2fec37c87c712b6 0x1bfc51580091232) (w 0x30c49d4b7f8df6 0x2d6c4ef83471392 0x2fec08086f906aa 0x2448c86ff1456)))))) (q (q (q (q (q (w 0xd546b287870df6 0x1bfc5158b7f0202 0x2fec37d80091232 0x246437f8a2b0a5e) (w 0x2bca5bfc6fb0012 0x2bce1aa81a70432 0x28ac0808b7f0be2 0x2448c88f50dfe)) (q (w 0x256a2f8c6fb17f6 0x246451585f10f8e 0x1bec00486f917f6 0x18ac14045f18dfe) (w 0x1bfc48785f10d2a 0x243a3e3c0090bae 0x2dfe00486ff15c6 0x110c0098c8f1571))) (q (q (w 0x2a7c4478c3f0b52 0x114c69b8c010c62 0x41434a84cd19da 0x17c437c84cd16fe) (w 0x1c0447f86ff121e 0x325c3924b7f8012 0x244c3138b7f121a 0x17c43bd80090f8e)) (q (w 0x24c4468896e8f8f 0x1d341cc83971452 0x2e7c51448d18712 0x1be450b88d1104e) (w 0x17c438086ff0df6 0x277c3b586e891a3 0x175c0808d4f0a0e 0x1dae26680d70de2)))) (q (q (q (w 0x17c43b580d31241 0x2dfe3e387010df2 0x2f2c5a782170895 0x17c422985c10c5a) (w 0x17025cfc7011342 0x2dfc4d08b9f0da2 0x23463e3870111a2 0x27444cb876b139d)) (q (w 0x1c0437f86f911a2 0x2c023b5c7c70be2 0xc145cd8c410b06 0x25bc4dd867d07f6) (w 0xe5c1c58a291262 0x27441c4874d0732 0x23463bb85f08cfb 0x1c940e284331961))) (q (q (w 0x2a843d1831309c2 0x228c44e896f16ff 0x28a42b08b3118e6 0x3254511867d11a2) (w 0x1aec35e86f91526 0x17c438086ff0df6 0xfec0678cf08cfb 0x2e7e1688a01096a)) (q (w 0x19c421784450271 0x18b45e58045042e 0x4a620c5c10ffa 0x16b4217809500aa) (w 0x134c0228219042e 0x18b45e58cab169e 0x40422985c10ffa 0x19f43e385f100ab))))) (q (q (q (q (w 0x187c1ca4c678ed6 0x319c4d2851b0e4a 0x24c21cac76b0e02 0x2da3b5c6ff01a6) (w 0x1bfc512876b0b62 0x8fa3b5c3950f8e 0x341c6df4c6781a6 0x323e2f88453190b)) (q (w 0x1c046478c671341 0x1c92647c76b0f8e 0x17c42298d071b56 0x101c6424ca18a36) (w 0x189c63b4c859942 0x1d341cc8b9e9943 0x17c437f8c848e9b 0x1dae647876b0f8e))) (q (q (w 0x26ac0e88c1d1661 0x1dac4d389a5142a 0x1c0435e8c8f11a2 0x1dec2f841d1872a) (w 0x1d363a68a14872b 0x1dae39f87410039 0x285a0e8c39503a1 0x24487867d0a6a)) (q (w 0x143c69481d10dfe 0x243c29b86ff03a2 0x19f60e886ff0012 0x143c00480b71225) (w 0x17c23e3c52f03a2 0x1f1c2eb867d0962 0x2cea0e8c67d03a2 0x17c233ec013003a)))) (q (q (q (w 0x2eaa0e8c1d10efa 0x9240e282b91902 0xd5c03186351632 0x1523e3c38b0426) (w 0x2e9412a40558a5e 0x16a432842558426 0x2d3c2318491184e 0x114c03186350252)) (q (w 0x17454046518a5e 0x30c464380fd1216 0x25441ab85f10df2 0x2437f890f03a2) (w 0xfec3e389ba9217 0x17c44e8890b078e 0x7444a88009121e 0x1f1e2f8877d0dfe))) (q (q (w 0x242e1cc851b1871 0x253c50ac4cd0b81 0x74400488f91216 0x2cec3be89449677) (w 0x7442f8895912a6 0x17c2468c7c711a2 0x234410987c717d2 0x74432889408f8f)) (q (w 0x17c4549800911fe 0xe5438087c70df2 0x2454069893683a3 0xe5637e81d10012) (w 0x17c60e8877717e1 0x228c44e8b7f12e9 0x1d342b08b3118e6 0x1af437c85f11476))))))) (q (q (q (q (q (q (w 0x2fc438086fb0d76 0x146c4ab8009122a 0x7444eb8395143a 0x31dc50e45f18dfa) (w 0x17c451a8627072a 0xe5637e81d112ae 0x35c4ef8b4110f1 0xd5c0808d4f018e)) (q (w 0x1ddc4858a3a8be3 0x17c450e89d717e2 0x245438089a9072a 0x74437c88150012) (w 0x1df45f840098dfa 0x28ba004c1d10012 0x74437e80090476 0x3340708cdc8013))) (q (q (w 0x28843828a1683a3 0xe562ef88868477 0xbf42ef81db1b29 0x1f322f8c34f0426) (w 0xfdc1a5465191a6 0x4623a6c7170432 0x1f1e0e58bab159a 0x1f3606180cf1125)) (q (w 0x221e06180cf1109 0x234606180cf1121 0x234e6de88330ec1 0x242e4a880a1129d) (w 0x264259dc0a11271 0x22225a0ccf305a2 0xe344ae4b7f9a2a 0x25725a3cb4712fa)))) (q (q (q (w 0x2ce659c89910736 0x1f325cfc7171acd 0x19e43ae4be981a6 0x30e60068884983b) (w 0x2222642c59309e9 0x2d844974c8f819e 0x32c616084189953 0xd2c1bf82af0439)) (q (w 0xe5c160841299e3 0x33d6588829699e7 0x34361a581bd06fd 0x1de2597c671165d) (w 0x343467847798082 0xf3c04f841299e3 0x12bc6698c61170a 0x345639a82f10716))) (q (q (w 0x1d7204dc09b1709 0x2e12694c6eb0ce2 0xb1e2098415058e 0x33d2157c2af1b49) (w 0x208468a4d638cea 0x345644b88a3080a 0x33126b3c0d1047d 0x302c4c64cc58e6a)) (q (w 0x64e0c9819c9b0b 0x22120cec0cf0af5 0x7a2bdc1db03d6 0x36ae0678da58186) (w 0xaf45c24dc39266 0x374620a8413013e 0x7a6eacafd0481 0x2526eec1db03d6))))) (q (q (q (q (w 0x76412082cb05b2 0x18f457e8b449bbf 0x379630f871c9bc3 0x2fd26f3c3971961) (w 0x10526f5c6e713be 0xc146784ded8b72 0x1cf437686e899e3 0x253c069891a9bdf)) (q (w 0x37ce5b08d231be3 0x25126fac51709f9 0x34c4924df79a46 0x37ee2d887209bf3) (w 0x13f26fecda7142d 0x18dc22e4dff8b62 0x348c4a94e018882 0x381606889329c07))) (q (q (w 0xe026f9cdf31c05 0xe5422548dd91ba 0x2b8c2298d370da2 0x40430f87191bc6) (w 0x1c7c63385b1143a 0x37cc56283750e42 0x72c5928cf28897 0x2d844e74b25872e)) (q (w 0x31406a842c9c0f 0x4045ad8b9f1c13 0x2d32705c3510e2e 0x13f438f8c951882) (w 0x37cc5178ac51432 0x175c6cf4c418896 0x367e38f861f169a 0x112c6f98a2f1882)))) (q (q (q (w 0x10bc06789329883 0x2bb4282817d1a02 0x1ff422985c10202 0x1c5c47284fd192a) (w 0x195c64c847895db 0x175c3508b7d038a 0x286438f861f169a 0x3104518839915da)) (q (w 0x37cc5178ac51316 0x37fa576c44b13a6 0x28bc57680d91c16 0x112e5628df30896) (w 0x118a576c10116b5 0x2e541894b5b8982 0x206440d8ab514a6 0x176432a4c41882a))) (q (q (w 0x1b0c35f85ee9a03 0x37ce1ba8a168bdf 0x23c64385010811 0x14060218045011a) (w 0x2bb458480cf0859 0x35fa705c3570202 0x37ac10785070bda 0x49c1a283410dce)) (q (w 0x17b61ab80630202 0x3e409380af15e9 0x11842228b0318f2 0xd5c31d87fb08c6) (w 0x18f45ad40af80c6 0x110431d84609c1b 0x30c7054e0f80c6 0x37ce6d38df29c17)))))) (q (q (q (q (q (w 0x2c62708cdf51261 0x84c38b862f1aba 0x31c06b842c9abb 0x382c5848ca91c27) (w 0x2b1438c810115da 0x16c2576c44b06ae 0x384457684fd01a6 0x1a1425c4aed95da)) (q (w 0x32a638c8e0a8973 0x24ca705c61f0495 0x7a708c5b11952 0x24ca70ac0c701ae) (w 0x13f47088e1781a6 0x112e576844b158a 0x176c6ca83730385 0x10aa1b9c20b17be))) (q (q (w 0x1a343fd8445008a 0x3142308abb06ae 0x2bb604384088d1b 0x28842258b611465) (w 0x348c51e4d958896 0x3846225895b0896 0x2b1465b8a430e41 0x290e708844b1b2a)) (q (w 0x28cc6548da71455 0x24ec2258ac51486 0xf3c4ca444b8896 0x78c4334a4387aa) (w 0xdd44a74ca983ee 0x2d960da8b64996f 0x340a6cac6190c26 0x2e2c6794e118582)))) (q (q (q (w 0xe641114b8b872e 0xec01e832a8447 0x18b42eb8b28807b 0x15b43f24b298dde) (w 0x33ce36d8d928fcb 0x18b42eb8d95165d 0x36ea6c9c4530e2a 0x1b9c46e4dbb8896)) (q (w 0xa166558ae3050a 0x1d8c2c7868516dd 0xcbc0ff86c3172a 0x364a46ec7150656) (w 0x378c38f4b6f8dd6 0x348c50e8b6f172b 0x112c390851b1c33 0x18b42fb4cb7996e))) (q (q (w 0x2874394871508a6 0x1c8428d8987143e 0x2e522fbcd2307aa 0x32dc6dd85f706ea) (w 0x18b65b0894e8bef 0x23722fbcdfb0bee 0x23762298cab01d6 0x237265bcd231439)) (q (w 0x386246ecab514d6 0x33244b64e198896 0x311445888211c22 0x20647084e1b87aa) (w 0xf5466488dd12da 0x2e5450f8e1b0b1e 0x2b141ba8cb71c32 0x105a2fbc5f71b76))))) (q (q (q (q (w 0x18b20c7c18f058a 0x285a2fbcdf30bee 0x336c196462d9696 0x381a5cac29d0542) (w 0x368c00d45f78bee 0x311265bc30d0262 0x336e1ea82231162 0x1cd42c68aa70ec9)) (q (w 0x37ce0ba81369b47 0x132626284c901e9 0x17da703c4450c09 0x369c51445f798ce) (w 0x25dc1c789609c33 0x37be1858dee9c37 0x37cc1c24e1d8bbe 0x315c4a44df386fe))) (q (q (w 0x1c7a62bca6b156a 0x364c5174e1f969a 0x17dc22589531a46 0x17dc70f8dff0dd6) (w 0x388666489709b27 0x159432086270cc5 0x2e8c29d871f0ec6 0x228c4588b8b0ea2)) (q (w 0x88c177839919b6 0x2372711c72907aa 0x206455a8c450b1e 0x3882713c3d51c4b) (w 0x28bc1ea8e271c22 0x37fc51889531a46 0x28645188e231316 0x387c50189e912a6)))) (q (q (q (w 0x112c4d28ac51b26 0x1d8a6c9c5f713a6 0xe5c54a4dff8d7e 0x348c6cf8a2e9c43) (w 0x367e6c985f712a6 0x1d8c320848d0d8d 0x228c4588479195a 0x1ca41cc8cdb0446)) (q (w 0x27a45018d9f1462 0x254c22589a507aa 0x364c26d85f713a6 0x1b1e33389f88447) (w 0x88c6cfc0d91315 0x2232111c5f71b26 0x1d9a2fbc1ef03ba 0x22226c9c4a7094a))) (q (q (w 0x7b40f781dd0186 0xd740f683249c4f 0x31406a88929c53 0x1f041ae8ae51c57) (w 0x28c2e247c1957a 0x2d42a18ad2957b 0x31541b683df0eca 0xf545358405156a)) (q (w 0xf7e1c5873505de 0x314c2a1c1dd1125 0x15c42e185d91642 0x1bac69486711a72) (w 0x2cb4546861f1436 0x30c39e8285143a 0x1d2c5e787cc850b 0x20ac21c848e8f9b))))))))) (q (q (q (q (q (q (q (q (w 0xaf43b287990e66 0x9cc2dc85bb0b7a 0x104c0e981d504ea 0x63c68f8187082a) (w 0x22ac3e6896d072e 0x29ac4018a531032 0x3ac4a48801100a 0x236c5628223050a)) (q (w 0x36ec1ea89fb13c2 0x261c39085b1139e 0x35246d1418f96c2 0x187c0e285b90572) (w 0x2cb45d584af0956 0x9ce1ef87f31032 0x24bc0c789b9173a 0x273c6dd83d5021a))) (q (q (w 0x88c39080630a2e 0x26e20c7cb61130e 0x63c1c483af04e6 0xf540868987125e) (w 0x18c28b89cf1b76 0x1f041118b610e42 0x63e3a5822316c2 0x9ce061828b1111)) (q (w 0x3112142c85113a1 0x228c55a88211bda 0x2a9462243df912e 0xf7c3a885b70b76) (w 0xf7e39483d509fa 0xe6421cc0d1130d 0x273c50f892f07be 0x112c0c78b611342)))) (q (q (q (w 0x5c42d7418f98ce 0xf7e28b8a2882e3 0x314a1d6c3ad1839 0x3742247c5d90cd6) (w 0x2964202881d18c2 0x77400f45b98fe6 0x19ac2ec848f0bfa 0x34a42b8858313f2)) (q (w 0x1bac39e83af0186 0x36aa247c63b1266 0x5746e845bd8516 0x29ac40e8949082a) (w 0x75468f87f314b2 0x4342de8971072e 0x26941ea88e31406 0x24cc0c789d30896))) (q (q (w 0x63c111848f145a 0x15c42c1830e891f 0x33fc5f78d990bb2 0x18ec3758671165e) (w 0x4342dc8314861f 0xbbc1ea88e31406 0xc3a1c5c38b0e6a 0xe2c4b883bd03d2)) (q (w 0x274c4de8311134a 0x4a40198aba861f 0x28b43108a2f080e 0x144c5968ac5061e) (w 0x18c31e84fd0b62 0x112c4d28223091e 0x63c499818f1432 0xe2e702898a861f))))) (q (q (q (q (w 0x63c70b818f061e 0x7641068244861f 0x331c5538c54891f 0xf5420a8dd102ba) (w 0x2ad455f8a748b73 0x29822dec3d514d6 0x16f459647338fe6 0x163c46e8a2f0f83)) (q (w 0xe643998ab5188a 0xe2c287872907aa 0x1f3651887210b62 0x29d43b181ff0971) (w 0x12e61ea8a6b156a 0x274c22587cd1349 0x1f023e6c18f061e 0xe643e0c7330e52))) (q (q (w 0x23762668ae29057 0x237451184f30e41 0x2ad44a48c4501d6 0x2a2246ec3d514d6) (w 0x9d451689710de2 0x2cb423c861f0bd6 0x206444b8d1f0b9a 0x20ac51788dd0fe6)) (q (w 0x26941118399158a 0xc3c51889d30896 0x1f346cf87cd031e 0x2d84510418f831e) (w 0x63c520818f1466 0x88e06b8ad8831f 0x61c68e8c231a25 0x2a4432f8d6e830f)))) (q (q (q (w 0xc3e2f5871e84eb 0x112e2908c971219 0x28623e6c18f0e42 0x1f360c787cd1946) (w 0x1a062c186810eb9 0x371a415c1330cf9 0x157c1b448dd8ae2 0xda65298b87062a)) (q (w 0xda2025c04b0235 0x1ad21b4ca731a3a 0x5a447b4a418d0a 0x76c0f5888e9513) (w 0x1e63ac8078954b 0x219a3acc2ff06fd 0x24f414580c901b6 0x114c4d14aa79236))) (q (q (w 0x2afe0bc8dd49577 0x2b4e1a78ae510c5 0x5a220bcd9d082d 0x36c4484b218516) (w 0x41c5af4b878192 0x2c8a5afc3051702 0x4142834b238d0a 0x7d46b14bab89aa)) (q (w 0x36c064843083eb 0x34625e7c28b0f1e 0x35e2611c29d0542 0x314e49a89730516) (w 0x5a2651c03b1b65 0x77c4484cff95c2 0xee419280c90062 0x346669887249a27)))))) (q (q (q (q (q (w 0xa2c698c0c913dd 0xd3c4ac4d499242 0x97414a4d639356 0x5442b8808b0cde) (w 0x103c26d87cc9adf 0x6d400f47cd8ebe 0x2dd60f18b749af3 0x1d3a6cec1431b95)) (q (w 0x202c5398b9704e2 0x77c43342718e52 0x217a405c93d03e2 0x202c0f281db03d6) (w 0x301e38b8c069017 0x138e262851309c5 0x1d42654c1ed1951 0x19946044d9f8abe))) (q (q (w 0x176c5ba82430386 0xe9c1dc81690416 0x244c0f6832511ee 0xbf4660863d1816) (w 0x2bf4552824282d3 0x1c6417e817917fa 0x2a941058a88954b 0x5a438c85010c7a)) (q (w 0x24d20b4c75f081e 0x14b45514a8981a2 0x2ff631e8aca9547 0x3542174c09859e) (w 0x354062842e9b67 0x4045fa85011612 0x38226ddc52d0e32 0x1c640808dbb1612)))) (q (q (q (w 0x371e0ed88909b77 0x14dc031863b0d19 0x177c06a8cdc8d1b 0x2ff26eac6cf0dba) (w 0x36ec167853700c6 0x323e0618c8e9bdb 0x2a6a702ca9b024d 0x49a704c127041e)) (q (w 0xaac57e8a9b01fe 0x18c29b82470496 0x1c545b942ab8c7a 0x385e34b809496e7) (w 0x252716c20b0485 0x35a631e8afd1ad2 0x2bf46b4820f0485 0xa2c4434e2f8c7a))) (q (q (w 0x5841634e319262 0x6a719cc13082a 0x8ba65bccb70e8a 0x336c4ce4e3583fe) (w 0x964527815699b7 0x6bc1034e378706 0x311271cc36b035f 0x228c55a88211c66)) (q (w 0x2e1c49c4e33912e 0x20e60c18838970f 0x29da0b0c1611709 0x32461c4e3b9636) (w 0x24c44b78bcf1636 0x129c25288169873 0x129466d48178946 0x27fc262881699b7))))) (q (q (q (q (w 0x2f3638c8bcc902f 0x289a01cc0390135 0x3444bd409b8426 0x33a448e4e3d9242) (w 0xd7454486f301a2 0x1bcc5ef8d8a9513 0x33a61a78ce90d96 0x252165c2cb0129)) (q (w 0xc5271fc043020e 0xbf421342f585ea 0x32963388ca4884f 0xe5221ac5e30869) (w 0x1c4c18b43958e2e 0x1eee38987ba862f 0x1d325f9c71117e5 0x15d43f2474d860a))) (q (q (w 0x2d062078b408fcb 0x112a5bac6f316e9 0x1c645d5444b8b6a 0x323e0688c8e9757) (w 0x24a2285c52d0a15 0x244a449298012 0x2ae60218ab89293 0x2aba301c5db0c05)) (q (w 0x1c4c62f4aaf8c56 0x95636d825498bf 0x2cba65bc3ab196d 0x1847064b2f8dd6) (w 0x2e061828b809c1b 0x2372714c6f31c51 0xef434048dd875e 0x2b6e0048ada8d03)))) (q (q (q (w 0x4a218cc3930631 0x1b6c33f41298a5e 0x1b6e38b878a8cff 0x377a3c5c3571045) (w 0x1c146424823802e 0x7d600681f48e0b 0x1c82642c3bd1add 0x243914d6f8012)) (q (w 0xbe110802e9bbf 0x7421bbcd8906ed 0x18bc3e44e418dea 0xa2600682888c5f) (w 0x34322f8c7170be1 0xe7413a47c9860e 0x34361ed8da284eb 0x36ea5afc71916bd))) (q (q (w 0x188c3914da386a2 0xd261a983488c47 0x16f22f6c7190bd9 0x362455f45bd8012) (w 0x36ee36b8dd4957f 0x19a1b9c30706e5 0x2425c4067810e 0x315e0048c568973)) (q (w 0x180a0c3c39b030d 0x18d409446038de2 0x1e2e389878a8253 0xdda382c5110e09) (w 0x1c5c3174377860a 0x34363838d0c8c5f 0xd22311c6fd0c45 0x14bc2f643498e2e))))))) (q (q (q (q (q (q (w 0xdce0ee83728bdb 0xda2033c47500cd 0x27c0b04369873a 0x32aa0b0c4150826) (w 0x26244c78dd58202 0x1cd40b087649c87 0x39166c988eb1382 0xbdc39a8e390b19)) (q (w 0x331c361832e9c73 0x4fc48f4e4782ba 0x392e7238b849c93 0x34ae4e08d2b137d) (w 0x2f941a1809b12a1 0x7466e409b860a 0xd3c5bc4e4d8026 0x4140188cdc96f3))) (q (q (w 0x1c641928ae5190e 0x2f02727c34f16f2 0x301a5e0c34f0e2e 0x2d46514e51869e) (w 0x40448b4ca382c6 0x1f6c4414e539452 0xa943238e390b3a 0x2ad42c68b970ec6)) (q (w 0x191e17b8a6b080a 0x132410381b10f65 0x47c04187bf0fb2 0x1bec37981688363) (w 0x244a0b4cd2311f2 0x371a0b4c16916aa 0x18c60441eb83d6 0x1de470244c992a2)))) (q (q (q (w 0x2f9428083f707f2 0x144c26481010e32 0x2552264c2fd0a1e 0x1d7c6f686fb14aa) (w 0x103c37d87cd0c0e 0x34448d47b39a46 0x354167868c8fb3 0x136c3d987d91b46)) (q (w 0x1bec3e686070ebe 0x5a60b48d23081e 0x2ad4660878d0ec5 0xf3c08c88190e42) (w 0x23ec67f83a71202 0x244c31585d71992 0x1ca437d88f7130a 0x1e3666087208d1b))) (q (q (w 0x23e43198213154a 0x245c38b85010d1a 0x1bec3af840f122a 0x1ff45cf8db28d1b) (w 0x28d451281010b82 0xe471a83428f67 0x32c460983c707b2 0x20841cd82c11c22)) (q (w 0x144c3d947d98fc6 0x261447487210a1e 0x359c34647b38df6 0x384066888e8fb7) (w 0x32c06e888e9107 0x194c452867c954b 0x2df267fc3050756 0xc526d1c5d90cca))))) (q (q (q (q (w 0xbbc1cc8db38fe6 0x391c14e81b09b8f 0x29ac55a892918aa 0x341444b889d013e) (w 0xe6400484791336 0x6c617783d50e52 0x1d943b182a502c1 0x29ac55a881d1252)) (q (w 0xf5468f87f314b2 0x37b639483990012 0x18dc02c844519c5 0x12a46038c089c0b) (w 0x302629b835700c6 0xd5c58c82ab059d 0x2c6629b806317fa 0x24a404f829d1c95))) (q (q (w 0x200445485cd082a 0x38e61cc80091036 0xe54723c0350855 0x175c31588570bf6) (w 0x17462381269cab 0xfdc57e8a9b012a 0x351a623c35707f2 0x18ec3fd4e578336)) (q (w 0x88e1118b0c9cb3 0x17643a94e5b8c76 0x352e32f8d4a8ea7 0x12de25b867b103d) (w 0x13b44cf80cb0855 0x35c272ec577103f 0xa2c4ba4d71933e 0x37400f4e5f90f2)))) (q (q (q (w 0x2a846d64e618196 0x3232732c8a31cc7 0x30e44c44e678516 0x39ae1cd895e9cd3) (w 0x206c736ca5314fd 0x73e1cc81ce9cdf 0x17ea738c7470dd1 0x7547324e738ce6)) (q (w 0x7546a54e659aee 0x157c263849c9a97 0x131e3a289f4893b 0x20ee330865b1075) (w 0x32b468e848d0acd 0xd3c61049f59746 0x308618286f303da 0x115273ac6730c09))) (q (q (w 0x156455c4e77810e 0xe5c0ea8c409cf3 0xe9c1d2891c9883 0x1b8c2ef8d70874b) (w 0x2ac01480649ae3 0x196220846108ba 0x257c1458cb71119 0xa2c65b88788157)) (q (w 0x10ec6b04e7b92ea 0x7426b0c99f09da 0x180436b86dd0bb6 0x1104378863b03da) (w 0x39f62cf8b3683a3 0x39fe39e83a90eb9 0x3a0617e835117c9 0x26a741c9011376)))))) (q (q (q (q (q (w 0x289c1a887b30e2e 0xf3c1e38e83121e 0x1bec5aa8e811592 0xa2c64747b3878e) (w 0x234a741c95d123e 0x332e2ca883d1996 0x2ce41368e831681 0x189c1a788f89d07)) (q (w 0x1bec5aa871f0d1a 0x2c8447b468d91fe 0xf543464e8591f6 0x2b740ea8c988d1b) (w 0x38de0988e369d0f 0x12dc21f888f002a 0x33fc14583ab00de 0x23f474388fb11ee))) (q (q (w 0xf3c48083c70d1a 0x243448b83d511fe 0x36341cd8e848d1b 0x103c48089170d1a) (w 0x2aec5fe468d879e 0x250439080630a26 0x1c7c31086271352 0x2c7a55dc5370df6)) (q (w 0x1ecc55d4e8580c6 0x394450e47b387aa 0x1c7c3108de31d13 0x1ecc4dc89a105fe) (w 0xf541e783c70df6 0xc1460447b38d1a 0x1c7c4be860d1d17 0x2562746c6fb1d0e)))) (q (q (q (w 0x270c1828c090b8e 0x1bec1e783c71d1a 0x55c09684549d1b 0x32d436f806f0b82) (w 0xeac4528bb30fda 0x24f448d894d0342 0x18843138957117a 0x1d7c1828c090b36)) (q (w 0xb6c6214e8f878e 0x27044a1821306ae 0x166c30f86210c4e 0x3a341e78e8f12c2) (w 0x378a55dc3d51576 0x268438f83051812 0x1bec55d8e8d9372 0x1a341ea83cf078e))) (q (q (w 0xa2c4684abb8f66 0x3a0c59c83991402 0x1a343d98abb1682 0x5a43ed468d881e) (w 0x1de4231416986a2 0x4042d384530e9a 0x2b24512474d8a6e 0x187c3128a350e9a)) (q (w 0x269c48986fb0b36 0x25541e789bf07aa 0x302449a81a10fda 0x269c4df8305097a) (w 0xf1c34689131436 0x2432346c3d5079e 0x1d7c207818f0f9a 0x2d5448a47b38df6))))) (q (q (q (q (w 0x15ac2bc867d1a6e 0x244c27e8cc111ee 0x1f6e3d9868d121a 0x255c4a88d37136d) (w 0x1c8431086270a26 0x1bec1828c090e3e 0x1f6c3d9868d078e 0x1c7c69b8d26936f)) (q (w 0x13f44d985131376 0x1ecc34683cf136e 0x1d3465549b38df6 0x187c4aa8d23146a) (w 0x1c7c2548101097a 0x13f42878513144a 0xf3c1e389b3137e 0x26ce37d87db0f66))) (q (q (w 0x1c7c69b86211351 0x15ac2bc89a3184e 0x36c427e89210a26 0xf5437d875f1366) (w 0x1f6c74687b30d1a 0xf3c1e387b30df6 0x1e043d9468d87aa 0x3752346c68d0fb7)) (q (w 0x114c5fe49b38e9a 0x2aee4d18063136f 0x302600a800d111d 0xe54020805b0855) (w 0x114c25e846310b2 0x330448a88f90ffa 0x187c31086270a1e 0x1ecc489871f0e42)))) (q (q (q (w 0xd5c34e4c278df6 0x26e623809a8d3b 0x114c25e874d1545 0x26a3a6c95712a2) (w 0x2f243a683570a02 0x1884313850f0a26 0x26e38f87210c3e 0x130e16484c30321)) (q (w 0x1ecc3af840f0135 0x24fa04dcc270df6 0x13fc59a474d9ace 0x390c4c4806317fa) (w 0x144c3a683571ace 0x8fc31086270a1e 0x1bec3d9871f0e42 0x2a742858c7c89ff))) (q (q (w 0x25442c5810108a6 0x2cd645e8957127a 0x30c6f080350859 0x2c6472b846319c6) (w 0xd5c28084bd00c6 0x3a1c59a4b198c3e 0x144c5e48b1912b2 0x187c31086270a1e)) (q (w 0x1d7c38f8721047e 0x26c27f82d10df6 0x26e61387b3081e 0x309c27fcd671319) (w 0x10fc0094b198136 0x134c42c839519ba 0x1ff422986e70dbe 0x10fe38c8d370b82)))))))) (q (q (q (q (q (q (q (w 0x28d4691869d12a9 0x144c5128101087e 0x1c7c390861f0a1e 0x68458c83110dee) (w 0x309c04d88e9126a 0x10fa04dc6fb0f66 0x26a21fc5c10da2 0x169c70b409b8fb6)) (q (w 0x60415c85d10d6a 0x34b258cc4150826 0xe6c47d8b3583ca 0x389458c4c278712) (w 0x1042bc8499184e 0x1abc42c8bfd0cfa 0x34dc22984bd1c1a 0x143c66089150e2a))) (q (q (w 0x1c7c390861f0c42 0x23dc47c88fd0df6 0xbbc0288c3c9633 0x103c48b8b191c72) (w 0x1e0448488b30b6a 0x1463d988ff130a 0x143c2898abb1351 0x250438f87210c42)) (q (w 0x261402886fb0f66 0x28a255dc68d0136 0x143c2898063136e 0x364c72549b79476) (w 0x225c5358ab5007a 0x27c37d8add057a 0x130a58cc413082a 0x27c3b18cc70542)))) (q (q (q (w 0x6440ae832a8987 0x1fbc3eb87d3040e 0x81e04f82c90fd6 0x64407a87b90f9d) (w 0xbec103807d1846 0x13742f287af05f2 0x201c5398cad1746 0x2c6426188b11152)) (q (w 0x1ca42098415013e 0x1c84289871f0c42 0x15643f641918df6 0x29cc6228cad0b1e) (w 0x64440c881b156a 0x1bec2da823f0342 0x1c8431089b68323 0x644103c9590e3e))) (q (q (w 0x2c7c48e41918df6 0x18c31e835d01a2 0xe641cd8e830593 0x24fc553894285f3) (w 0xe6c1c7839905f2 0x1bec3d982070322 0x1a3404d898500a2 0x114c4c440519576)) (q (w 0x1f6c0284191931e 0x388c068898c80a3 0x27b44898935146e 0x1bec503809b134e) (w 0x81e3d9878100a2 0x28d406887c11319 0x28940318bfd08a6 0x1bec390850f0a26))))) (q (q (q (q (w 0x13fa17cc9351226 0xbe648982f90732 0x255417c8781146d 0x26c02889a7040e) (w 0x18f474240518f66 0x3e4449409b86ba 0x140472b8a80840f 0xbe628783571792)) (q (w 0xbee02889851435 0x188450e806305f1 0x2e8a17cc71f0e42 0x29cc68f84c38bd6) (w 0xbe44d08e3914a6 0x103c06889870e3e 0x1ecc2da86fb0ebe 0x236c4fd890d0d1a))) (q (q (w 0xbec4a7892f1436 0x10e217cc051143e 0x243420782f91abe 0x1463ed8051125e) (w 0x175c69b8c050cf9 0x1c846918cc1122a 0x14437983a7114a 0xc141e388f70df6)) (q (w 0xf3c48083d511fe 0x19842af8cca85f3 0x2e8c6568d1d0a26 0x1f6445188b10e42) (w 0x166c31289150e2e 0xbe447e83650396 0x1ecc2da840f0442 0x1ca448489050df6)))) (q (q (q (w 0x23fc18283d9122e 0xbe61e7890107aa 0x19f417dc43d1ce9 0x167c15f81c50ea6) (w 0x54c2e842bf8c72 0x23dc61088fd057e 0x199433e42bf897a 0x2bf434285cb0ce6)) (q (w 0x163c2cf85a70ec2 0x98c1c344398c72 0x15e40a48e3f0cfa 0x10e42e885070ad6) (w 0xafc36686d119da 0x12f438c830511ee 0xc6c0e98368857f 0xda65398ba30cc2))) (q (q (w 0x1bc2248e3708e5 0xa2c67f8579096e 0x2ef2224c8b50756 0x71e3c889dd038e) (w 0x173a25bcaa106d1 0x2bf404a86650d26 0x22945af85790cfa 0x25c21c82bf0ba2)) (q (w 0xda40c08b851152 0x16d44108aa10832 0x18e41828729116a 0x13f425e8cc10a1e) (w 0xbe447c8c2111fa 0xf5447f844911f6 0x14447b83c71202 0x245c1e783d907ae)))))) (q (q (q (q (q (w 0x1bec45989051212 0x29043b042bf8f66 0x65c2288afd09ff 0x157c41e85d110b6) (w 0x10e432b86610ab2 0x22c45d18cad1a3a 0x242448285b51146 0x10e631c8729116a)) (q (w 0x31c40e381d30635 0x2a8415f82f5058a 0x144c66084bd0872 0x308447e84fd0a1e) (w 0x112447d82f911f2 0xf541ec890111fe 0x1443d983c7079e 0x242448288b30df6))) (q (q (w 0x10e20e3c8f7122e 0x23dc0288dd11042 0x12f466085130a1e 0x22cc48b81c70e42) (w 0x1ecc37d85b51212 0xda44548cc6857f 0x1bec4108aa1082a 0x2c8c3b142f98e52)) (q (w 0x1ca445188b11746 0x10f42cf867c8873 0x195c2ac86050ba2 0x1d4c5398ba3195a) (w 0x331c37981ed1152 0xbe420a88fd0302 0x56457e84391042 0x1ca445a8051057e)))) (q (q (q (w 0x3304287871f0c3e 0x245c0e38721097a 0x1bec48489051166 0x1f42ce42bf8f66) (w 0x2ad466588810ec6 0x2064330855f08de 0x348c5d18cad1a3a 0xafc47c8e331c22)) (q (w 0x71c39085130e52 0x242448288b3122e 0x1f637d87b30b6a 0x198c2cf863f0cf9) (w 0x15642af85650ba2 0x22a45398ba3195a 0x1a1420a87630302 0x10e435a843d1042))) (q (q (w 0x178c0f482db195e 0x143c38f861f0e52 0x71c39084bd1982 0x1bec4848905122e) (w 0x1f447d86750f66 0x10f433e407d80a2 0x114c69b86af10b2 0x23e469189150e2a)) (q (w 0x1c842878cc100fa 0x1f6c37d80510f66 0x23ec590890080fb 0x36341cd838f11ee) (w 0x1e040e3c40f122e 0x1ad203ec7b300fa 0x7457e86850cca 0x163c2cf85a70ec2))))) (q (q (q (q (w 0x5241c342bf8c72 0x743a2826506fe 0x22a20a4c30b0ad6 0x174415f88b1096e) (w 0x268c061888d0292 0x10f40238e8b1332 0x38140318ce317fa 0x143c3948639097a)) (q (w 0x321c2f642f98342 0x11264ca89bb06ae 0xbe449084a91261 0x1ecc27e85130892) (w 0xf1c03e86fb00a2 0x232a224c3d5079e 0x11241e388c71d16 0x1ecc03e83cf07aa))) (q (q (w 0x27fc28988168893 0x2622228c99d0952 0x301c27e85130992 0x103c18283570952) (w 0x38f41e382210ebe 0x1f43d984510892 0x114639483d5078e 0x5a44da844912f9)) (q (w 0xf3c03e8451132a 0x3a2c4e1444987aa 0x2bc2228c3c71356 0x7a43fb8d9900ba) (w 0x11be1ab8c870c72 0x4da254c3c71d15 0x296c1c387ed0b4e 0x64185828b0902)))) (q (q (q (w 0x87c14382cf0b66 0x2b3c15a86111536 0x18c5f786b517fa 0x19d431c8537097a) (w 0x257c09bc2db03d2 0x1443af84a91192 0xf542288449078e 0xa1e3d9807d079e)) (q (w 0x11bc657805718f1 0x19d40f48c870fee 0xa1c4ca896106ae 0xf3c1ea84510892) (w 0x18e403e87b3078e 0x11c5fe428780a2 0x3a2c29b8063188e 0x17dc06189208893))) (q (q (w 0x25ec17c892088a3 0x268c22882ab06ba 0x11c28986fb118e 0xbe6287806317fa) (w 0x12e40e286571b31 0x26246f681b10e66 0x181c2eb823f01a2 0x1ecc2da82cf11be)) (q (w 0x1ca4110807d00a2 0x294c1b441b18a26 0x29ac01e8e3906d3 0x1bec17787330852) (w 0x376c307403d8e52 0x201c3db81ff0d0a 0x22b433285bf0d6a 0xafc00e8afd1162))))))) (q (q (w 0x5243f6859f0b4e 0x30c713898f1112 0x381425e81a101a2 0x18e40318ce3087a) (w 0x6c4229803d047e 0x2ff4227804705f2 0x13f4287872900c6 0x1bec02886390892)) (w 0x1ecc2da828700fa 0x293 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,974901),(5,1744450650320982405170890815881220),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(16,12953501750),(17,1387164214124494853),(19,15827612679809471152133),(23,8117522257818525302825),(28,29017097570010325697363977),(30,1416267477242615186092844125203179045564817432),(31,21878194247),(37,10330573020586693566469),(38,10330573033781437079569),(39,1188963496839159812),(40,1026937271796375576),(42,9408879935014305194137),(50,70126147119328881896915096),(51,340316931007193313763440874919893052563589),(60,76473819311015683280568361),(62,7822104104220903350296),(65,14942214005766452543494),(69,1139539363417579677),(73,15237582630764162039870),(74,95668115996806),(77,99517413531801),(80,4686035998007800537148),(82,75566940623001157109194899),(83,756693258285949060),(84,8560118005452542083217),(85,539803519245128170964003504172),(87,609135718301465285956023296134),(91,6778716201),(115,435807185773713844138603446325),(116,954862088123285650),(118,16979574880),(120,846844682090599979304085807129),(122,10256777031044749778962),(123,16980385918),(132,4990007617582793537179848369430674),(133,117658147291287),(139,1261056276323049479),(140,11806488200064876781609),(142,15975452360723302637616),(143,14794640053176776130566),(146,8560081976655523119257),(148,1040449724577292441),(149,262470492037476332791312637970),(151,75566055071195379098968221),(154,986391685037916307),(155,2832537682892960891394253323282463627360280710),(156,1062977070777917636),(159,864793393506000949),(163,995364242830393397),(164,23021014925598438200117441111291135427189733171224),(176,53171067177950769392573704594652332038),(180,623977094834489503084439937048),(181,2555818842243952729146609094492166),(182,6936768500367971164203),(184,1144037465621479585),(185,9076667381809801404573),(188,9076626847213796245663),(194,139098422493208),(195,34714232175998011382568290275386300969195655241734),(197,584378428746742609997659922589),(199,1144037463540572278),(200,896315288739037236),(201,783714856385847430),(206,864780199434330176),(211,869290396399902854),(215,10847144907794861588519),(216,173622560437263156953270179961634659946508909380296728),(217,100067638698036),(227,1134990673343651864),(231,983017483092685556456836374534),(232,8449568151997353631878),(245,9297974257601974780028),(250,8449455557607280443525),(253,1148544911861424294),(259,64079820677573586363383892),(269,959382729979379844),(270,1035923583082487970),(271,1035927981531652258),(273,8560320691624895258758),(276,3568522166964807085882078008816484914179637256),(277,837769047366148154),(278,309517654655852327595355291684),(280,11400556238304780271652),(285,1144031967324332116),(287,156),(297,9002880406064719110308),(298,8523427187535832834217),(312,8458079279273944582846546448883757),(313,56523923674059506822709300),(314,4612140932570844381229),(319,1144042962843959422),(320,1071984270166999255),(322,4259758153341894388640859970260569996294537280),(323,5111692157778679682625776092938264),(324,534847829968333896031388483717),(325,102815948365981),(341,68010010282029837360242822),(343,126455314186407),(347,11437373172956055117849),(355,435577381976939552254095756204731376271366),(356,99517144965164),(357,6530926617748053295238),(358,58337570675921678262050950),(359,15436792007),(360,1135012671696379957),(362,106114751643782),(366,62870636635070970534658181),(369,57430765657770610398552216),(378,169328817643539),(381,127558718431396),(391,64878501732389),(395,1148520721666203798),(396,4612172457768638652452),(405,1396149973036613654),(409,11437512784544772055078),(413,1144039658134110249),(414,64878166056985),(416,855785096552431766),(420,574474000815766656490729963654),(436,69288585455819106010256009975772323846),(441,5152341175044940268721173840601251),(442,8523620437),(443,74355837817346209709605008),(446,74356870862036485904154771),(449,855787295844155546),(453,123155570753588),(458,1044962120432017571),(466,103916399665196),(470,9335178535359059812525),(472,106115557138476),(481,9003002020299303198916),(495,1135024762163830873),(500,7121289991997915218074),(501,869299743993495686),(502,869299743725060230),(505,1008928926708973726),(506,3137917),(510,1148522920890466438),(511,720951),(514,3383611),(515,1040454672580345942),(518,309521885637894506920878243865),(523,26598766387500991408971798),(528,3286111874179291240596150509764612),(529,1531274456747122755),(530,125908847091925),(531,99517815881782),(532,1860053724232704050),(533,887298196832829572),(534,109412279795844),(535,950348591616016516),(536,1022406185653944452),(538,130307496837164),(539,1459221259950268420),(540,8762575415826386485493308668231740),(543,574474001996506921286625337478),(547,1053968221517553861),(548,8560302662934009815193),(549,116558433886297),(550,1026937276964839556),(552,8449428533810962833462),(554,1144036915530088606),(568,58337681405931214381228185),(569,923326993851793540),(572,14020097521898660306997),(573,58337681405925716353327257),(574,986377388634980484),(575,1058434982672908420),(577,128657491853447),(578,61964385010237664622903430),(583,70126220726139199461548168),(590,4612235507615612444732),(592,12953559221),(597,11806208974139200823344),(598,11806208973589176516653),(599,11806488200064876847136),(600,140203236540631),(602,1135012670756855861),(609,114852638899392178383454245),(611,74357608907455764484284594),(613,15052948535398095282194),(616,5152341175953073637112926468235430),(620,5071211541165059919798140304507026),(625,186923151450197),(627,837765198806908986),(634,103367511432038939215175750),(635,74355727132375418844422291),(636,9408884439713511563414),(638,1040472),(639,7748464846418852977324119278141534),(642,999917878962077846),(645,1013428126947205273),(673,69218825353623829635694676),(675,64877964754985),(677,66801232054392092378579076),(685,38388006945207401260097577),(691,262472305979671137239970709570),(701,7896021708000048857174),(708,1135030266232471708),(709,95118293147793),(710,1396185707433091110),(712,77077138554231572078747805),(714,1720444884832141391),(717,1040488),(718,1648378493627318318),(727,1144037465621479582),(728,123159665344601),(729,126456052408487),(732,29231449010015568176303442095635418920425508503558),(734,1022576860345975360118189383733),(736,1040449725516931225),(737,1053962173800874068),(739,7919673385),(740,9076798002144061104275),(742,11806488200064943972400),(752,6912663593),(759,37178453918299658996064292),(760,628943362507443418936215150755),(762,107598382910851808959569961),(767,3547451),(769,1031441426414936227),(770,1062977070777794724),(774,1026919682362122292),(779,1071984270166769830),(781,1071983719336976550),(782,1878070871991222332),(785,56631627546665),(790,963886876409471060),(791,8523427186985137283222),(801,6778445865),(802,28683330126454147512456834814838543505086860214290),(803,68623971450508982361529346626880462888),(804,1135035763589218428),(807,8744815141316982169778),(808,3501383072076922303766703468608220642710798359),(809,8670825501389309190301),(817,269902968788186869195566759980),(822,75566940623002805772632227),(823,1139541012483776675),(830,1053962173263577112),(831,70126220762173494709846185),(832,9335178535358053064861),(833,71333560125763489614766213),(835,14093884496543895527471),(836,1648386740300103726),(837,11806353092076257116185),(845,8560329682331811127429),(846,7969817691493806317718),(847,631423777496863933121885970598),(848,127008962683044),(853,8670816488142069334179),(855,9076811514592278274246),(857,1144045712361414830),(864,126035128795223068785541180),(867,9335119977568653639776),(868,15938536383717355175986),(877,77077544224957612397109392),(898,12618144956902162473030),(901,11437445230550093021225),(909,2023512),(921,226503422304309),(934,92369244815400),(937,1099007517265797284),(939,139105067114622),(940,9224227824150620053674),(947,1720444884026638398),(948,134705677983913),(949,140204578537635),(950,15385147560759206051865),(953,76776124651994072158019710),(956,95668116070537),(965,9408663734191557648528),(966,117657945686101),(967,1044961022799421613),(969,71333523232275341860118673),(970,14794766178158820032578),(971,15089733908562725355524),(972,15089787958356128956422),(973,26599504284294885283332128),(974,11400650838089163898940),(975,3481897),(976,14610172612439680614406),(977,3449173),(978,3547417),(979,69822587350213885338714246),(981,14351918195407746891782),(982,2150158270771006118235229424582662),(984,8560158545546373832840),(985,1008922873286893592),(986,75566940623001156505264311),(987,3481959),(989,1148520721598955670),(990,70730425507637967457575008),(994,3449113),(995,4685765761137155350569),(996,619044375591205964700001263766),(997,1531272257522516045),(998,1008876143438897217),(1000,5704704025),(1002,3514711),(1003,3252519),(1006,176475643240501),(1008,2531625),(1009,3547433),(1010,1139539363417989216),(1011,3481901),(1012,193133457167108237248782532614),(1014,1013431976714305689),(1016,140202094854230),(1018,18135842874288826065534984),(1019,1031425481348817032),(1021,70126146975197199200444552),(1022,1040450275608289427),(1023,843864),(1025,3449143),(1027,3547447),(1028,1396185707433091094),(1029,815242252061605928),(1031,6899911046515867852950),(1034,15436791927),(1039,604181238061297200778131513478),(1040,3547457),(1041,55616971036922052972101768),(1042,138552827412568),(1043,139103724937429),(1044,3252549),(1045,70729687561297332601552920),(1046,9076667381809868628134),(1048,8449410519962276364451),(1049,33551602663466231138893870),(1050,14610298737421724516418),(1051,125352782102624),(1052,119686534126683053747281926),(1053,123315045777652445849600045),(1055,8117522257819062173820),(1056,564532698138107373520033136656),(1057,3252585),(1059,9298167914030587977789),(1060,68725651234869),(1061,9224218816401341014189),(1062,425883413369146834369548369936),(1063,3383639),(1064,63475342889754390547310885662106796150),(1065,89070240825423),(1067,1099008066954502308),(1068,1040455223477846212),(1070,1031430429822328876),(1071,774708206148550700),(1073,123157450342496),(1074,3514721),(1075,756693807639068712),(1076,3416421),(1077,309521886043808464729033637924),(1078,3383655),(1079,1144003375592931454),(1081,1026909785281298532),(1082,89070912028804),(1083,631414406587574302241830600838),(1084,1035916984536039526),(1085,1603340847884836900),(1087,71032730632416633300484259),(1089,959366237305110552),(1090,963859390498111574),(1091,963859391236481110),(1092,810737003167514676),(1093,864780198695960640),(1095,729666712316706840),(1096,1134996176338190460),(1097,954852191243370580),(1098,563009331009069092),(1100,309521885637935054162676383776),(1101,1144032516946206839),(1103,309521885896220999688657412137),(1106,8080529691580627828893),(1107,75564763632451740893315206),(1116,65893984305373307922112576),(1126,57430765657768410838335546),(1128,1134996177076559996),(1129,63473212966842433501781209536843579458),(1130,65894279507321682803384404),(1132,8302034752697527656605),(1134,9335038892430503157900),(1155,1040457421293019305),(1157,529902416081260367648156778536),(1171,47152018080079915230937104),(1172,1396149973036736550),(1174,8560320698775009304709),(1188,1396149973036736534),(1190,129208119943341),(1202,9408708773487305965718),(1203,38388006873147058308923428),(1205,74357940935343790536409266),(1216,1148521271623344298),(1218,8523653161),(1229,38388006945207401595723824),(1231,9003002018649834406021),(1241,4706091024355384699193780942069913),(1252,1144006124372000887),(1254,1103508916728684713),(1263,109413689352324),(1265,1031445275444158674),(1267,792721505616273548),(1269,986391134744920196),(1271,819754648856576054),(1272,37783433323407698110595117),(1273,1148520721598988442),(1274,63140905975317195086882775011005268013),(1276,1053965472738410592),(1278,9372081002112122069045),(1280,1135012669683114037),(1282,1053968771273293926),(1284,61964385023750113577902213),(1286,9372080991117005791285),(1288,9408938482908637126819),(1290,1040449725718257817),(1313,837769594772398143),(1314,73752924596187718491054169),(1315,1044952224827121797),(1316,117657945514073),(1317,52594619603403980974112900),(1318,8523224525002375504008),(1319,1013405584475791494),(1320,584365431650461100515561529484),(1321,3416373),(1322,7919689829),(1323,1711436585125773371),(1324,3449141),(1326,3416405),(1327,869292046472691846),(1328,169328817659957),(1329,1387141674538803236),(1330,3481957),(1331,2924853),(1332,2629913),(1333,3383607),(1334,2629943),(1335,11843341154166113714214),(1336,852071),(1337,3416445),(1338,11437553318590417379366),(1339,126455985225830),(1340,1715907196317302816),(1341,101166412513425),(1342,584378427639960483573290868876),(1343,169333179768885),(1344,69822255308815611099938950),(1345,8375632551966338752644),(1346,1053968221517422755),(1347,8560118005452541993105),(1348,6899897528018927386668),(1349,9298194946623871098933),(1350,843877),(1351,11363649245956354228269),(1352,11363757354887399489581),(1353,14362787959),(1354,11363464594523139973161),(1355,10330793722806957973526),(1356,15237560108916392214578),(1358,8560329700476840099990),(1359,9076798002144061595846),(1360,3547445),(1361,8302034750497363517593),(1362,959355791609102360),(1363,842272647395246120),(1364,76473782561670215822180509),(1365,1908839),(1366,74356833937021490886369432),(1367,127008962683053),(1368,9076870067985375895718),(1369,1777791),(1370,3383679),(1371,9076770979996407218326),(1372,8375812720143709257879),(1374,106389051208817214545461265),(1375,609122116668419432823647404168),(1376,837758600931737658),(1377,73752924596188818204934349),(1378,1777782),(1379,954858789118541908),(1380,7919558741),(1381,1044958823105216648),(1382,2629941),(1383,8449401514412490408072),(1384,97318120980524),(1385,73752739984614748943884384),(1386,7859141725702904266888),(1387,140199947370550),(1388,8449631219982644854916),(1389,279256165937225750),(1390,14020097521898190503981),(1391,74053606357933454424907910),(1392,1031427681110368419),(1393,1040450275608510614),(1394,9002857885867424686243),(1395,4706083584322330994628697533776004),(1396,869292046204256390),(1397,123159664853081),(1398,9371810785588751483025),(1399,8264871011734195830873),(1400,609123930057148854766536884358),(1401,69822587350204539489927302),(1402,74355727132375418508853392),(1403,7748452466112061082368607945441398),(1404,7010591510957722460310),(1405,852055),(1406,97318121750662),(1407,332152148266247925844697762570082508513316),(1408,1053962173935091798),(1409,70125667260751747770007684),(1410,107602884474902175663259684),(1411,1008906382290632758),(1412,9076626847213192241302),(1413,7895936130260004798553),(1414,1044961022799683748),(1415,11437373172956055093273),(1416,97318390186118),(1417,11806353092076122800153),(1418,37783433305408694911647804),(1419,1711436584052031547),(1421,1044961019779457187),(1422,9408668240540568117398),(1426,292768064196681769),(1427,109412682227752),(1428,1139537714687156397),(1429,9003074085041173471428),(1430,852023),(1431,139103590695076),(1432,14020088511400132649020),(1433,1148522920622030982),(1434,7564011846468275347613),(1435,609137229680181815514833797252),(1436,1135006073687121981),(1437,76168082591883120215760956),(1438,128654404575399),(1439,869290396399935622),(1440,1135009372758876221),(1441,9076667381809868628118),(1442,8560118009301034098824),(1443,837768498280669245),(1444,720983),(1445,7919640663),(1446,1026943871617933408),(1447,1148547113166889158),(1448,1044961020786155693),(1449,8634058123378244501636),(1450,8523669605),(1451,14093884498192760496190),(1452,138001259675772),(1453,1044953874094497928),(1454,1950094376739184676),(1456,7919640661),(1457,837764099160416317),(1458,1076460377775333541),(1459,1139541010738348096),(1460,1008910232527306796),(1461,9297996750854388424749),(1462,9224227824150619988131),(1463,9335092958719466979496),(1464,1044962122311327910),(1465,8781695141207789469911),(1466,1062977070777671843),(1467,11806208974137992618001),(1468,64986773391292577327947926),(1469,1044961021926940841),(1470,1062977070778040533),(1471,56221692169610204904169533),(1472,9224218816401340883101),(1473,1053962173263740972),(1474,237708063293524588112805756934),(1475,138550613131388),(1476,8634058123377103831192),(1477,2398355981899552628777),(1478,725165861937872960),(1479,139102448779348),(1480,73751411796522344006361252),(1481,9002857885867424719011),(1482,945879886451055117350778314799),(1483,94905362591999278646181930),(1484,1819515279467397166),(1485,8670825501939333521581),(1486,7822284280641524047925),(1487,1040432681274597526),(1488,40878466961410820043467013833714229301),(1489,1711437685778645052),(1490,1031425481080356997),(1491,1053962173263904832),(1492,1053962173263806516),(1493,999917878961954963),(1494,9113493306615820222627),(1495,2555776747748960717202868393869318),(1496,77078097843478997297979561),(1497,75564763632451740893388934),(1498,14093884498192558989367),(1499,139105066270805),(1500,9003074086690306425001),(1501,1099007517265797316),(1502,11363757328498919055396),(1503,6510256183),(1504,8523220020303370723478),(1505,1391671665398423588),(1506,1711436585126092860),(1507,940942028867007175288410308644),(1508,1112505668474814553),(1509,127008962699430),(1510,7932928714643804045465),(1511,70126146988706898839314566),(1512,1387141124380270633),(1513,9408695264887715373203),(1514,9003056068993060470917),(1515,121504423960629),(1516,1071984270166646947),(1517,1026926276076109865),(1518,71334187369106840803901597),(1519,9076653869361651851427),(1520,9003056068993060610181),(1521,712789),(1522,7932955736791659724953),(1523,257522057164172485525500239908),(1524,89070979194964),(1525,1031448024156119197),(1526,1062975420302172324),(1527,1130533264211386532),(1528,17047535735),(1529,1148548761561784510),(1530,7969961829224420925593),(1531,68010268680586249578479773),(1532,6980042807),(1533,17047142519),(1534,1013428676703101064),(1535,139650124685438),(1536,130857387352227),(1537,8449478083853298319529),(1538,134155788370125),(1539,8523251547150365376681),(1540,89070643503128),(1541,64878099079256),(1542,9408668240540568117401),(1543,562187348620351752458918858299258488676434),(1544,24483625881570601938845702),(1545,11806488200064943906857),(1546,139652272398462),(1547,14094388902452215595102),(1548,11363757329598632009764),(1549,9076793500193768792262),(1550,9335178535359059820717),(1551,14093884482798926413883),(1552,8449451059506754953373),(1554,628941247846624910751009652919),(1556,1711436585125814331),(1557,1711436584052023349),(1558,11437512780696078565398),(1559,169329153237045),(1560,8523251546599669833878),(1561,477897147109416773485173669941),(1562,1711498158918041660),(1563,8264983616569360810080),(1564,70126147110307387849490476),(1565,1026915284315185189),(1566,229252201357362),(1567,1148545463832297670),(1568,314467298823712513132631269408),(1569,8560118009301034123417),(1570,14093884498194169839678),(1572,1008892082800304153),(1573,9076843046387410395302),(1574,74356833941526190629372056),(1575,1040434329870999715),(1576,140203236565207),(1577,8412557570256535322668),(1578,11437553318590417379350),(1579,68626385290013864731876430770409496629),(1580,963875881293094976),(1581,855784546460819582),(1582,9408947490659057287334),(1583,9408938480159858057399),(1584,792376530320781445275872280607),(1585,9408870918461617520724),(1586,140203236565190),(1587,1745049),(1588,123158255353952),(1589,1891642144012861500),(1590,140202765713472),(1591,1711436584052260924),(1592,119688341966159519812812806),(1593,4612100397975174750249),(1594,6980165720),(1595,6980116565),(1596,887309743919513732),(1597,16979329103),(1599,105565330800704),(1600,1391648023146627120),(1601,65289927187904618030112904),(1602,9335047891933444989085),(1603,104465954168967),(1604,11363464595622852927529),(1605,1098996520874254493),(1606,99516675235924),(1607,89070979194932),(1608,1044956624082018502),(1609,14094388937636923261046),(1610,123159664336981),(1611,123155503587413),(1612,209460992057380),(1613,139650191237145),(1614,12214919256),(1615,100067101573164),(1616,55531847458857),(1617,25994783057009696403808272),(1618,130307497607292),(1619,1099008066954502349),(1620,1031423831544315944),(1621,1040453574210543766),(1622,1711437685778513980),(1623,1044961020786090148),(1624,11806208974138261184544),(1625,7919542297),(1626,1053962173263708200),(1627,8043699253277296402579),(1628,75566940623001156505100451),(1629,139649520173100),(1630,4612235508163488948260),(1631,7932955736791659724959),(1633,1908824),(1634,14093884494344268292155),(1635,14093884496544901898271),(1636,127008962420909),(1637,4259615216634865379300079022350520556188090398),(1638,8523522073),(1639,9076622342513851834518),(1640,16979574848),(1641,11806208974139200757801),(1642,11806208974139200626713),(1643,186922882998339),(1644,1585320401054588960),(1645,450648562306868671158067568681),(1646,619044377583409274917980520580),(1647,123155503898709),(1648,77077581321130277935513686),(1649,1044958821762670728),(1650,1144041864070701175),(1651,37783433305410894136254524),(1652,57430876338236702393180260),(1653,42208100642531449852036821725117202564),(1654,1108004270019068039),(1655,9224227824150619857043),(1656,5071211536932491250450796930990230),(1657,999917878962077875),(1658,71333560112247742191992966),(1659,1062977070777933957),(1660,9003002018649968648388),(1661,9371990948261516992612),(1662,74356907868128918665347224),(1664,9224444023324234522794),(1665,11806479192865823391789),(1666,38388006945207401595723808),(1667,8375794705194437501081),(1668,1031445275444175061),(1669,9076838533990817644696),(1670,572008833682432038),(1671,119997251088371914985488388),(1672,51176860029094566965616109320518287364),(1673,623995531064045219454630731900),(1674,63307059402984346203805621696369721350),(1675,1711436584387829820),(1676,12482969658),(1677,106390084249006641368006681),(1678,1711436585058664493),(1679,1387141674270367780),(1680,7919689769),(1681,843817),(1682,8523427204578195865762),(1684,1139548160047939772),(1685,6862936449039901311034),(1687,1071983720075550825),(1688,819754648856666166),(1689,1108014716520554662),(1690,8560158544446459527332),(1691,15772475607),(1692,9335178535358053187741),(1693,9335115478367945400516),(1694,139103724937412),(1695,982954919004746136508650536964),(1696,9408852906269715611846),(1697,10883930309550351187974),(1698,8523220017553987543176),(1699,65288746528717261757423752),(1700,842273198024532022),(1701,314474552747727231760135004205),(1702,7919640601),(1703,968391031162069145),(1704,1711436585059000380),(1705,6715389554328785559589),(1706,6980116505),(1707,9408938480160462266546),(1708,8338788606713825362083),(1709,138002401026172),(1710,69823915515782244624121992),(1711,9298113881829370470453),(1712,73753109063630655013429458),(1713,9297992278594801811496),(1714,7969822190145161576581),(1715,1482905),(1716,6789185538380017156230),(1717,8560118009301034107033),(1718,9003056068993060733037),(1719,720949),(1720,604184563013161039129321316486),(1721,1135032458745151529),(1722,55531847098393),(1723,14020097521898190544941),(1724,8264893536879158263904),(1725,9371761233896812986494),(1726,70126146975193350909526149),(1727,1031425481550143621),(1728,9076653869361651925139),(1729,70124486732196270763475077),(1730,8412526010422581198900),(1731,9408668240540568248489),(1732,1107986675685277831),(1733,125356473598052),(1734,9298023803244316696600),(1735,999917328065290387),(1736,9076870068535265927331),(1737,210015244378174),(1738,609136625549358428175966994597),(1739,9076640358562769789097),(1740,1112518865903722660),(1741,1062978720045375657),(1742,8670965113527781843101),(1743,14020088513048997437500),(1744,941344691298836612),(1745,129208187396309),(1746,8264871014483444662368),(1747,794711),(1748,229252201357348),(1749,1008895387510186080),(1750,1387177409069359140),(1751,7564011843719496237213),(1752,9371972910221762240575),(1753,226503422287922),(1754,8523620377),(1755,1144040755968016425),(1756,13540261456164526620678),(1757,69823841719803698333499526),(1758,14093884496544902397999),(1759,140203236540614),(1760,6913007701),(1761,123156175200352),(1762,11363757354887802167341),(1763,1855551770315907125),(1764,38388006913679454955216932),(1765,1058449279075770522),(1766,579421832369809290518511001762),(1767,38388006945204652346851364),(1768,53171067135856878937267547814341312518),(1769,1711436585864364092),(1771,196266852524068),(1772,73752444949314404688830619),(1774,8264956589474239889504),(1775,6980042805),(1776,6789163017082942587014),(1777,1026937274548166740),(1778,15637332056),(1779,11806208970289970487328),(1780,8154415749262129758261),(1781,7969961814379738636420),(1783,76473634906640188268044451),(1784,92369245077544),(1785,619035913036677177452637946002),(1786,8523620439),(1787,105564391399488),(1788,117110874513472),(1789,123159665344630),(1790,117661972045908),(1791,14093884494345342312510),(1792,1031443076219535558),(1793,123156577443936),(1794,125909182128261),(1795,1062977070777532549),(1796,37388918837542396735250138798589280390),(1797,6789194545579271716969),(1799,8449581680389763965081),(1800,11806479192865823367209),(1801,117111344349337),(1802,1008923425392238688),(1804,138552827412577),(1805,9297996777242667491372),(1806,76473634929158186404896931),(1807,1026943871618039904),(1808,11363487112521276825641),(1809,21104030026465537764156835046432874537),(1811,8449369984816246890548),(1812,8449455562006669369497),(1813,954862637677748308),(1814,70124486763723117422739619),(1815,6789226070776663490694),(1816,963873136205570134),(1817,4248464844534060541382599131103583094450618374),(1818,10921224619164856254472),(1821,8560325204021756665958),(1822,100065826226228),(1823,968374536876777616),(1824,75566940483364826897465478),(1826,34896920023597756766139211120558494572942580891672),(1827,887299847174111366),(1828,864793395117391933),(1830,5071211541165355067697819817230470),(1831,5071206580638862285372638771953833),(1832,8523251546600475345065),(1833,9297983254902872915992),(1834,604186074318050032504494243974),(1835,68010047171014384816431240),(1836,8449437548707067486344),(1837,8449568145399344210054),(1838,604182749218571719064599896198),(1839,69520134417270159623110700),(1840,1008923425392271456),(1841,1950127362490671140),(1842,4686036000205347135533),(1843,842272647731716180),(1844,70126147110307381473869868),(1845,6715389530690023825462),(1846,229256563482677),(1847,176480005349429),(1848,74357940935341590908985522),(1849,9003056068993060806852),(1851,1144036915530088593),(1852,8375794704092509691997),(1853,569518312055557765267955957804),(1854,4990052186446854482382583170777220),(1855,9335151509363249078453),(1856,968378385771700377),(1859,4686036000205011591213),(1860,524944007385756511821154271316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480546 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad43998d671305 0x1ca437d8595133a 0x31143438160857f 0x25ec1b4881b1152) (w 0x26a422882ab06ba 0x231c4cc89a308a6 0x1bec15f85130e52 0x143c0318bfd008e)) (q (w 0x14431c844909fa 0xbe63d985b500fa 0x1fb440d85590c39 0x102c0ac85a71ba2) (w 0x222418585db1ab2 0x3440618e271186 0x1d7c207823f0342 0x18c5fe81b11c0a))) (q (q (w 0xafc17c803d0a1e 0x14431c844909fa 0x5243d985b500fa 0x18e41438449057e) (w 0x5263d9807d00a2 0x2c0c12480f91c11 0x395c3fd804715fa 0x14dc702806317fa)) (q (w 0x1ecc17cc3570c72 0x3742224c07d00a2 0x206c4548415198e 0x1ca437d845186d2) (w 0xd740f682aa88df 0x268c237897b0953 0x144c02888c71332 0x18c5fe8047057e)))) (q (q (q (w 0x112427e850f00fa 0x582237c7b30b6a 0x1d8c343860b14de 0x12de39486fb188a) (w 0x22a441082710825 0x64417b84b71162 0x8fc38f80d112fa 0x2ff428985b50df6)) (q (w 0x11bc01e80630a1e 0x13f403e82bf0292 0x1ecc2da82870892 0x237c25488c28293) (w 0x11c237803d0292 0x143c028806317fa 0x16d427e82bf0a26 0x1ecc03e82870892))) (q (q (w 0xdfc0a289e6807b 0x16cc2058095070e 0xae40ac82450412 0x1d7c20784131ba2) (w 0x29820a2c30b00c6 0x1f740a2414994a6 0x6840618b0303ba 0x283c14385b51272)) (q (w 0x356c70288f111de 0x14431c8ce3087a 0x13f42898a2908a6 0x2ff401e84491356) (w 0x1ecc03e853700c6 0x5662548990828b 0x13f42898a29028a 0x23c403e80510f66))))) (q (q (q (q (w 0x20642dc4145807a 0x56437d871f0b7a 0x144c51484531476 0xbe45fe89ab09fa) (w 0x1ecc2da853700c6 0x23bc507805100fa 0x5144e1873511e2 0x21c038403d807a)) (q (w 0x87c20582910516 0x114c12282b30b66 0x19d40f482db026e 0xbe4702895f1346) (w 0x11c31c8ce3087a 0x1c629b806317fa 0x311473d858f11b1 0x1c7c11f8ab50b7a))) (q (q (w 0x4de39486fb0e66 0x2a2411f827312b9 0x4dc03e80510bc6 0x103c03881b108a6) (w 0x2ff4702803d0ebe 0x18c671843d0a6e 0x13f415f85130c72 0x1f402882f9050e)) (q (w 0xa6c5c240718f66 0x10546308b97013e 0x20842ff82f10826 0xb6c04d843912f6) (w 0x1bec463899512be 0x7fc69541378e52 0x29ac2de8a750c8e 0x88437d87330e3e)))) (q (q (q (w 0xcb20a2c5130e52 0x91421c81ff100e 0x25f40f482db05ee 0x25ba0acc63912ba) (w 0xd7404d81ed0556 0x1c409b814502b2 0x13f40238513057e 0x12f403182f917fa)) (q (w 0x178c3d985b50a6e 0x1bec028863900fa 0x183a038c03d050e 0x200c3db88ab1bfe) (w 0x113c53a8a3b100a 0x26440ff86850c22 0x2b3c35a8bfd1356 0x12f403182f90136))) (q (q (w 0xb6c31c86fb0a6e 0xf4038843512ee 0x1f402887b3050e 0x33c40a08386807b) (w 0xd2c15785fd0d9a 0x1c618287190202 0x19cc3328e7d1969 0x219c2ed81b500e2)) (q (w 0x1c6421f80c30696 0x22f448d89510202 0xc1470286370a6e 0x7fc625809480e3) (w 0x8a4117804301fa 0x175c5c28039012e 0x1f7c5e48a271bce 0x27941b48d231036)))))) (q (q (q (q (q (w 0x1443d985b511be 0x144c1eb83d900fa 0x8a204dc1cb0582 0x206c3ef8de70072) (w 0x36a409bc1cb0582 0x72c04d81010e32 0x1ecc2da830500e2 0x14431b803d00fa)) (q (w 0x144c1eb83d9078e 0x38d45e5409b89fa 0x348c6f389a90072 0xda4160881b0fbe) (w 0x231c4cc89411346 0x1ecc2da809b1aa6 0xf54136803d00a2 0x13f428983d707b2))) (q (q (w 0x10fc6918a0a8137 0x235c4a5899d13fe 0x144c04d81458a6e 0x14431b83d509fa) (w 0x26e3d9807d007a 0x56621f8d23131d 0x1c40b488c51312 0x14431b8537007a)) (q (w 0x38f41e3807d0f66 0x144c04d83d500fa 0x37ac09b409b89fa 0x348c4dd8bc90202) (w 0x25f427e851306d2 0x250c46589b1136a 0xf5c04d8a4302d2 0xf42da83cf07b2)))) (q (q (q (w 0x1ecc0288e050a6e 0x251c228409b80fa 0x4de39486fb1176 0x1fb20acc8c502b1) (w 0x8fc2c785590342 0x2ad45398c45195a 0x1d3470888191036 0x252c09b41b18df6)) (q (w 0x16d404d81b1164a 0x26e01e807d0f66 0x1c64a080711285 0x397a09bce3112dd) (w 0x6c611f8d230186 0x216421f843d0155 0x2f2c22980450d5e 0x4dc11f81b10e2a))) (q (q (w 0xf5470286370a6e 0x10fc69189c08157 0x40438c834b008a 0x2ac52189bb1bd6) (w 0xf427e851300e2 0x14470286370a6e 0xf1c04d807d0f66 0x13f2038c3d5079e)) (q (w 0xa2c43340ab8a26 0x24c3f942298186 0x15643f68c2f0b1e 0xa6c0b040938df6) (w 0x20845cb8c450826 0x225c4518405156a 0x250c1788093195a 0x246c49e81a10452))))) (q (q (q (q (w 0x1bec2da894b1176 0x8a629b89b282c3 0x3494138c28b12bd 0xf411f81b10452) (w 0x1447028637097a 0x8a63d9807d0136 0x1ccc66d84291c45 0x1ca437d832705de)) (q (w 0x144c114813684e7 0x381404d816104e6 0x1c427e803d00a2 0x10fa09bc7b300fa) (w 0x265469589c1008a 0x348c0d080931376 0x18dc29b85e3047e 0x1f427e851300a2))) (q (q (w 0x10fc72240938f66 0x1ec46388df1a46 0x38cc55a8821006e 0x24c65688971146) (w 0x5841398145026e 0x18dc29b803d0b6a 0x144c04d80511c0a 0x1bec03e807109fa)) (q (w 0x8543bc407b8f66 0x24e692850b08c6 0xc9c0d88bcb08a6 0x12f429b8e690452) (w 0x1ecc27e85131c0a 0x18dc04d807b0e9a 0x4de028807d007a 0x5164d181691311)))) (q (q (q (w 0x38f429b816902b1 0x18dc03e87b3028a 0x3444c4414580a2 0x6440498bca82b3) (w 0x2702049c537131e 0x195c2c68b751a4a 0x29cc2098ba3044e 0x22c44548821100e)) (q (w 0x38ec4ba4161864e 0x1d8c2c7868516e6 0x5640498161188a 0xc9c38f823f1a46) (w 0x1ec3a68137028a 0x12f429b8729007a 0x144c04d80510c6e 0x1bec03e807109fa))) (q (q (w 0x2a1442c40718f66 0x34dc21f8d250d5e 0x348c51d871508a6 0x1443d985370c6e) (w 0x1c44ac88f100fa 0x1c42898a29007a 0x1ecc3c0803d89fa 0x386c1cd8b6a80e3)) (q (w 0xe3c115892280f7 0x24e03d8b1b170e 0x3403681f119e9 0x4de15287628137) (w 0x70a0a2c34f1c5d 0x1ca450741598412 0x1cb46cf41618b2a 0x257c728897482d3))))))) (q (q (q (q (q (q (w 0x25e43bd89708363 0x1cac245879483e3 0x1d443aa86c10846 0x826539816914ba) (w 0x195c0c58ce913dd 0x32431f8d510362 0x1e5437e8dd3114a 0x5a42b28721047e)) (q (w 0x2974539820919ae 0xae404e811b0f86 0x46e28f83a505fe 0x29cc6e985e90c51) (w 0x1e6c39286fd1036 0x147c08d87210832 0xa2c210411b954e 0x22fc45b80c901b6))) (q (q (w 0x47c0008005000e 0x204440988430236 0xf1c66687d107ca 0x29a45bb400186ce) (w 0x2f3c4734005809a 0x22dc392861f0c4e 0x2eba003c037117e 0x400280070fa2)) (q (w 0x628f8367199a 0x7c41458b511b15 0x374c27284330bd2 0x1db4390823f0d76) (w 0x1f0c30f8a5d14e6 0x40b381150e4a 0x1eb2000cccd0a3e 0x29da003c49d0f96)))) (q (q (q (w 0x314c3798b2b16ea 0x36c3cd84330bd2 0x1bf46e9861f0cae 0x147c3908725047e) (w 0xa7c20c881b14e6 0x1dec49940018002 0x27a43bd89f6806f 0x46e35b8720809b)) (q (w 0x24cc4d28c211459 0x254a0d8c65f0ef6 0x28e20d8c1b10ef6 0x256c4d6893b1842) (w 0x46c3a7865f0362 0x31bc0d8c5610a3e 0x59c08a42298a3e 0x1e9408b8115975e))) (q (q (w 0xb043e882291146 0x41b38ccd058a 0x1408a42298a3e 0x1f143a881170362) (w 0x206c40e86b714e6 0x8a420c83ff0e42 0x147c0008367199a 0x20a421b879a800b)) (q (w 0x198468e8169106a 0x1c8435b874f0cbe 0x147c025881b14e6 0x13420c881d0f8a) (w 0x29cc3a88b310362 0x1064390881b0d6e 0x147c002829f07a2 0x1d52000c001199a))))) (q (q (q (q (w 0x5ac68d40058cc2 0x22843d28865022e 0x21ba025c51d1146 0x55c05d804d81b6) (w 0x9fc145857900de 0x1d1c51989791276 0x4561d287430e8a 0x1eb20b5c5650009)) (q (w 0x2d320d8c9e511be 0x28bc728822999c2 0x1c8439286fd0c3e 0x147c3bd89a50457) (w 0x40c682ff078e 0x189c67d42738fa2 0x2fc430f8e5112b6 0x26b4143c7210e4a))) (q (q (w 0xf1c66682731466 0x147c000818d05fe 0x628f8b490fa2 0x36c6c586f319b9) (w 0x2db43bd886284e7 0xa9608a83a503e2 0xaae06d831f19b9 0xa92157c5151691)) (q (w 0x27bc17f8c5b149e 0x33340f88b6d04b2 0x33bc17f837f0736 0x2db443142a58712) (w 0xe241cd82a512e2 0xf1c00087d1006e 0x2db4677804c806f 0x333401b89791276)))) (q (q (q (w 0x41cd8389078e 0x96409d8382806f 0x28cc4bc893b149e 0xdc3a1811511ea) (w 0xe6c1c483c7199a 0x14741ff40378002 0x2dc49e404d806e 0x36c42f411592e6)) (q (w 0xe544ba42a599de 0x317c30f862509f6 0xd3c49e831f0e4a 0x1f24171810b057f) (w 0x1c4c15281bd0382 0xe6c086804d12be 0xe041bf80370a3a 0xbfc1e380010712))) (q (q (w 0x26e33d809a8217 0x1c94313814510cd 0x316c1398cdd0646 0xa9617f80db13de) (w 0xe040968cef0a3a 0xb8e66682ff16da 0x13417187131a91 0x41c483c70216)) (q (w 0x9fa01bc23f006e 0x33bc096886f0136 0x24ec5b6825f114a 0xe041bf803712f2) (w 0xe2417f83c7199a 0x21ba01bc0010736 0xa2c026c0db0192 0x1d0c4bc893b0137)))))) (q (q (q (q (q (w 0x3334000839b006e 0x33343bd8a128003 0x24ac171884c806f 0x1c0459883890736) (w 0x33644308a730e42 0x1c4401b8a03031a 0xf1c28f8b4913fe 0x119c040807f00ee)) (q (w 0x284c3a1846b08d2 0x1a000cccd0002 0x2652003c72f04a2 0x147c000803787fe) (w 0x94634a87748217 0x1bf444c89a90b1e 0x2d840c685610df2 0xe3c39783c9134a))) (q (q (w 0x147c1e3877b0216 0x218455e8b128217 0xf9440982091036 0x63428f8ccd175e) (w 0x29cc59842098ac2 0x147c58987211036 0x12c598872085f3 0xbe414f820900ea)) (q (w 0x12e0c6851f199a 0x1d628f80011a31 0x9ca104c8150e41 0x28c60842738192) (w 0x45c27085c5090e 0x1e943d18865094a 0x228c44e88a11132 0x2cc40c6856105f2)))) (q (q (q (w 0x147c390822b0d76 0x147c39086ff05fa 0x1dec051c72f071e 0x42c03a83cb079a) (w 0x1aec58a410b878e 0x45e14387211466 0x1cbc1e489ad05fa 0x147c08589c5071e)) (q (w 0x42e00083c7199a 0x26f2115cb3506c5 0x2a4a143c995177e 0x26a430f86950502) (w 0x26945b086fd0e4a 0x1b7400082870792 0x28a143c51f0216 0xa1c03a83cb079a))) (q (q (w 0x45a03ac77b078e 0xe3c1e489ad0a3e 0x1b843938075138a 0xf1c66680010216) (w 0x1d64ff81b08003 0x43e88d6f12f5 0x147c6b740a38a3e 0x19ec03387928217)) (q (w 0x2ea417088890976 0x229c14581330262 0x26041c0891f1736 0x12c18283891672) (w 0xc9c3a583c712fa 0x230c4c188c50146 0x12e000877b1316 0x1bf42c78251131d))))) (q (q (q (q (w 0xe3c3978b611132 0x28c38983c70096 0x262c2b0851d031a 0x7a025c0010ef6) (w 0x19ec6778bdd00ce 0xa2c1d582e1090a 0x1ae03584bb11ca 0xfca025c10b0095)) (q (w 0x339a051c1770aa2 0x1dec4c585610a3a 0x12c3a18b410e4e 0x12e085874b0002) (w 0x408bc10b1325 0x2b5a000cccd0096 0x28da025c00107fe 0x18943138a3b18a2))) (q (q (w 0x14c70541b18e4a 0x224457e872503d6 0x2f7c65f88cd020a 0x25646b18d9716f2) (w 0x1c4c19380010362 0xf1c666830518b6 0x1ddc4c840538eee 0x14e000805304a3)) (q (w 0x1fc402987771385 0x12e28f804b0002 0xbf472887ff1475 0x14c0d8895880a7) (w 0x44d58a29078e 0x44c8804b0792 0x14e6028a368097 0xaaa143c01b1c99)))) (q (q (q (w 0xa7e0f980c9190a 0x12e28f87770095 0xa1a155c6250e45 0xabc02542878906) (w 0x18841408a3a8097 0x14a17cc7250c3e 0x28da029c7250c4e 0x24e30f86270126)) (q (w 0xda64de83c91349 0x27e2025c10b0095 0x245b0406b80d6 0xf9628e8720874b) (w 0x1d721f9c6710675 0x3b451f44218776 0x108e0258ccd0002 0x28ac1f28d3717e1))) (q (q (w 0x15c413f8ccd0096 0x2edc1dd8d390eba 0x108c6668001147e 0x12c666893b0096) (w 0xa7c57082728847 0x9ce49d88f51472 0x12c6668423022d 0x193c33b827e853f)) (q (w 0xf244e282ff114a 0x108e49d83c7135a 0xbf472783f312b5 0x28ac5db83c70846) (w 0x451f829f0eb6 0x45c0258ccd0a3e 0x45a14fc04b199a 0x12c51f829f0dde)))))))) (q (q (q (q (q (q (q (w 0x61578ccd0002 0xd3c0648d7b0649 0xa7e1dd804b85fa 0x1032211c77b1349) (w 0x26ac211811b8236 0x103628f800107fe 0x22f2211c7d11355 0x10de17e8d89069e)) (q (w 0xc9221fc1e51721 0xbf421f44499016 0x11465698952887f 0x46e28f80010235) (w 0x1c94691861f0451 0x1dec56984510453 0x147c5a4811b0a3e 0x7ac1924451881a))) (q (q (w 0x7ae6b189590192 0x28a20d8c51f0361 0xc9c0f581b1055e 0x1034228893905fa) (w 0x114653c874e855f 0xe9c08d877b1379 0x1aec003836a88df 0x335439082bd0d7a)) (q (w 0x101441087a30826 0x444b88a3113a 0x218a003c72f0a3e 0x197c516863916ea) (w 0x1cbc003874f0cae 0x46c4718a0313d2 0x361c43b809716d2 0x1dec5118953069e)))) (q (q (q (w 0x10dc08d82fd08de 0x1e28f8b490e26 0x46c110877b0451 0x1dec51142298a3e) (w 0x1c5a48228886f 0x2932003c23f0a3e 0x28ec1278ca3152e 0x1adc37e836b06da)) (q (w 0x10143e287210d7a 0xc9c20a8819103a 0x1dec518818d141e 0x21dc043809715fa) (w 0x2d244788d871452 0xe9c4e183b912ee 0x256400089390a3e 0xbf400383271ac6))) (q (q (w 0x2092114c2af081a 0x1c28f82290362 0xd0a003c2af081a 0x42c4c541b187f6) (w 0xffc004897a8453 0xabe28f824f8e42 0x1ffa114c11b0451 0x1dec114440d8a3e)) (q (w 0x42c4c84229800e 0x1216030845e88df 0x1ddc003822908dd 0x10cc30f845e800f) (w 0x28bc2038dbe8453 0x1b3c3bd811b081a 0xbe222fc00709de 0x32cc37e8a3b0d2a))))) (q (q (q (q (w 0x147c3798a370d9e 0x94400386ef08be 0x302c517425188be 0x28c43758a2d0a3e) (w 0xf943bd800708be 0x1c8a17cc2510012 0x2417c86951a5e 0x1c367851f04a2)) (q (w 0x26243778a2884a3 0x94408d843685f3 0x1e128800705f2 0x94651a86f3131d) (w 0x42c28f8b49000d 0xbe62a68454800f 0x326a21bc54f08a9 0x16c120445f800e))) (q (q (w 0x10246bd8ceb055a 0x39441098107020a 0x2fc451585f11782 0xe9c65986f90dfe) (w 0x117c17e834f0096 0x24ec3a588f5081e 0x333408b8007199a 0x3394659404b800e)) (q (w 0x333408d8a330c6e 0x147c05b405b800e 0x41402d8a38820b 0x3334003804b12b6) (w 0x16e1f280ec8097 0x1c0258a3f17f6 0xa7c49d411b999a 0x1c0258a3f0236)))) (q (q (q (w 0x333402d411b999a 0x1d7469b877280b7 0xfcc49d83bb1a72 0x16c37f8bf11456) (w 0x12c51f8bb70a3e 0x3334003811b12b6 0x16e6668007022e 0x1bfc5fd89cd1455)) (q (w 0x256c2068a3d00b6 0x1c846668007020a 0x16c28f86f31472 0x333408b8007199a) (w 0x16a42834007800e 0x4ec16e405b89a6 0x25416c8683092a 0x97c5d4812d00da))) (q (q (w 0x22941c0888904b2 0xa2c4628cef06fe 0x2e1c1cd885e8237 0xb7637c8cb2855b) (w 0xdfc45281c109b1 0xfce73589aa87cb 0xab4572834f07fe 0x147c1c480db0192)) (q (w 0xb040f5440d800e 0x3ac15f84170736 0xc941b183270f92 0xdfc1f281b70382) (w 0x426d840f021a 0xab417f851f0712 0x600380c901b6 0xfec0e0c7d107e5)))))) (q (q (q (q (q (w 0x1c423818d0002 0x3272000c2dd081a 0x337402180450f76 0x36c145851f0192) (w 0x1dec16e800105fe 0x147c1fd824e8003 0x46c182824e855b 0x2ce428f8389055a)) (q (w 0x36ba08dc001000e 0x22245d484bb00ce 0x233467788a51622 0xfec4c08b810ca6) (w 0xd9415783051096 0x2ce4462828b0236 0xe24207810d0002 0x1a000c367000e))) (q (q (w 0x1f44698411b8382 0xa9208dc11b0516 0x147c666834f17be 0xfec6778b81064e) (w 0x4520e0c0070712 0x456003851f0736 0x70408a8d7312b1 0x1b4c03541158a3e)) (q (w 0x1c1c482e280d7 0x2e04035832707f6 0x229408a88a70ca6 0xfec62d86cb0de6) (w 0x1c1c486d3199a 0x1ae000877b0236 0x2b7c67781f51111 0xa2c15783fb1702)))) (q (q (q (w 0x1ac59c88c50dee 0x1c1c484db0002 0xe3c01b40018216 0x4211851f000e) (w 0x147c1c78d18806f 0x2a2035c0070002 0x82c55688771986 0x7941a78d87170e)) (q (w 0x23c417e8713021a 0x25640498724822b 0xdc03d851f022a 0x403580071682) (w 0x4341154001847e 0x346201bc389081e 0xe3c00087430a3e 0xdc689406b800e))) (q (q (w 0x14a01bc0071272 0x1d0439f86490dba 0x1b34370832703d6 0x1ac3248939006e) (w 0x1d0439f8b4100f6 0x437086cd0e86 0x1ddc28f80070712 0x24741cb891e8003)) (q (w 0x83c200834a806f 0x16ac09740538e26 0x29f4034809480d7 0x24e0008c9a80f7) (w 0x1c1cd809b12f1 0x28fa04dcccd0002 0x4666809b01ee 0x34dc3b98d2881ef))))) (q (q (q (q (w 0x2fc43138a2b1472 0x34e465987251b4e 0x1c1c480f71466 0xa7c4ad8b590a3e) (w 0x26c51f86ef0126 0x333449d8ccd0002 0x189c139409b8002 0x2edc65987250df2)) (q (w 0xbf414f895b0a3e 0x2edc3778c1d0126 0xe3451f89791276 0x333404d89c5071e) (w 0x1e00080070712 0x45a049c1d71a7d 0x60038ccd0002 0x1e20a8a6d1291))) (q (q (w 0x26e60c81d31a21 0x347a07bc1af04ed 0x15bc4fc411583aa 0x197c50d41178afe) (w 0x774121411b943e 0x70610981fa825f 0x90a0f5c4471ce5 0x2dea0fac0a90596)) (q (w 0xc241be41fb8c7a 0x93e34885c28457 0x3a22139c52107fd 0x1a2c39083c70dfa) (w 0xbf400088a31042 0x1dec50c42778a42 0x287214fc00104e6 0xbf41fd8e510ffe)))) (q (q (q (w 0x18e45ba8c8c854b 0x1d3c49786570236 0x9dc15289b90e5e 0x14840008a1f0736) (w 0x9de2908d6e8237 0x286413b811b130d 0x25b414f89a10ef6 0xaf4681411b8002)) (q (w 0x74c6d6429f87a2 0x9cc51742a59a1e 0xabe06f891c855b 0x1d5451785591ae1) (w 0x744516865f0c42 0x1bd43a182ff0dd2 0xafe266871119da 0x156432f89e31459))) (q (q (w 0x26f439787510e9e 0x206c539871f057e 0x1f7420a42bf899a 0xb2c0878ada8597) (w 0x43457587208597 0x36e434442dd8e02 0x324414342e3894e 0x101c5a78d7117e6)) (q (w 0x1ba467684ef0d2a 0xd9637a8711099a 0x28b41b28a8d0559 0xda43a182ff03a2) (w 0x1c446768415078e 0x1c0415f863d099a 0xafc06f8c48857f 0x1dec1ff850f0a42))))))) (q (q (q (q (q (q (w 0x156413a8a2c857f 0xc2c00f899f125a 0x1fd21b2c6e9061a 0x7fc19482490092) (w 0xca617787010c1e 0x9d45088e7909f1 0xb8c1948629055a 0xfc20c8d1d0572)) (q (w 0x20bc436881d113a 0x1e643f98a5910e2 0x13bc3af809b0f56 0xf444718a0313d2) (w 0x1d0c1b285d307a6 0xfe38884cd05de 0x28b431084b10559 0xfa04dc6cf0de2))) (q (q (w 0x296440e8419058a 0xfe3808a610e3e 0x131c212856f050d 0x3da143cc8b099a) (w 0x28b432f81d50c42 0x20e419887d7050e 0xfc624810f0822 0x1c7c04d83650dca)) (q (w 0x1fcc3fc8a6b0fce 0xf441b4874314c2 0x262c31e82ef0596 0x143c2908a0311c6) (w 0x1dec15f836107fe 0x1c44380840f021a 0x25c201fc11b099a 0x1c0401f877b1a9a)))) (q (q (q (w 0x2ce41cd82ae807f 0xb7201fc11b007e 0x2c1a01fc03f0ef6 0x26a204dc77b021a) (w 0x1be437e8a931a16 0x46c086803f0136 0x26e53d8b32807f 0x3de17e834d0685)) (q (w 0xab60d481a7031d 0xd0a15fc63716b5 0x92a16ec1b50372 0xb8e0f6824b8c72) (w 0x1a840f181f70859 0xd9637e8c0a8653 0xdf64de85211201 0x21e41c6c62110e5))) (q (q (w 0x1c7c35c889e87a3 0x7dc0f1842e87cb 0x101e39b842087e7 0x2f1a108c2110d3d) (w 0x18cc5d8440d8cbe 0x82c41144118e26 0x10862ba84ec882f 0x21ec32f878113b1)) (q (w 0x111e2928cf88847 0x22e222fc0df1249 0xa0c3ae856d0afa 0x280409f873d070a) (w 0x222c05d80bd0196 0x117c4bf803103b2 0x2f657189d08177 0x251409fcd2313ad))))) (q (q (q (q (w 0x26ba141c6390c56 0x278c2ac854b0632 0x19944ec8ba7099e 0x2df40db86570ce2) (w 0x14d456c888b180a 0xc40e288cf018e 0x11be141845f12fe 0x4e46028665174d)) (q (w 0x4e622086e3099e 0x2e9c4d781b70a95 0x19d4332831903f2 0x233c6028b7d0cae) (w 0x117c4bf8031038a 0x4fa18cc5590506 0x2b144f183190bae 0x117c4bf800913b2))) (q (q (w 0xa0e14189450272 0x274c18ccdb519a1 0x11bc48182830f02 0x222c06589248507) (w 0xc414181dd08df 0x121e3878c5c8507 0x12764eb848b8c66 0x12d46e444a794aa)) (q (w 0x274a254c96313b2 0x71425487811b6a 0x117c4bf828313aa 0x2c12258cdf91206) (w 0x17a42878519017a 0x27645d1871f0e42 0x22746da89d30f02 0x296405c80bf14ca)))) (q (q (q (w 0x76418d888b0ff2 0xc40e284b10176 0x25fc14189d50012 0x2ee6fc890308be) (w 0x2f601881d908dd 0x187c310848713ad 0x6d40dd84a68963 0x2ec4ed80bd03fa)) (q (w 0xa0c4ea80090062 0x171a05dc45f12fe 0x129e4bf80bd8012 0x2ec4a289d508be) (w 0xa8c3b140bb8506 0x1272141c3dd06d6 0x276c151ca6510f6 0x258c25487f90cbe))) (q (q (w 0x28040da81d90636 0x71406380d31116 0x1b3c22f897f0062 0x1bb44ec86f113aa) (w 0xa8c3fc43dd8176 0x258c25a865f0636 0x27640e281b503b2 0x25fc018846f0547)) (q (w 0x1bc44ea86cf08be 0x275a24ec0bb0dda 0x187c3108519050a 0x1fcc55a871f0e42) (w 0x222c0658a010636 0x276c39484a903b2 0x7141ee8903093a 0x117c4bf80090062)))))) (q (q (q (q (q (w 0x275427486d10d9e 0x2ec37689d90de2 0x27542e38944850b 0x2ec14283dd8de2) (w 0x2ee22f897f0012 0x117c4bf800907b9 0xa8c25489da850b 0x117c4bf81c503b2)) (q (w 0x1bc44ea86ed0d9e 0xa16018846f050a 0x2c12151c03108dd 0x2744223843316e2) (w 0x38c0a987210a32 0xf764bf80091206 0xf7406987810789 0x7146eb89d30032))) (q (q (w 0xa1405d83890062 0x7740dd81d9036a 0xa1622f897f0546 0x37ba1eec4b10e45) (w 0x145c4e884cd0e22 0xf141df818f07ba 0x25fc00c800901c6 0xf744ed43bf8b6a)) (q (w 0x34c4818db50a42 0x240188285077e 0x6ec0ec81b50176 0x25fc15181dd13aa) (w 0x1484391428588be 0x117c4bf800907bb 0x11be48182850c3e 0x274c23780d3077d)))) (q (q (q (w 0x7640da80bb0062 0xa8c0ee89d50376 0x18cc4eb43bf88be 0xc6c3fc8a650846) (w 0x27544b18285077e 0x71415181dd03b2 0x2ec1c4845f12fe 0x2c3c21289d0850b)) (q (w 0xe1c4cb83c705de 0x1ddc1e0874313e6 0x222c0f081b70372 0x249406581530282) (w 0x1fcc53580311206 0x117c4bf81c50636 0x5064ed80bb0712 0x222c0f08cd10789))) (q (q (w 0xc40a080c701a6 0x27620a0c0bb08be 0x2df469e86571746 0x18944eb85d70882) (w 0x240a0871f0c3e 0x251418d8a59113a 0x117c4bf81c5050a 0x251205dc0bb0712)) (q (w 0xa1405d89d5094e 0x9941bf40bb88be 0x1c4c04d83428283 0x2cfc12c83e88137) (w 0xb3414941b98756 0xe44189425f84be 0x2ef2142c2f103aa 0x72c17782030462))))) (q (q (q (q (w 0x57e0af80388463 0x24320d8c7130361 0x133c33e407d80fa 0x14c4332867313c6) (w 0x189c48985d716fa 0x1342151c8f90c3e 0x1cf41d643918e2e 0xefe6d3890e875b)) (q (w 0x244a1e0c91108a6 0x30942a284250b8e 0x143c5758a9f099a 0x1f43af88f909fa) (w 0xfa638b83c10df6 0x18d41098391077d 0x244403e875f07d2 0xefe2668cfc8723))) (q (q (w 0x13f42878aeb0e2a 0xe4603e83c10722 0x1c5422983bf00f9 0x371c48b43bf8a1e) (w 0x225c26183128783 0x13cc62243e98fe6 0x1bec5358ab5065e 0xbbc48b83c107aa)) (q (w 0x24b40ee821a8783 0x86e2eb86a113c6 0xefc48787810781 0x220a1dfc8ff0722) (w 0x15dc47b43c183c6 0x117e06f88f68847 0x1f41df846f91fa 0x117e22f807c877f)))) (q (q (q (w 0x2a8453984c30635 0x163c3b088b11152 0x1a5c25e8a4f17ee 0x1bec45a821b1226) (w 0x363447e87290a1e 0x1a14207891708be 0x1c5c47b8aa51b22 0x166c151861f077e)) (q (w 0xe44211807d0722 0x86e1c8878100fa 0x13d2151c28b11f5 0x9ec1c343bf909e) (w 0xb4453144238702 0x1b14435449d935e 0x13b2116c22d0bde 0x4c00d842b085e))) (q (q (w 0x2622241c483003a 0x24a2253c0090dfe 0xe6447844a983fe 0x2d4a258c8cf118a) (w 0x245221dc4430876 0x59c07a421b8436 0x3a0207ac331065a 0x3ec28444b787e2)) (q (w 0x19fc60344b989aa 0x18ec70344bb8c66 0x1abc2d4818e8987 0x132600484d30a06) (w 0xc6a268c0090e3d 0x384a26cc74b096a 0x1c640808d4f1612 0x14f454c44e586ae))))))))) (q (q (q (q (q (q (q (q (w 0x18c31a824689d3 0x51c2bb89ce89eb 0x676145819c89f7 0x157c4e74501896a) (w 0x123432b88d316fa 0x32b45d18d1d0a17 0x1fcc52c8ab5113a 0x271c0ce896309b2)) (q (w 0x163c4eb85d70012 0x1dec4ed87290fda 0x6762da8b8d09f6 0x1d845d186410a15) (w 0x29644b38ab5113a 0x26bc24e82f10fe6 0x175c00489c7033a 0x1ca43f6858f13ae))) (q (q (w 0x2e3427d877b13b6 0xb420cec9d90b6a 0x18940ce449d8a02 0x2f44ea84d10c3e) (w 0x2f8c4e8419d893a 0x233c07386a70502 0x1bc44e7862b0bae 0x258c4ea867510ae)) (q (w 0x240c2da8b8d027e 0x240c0ce81c50396 0x278a09fc9d9017a 0x134430f85310272) (w 0x2f44ea89cf0de2 0x4fc65989d909f6 0x34c48141398012 0x35bc28d89cf0a42)))) (q (q (q (w 0x25fa09cc13913a6 0x2df209cc13901be 0x67632b813f8c6e 0x275224ecdb51205) (w 0x1c94313845318ca 0x1bf437f89d713a2 0x146c27e89db16c2 0x36b209cc139139e)) (q (w 0x2fac51340938126 0x287400487210a32 0x15a45c444d98002 0x136626c893689f7) (w 0x1032280c4d1131d 0x7365398869039a 0x103633286730025 0x12e26d804b00e1))) (q (q (w 0x55a285c78713ad 0x159a28ac3ab0372 0x1c7c32e85e509d2 0x22746a8874f195a) (w 0x1c0453087f314b2 0x21e2274c72905de 0x147614580dd0196 0xe4c4ba89371382)) (q (w 0x63a29eca3b073a 0xc0453b454b8eee 0x448a454f864a 0x154606f80d1143a) (w 0x6ba2afc77b1479 0xa7404f82271a86 0x1054196836b18c2 0x208440385ff0956))))) (q (q (q (q (w 0x6be1e482f70e02 0x43c0ae85bb1709 0x12ac20a829d013e 0xcbc397838f0ea2) (w 0xf2417b8701065a 0x2d429f86448acb 0x2064202836d02c6 0xf2417b832f0aca)) (q (w 0x1d3c3a8848d0e42 0x1c0438f81af1146 0x24da0d7c72f071e 0x37c49b45718aa2) (w 0x24da2caca1d0b1b 0x15c44eb45ab81a2 0x16e60388a1c8ae3 0x255c51a83f11b6d))) (q (q (w 0x153c5728ae105ba 0x6400880e50766 0x147c38c8571069a 0x16ac48a858d143a) (w 0x153e19180e594ee 0x163450e851f0a8d 0x2fc412885ab122a 0xc44072857107e2)) (q (w 0x82c6f282428a8f 0x287428f834d14ee 0x2fc42d589150b1a 0x255c574854f07e2) (w 0x23b42b883ef0a8e 0x151c5ef8a768a8f 0x151e38c8571069a 0x147c2a380b712ad)))) (q (q (q (w 0x16ac48a858d143a 0x39618880e504a2 0x144c2ca42098412 0x3960728a270412) (w 0x82613c82a904cd 0x26a203cc74b00f1 0x28ba072c0e5177e 0x287407282518f0e)) (q (w 0x14c470040e58b1a 0x353448a4267897a 0x3942a889d684f3 0x1e0451740e5926e) (w 0x3941d2898e8a8f 0x153c0698a1c8a9f 0x3944c7800904f2 0x73c3d04279926e))) (q (q (w 0x1bb455441cf8fd2 0x296463585fa8a9f 0x1bc406b831b15b2 0xdc617883708aa3) (w 0x6e412c813d0525 0x82c097413d967e 0x15c602b8d7c825f 0x16361d183e708e1)) (q (w 0x165600483e90e3d 0x6e228ec51d126d 0x14bc641413b8276 0x16ee29a8e0e8b57) (w 0x2c5a1dec3bd0a9d 0x9e412845bf8ac2 0x2874000850a84a3 0x171648a8279145e)))))) (q (q (q (q (q (w 0xa0a2a3c2790a8d 0x6243f48405156a 0x3354257841307d2 0x39bc1e7871f146a) (w 0x2450588eb09b2 0xbc448a8279145e 0x157c39780e5131e 0x171413c8a2f0a7a)) (q (w 0x151c51d80e5131e 0xa0e110825113ae 0x245413c84d9145d 0x28d21f4c0e5131e) (w 0x1cbc14183e913e2 0x263c2e2853d05e2 0x275c2a38a3b01ca 0xc6c4c7428384a2))) (q (q (w 0x14744ba43e981ca 0x2a841f481d50a3b 0x171429e874f1146 0x151c51d80e5131e) (w 0x14721f4c2831382 0x28ec2e283e90cbe 0xa0e14189c10a8e 0x28bc14187290abd)) (q (w 0xa0e2a38a3b04f2 0x245414184d91469 0x9e4517825113ae 0x1402128c0e5131e) (w 0x28d4313828381ca 0x2812128c25112ae 0x111c2b985691b46 0x187c1338441059e)))) (q (q (q (w 0x94413c8a2f0506 0x9462e282510de2 0xa0e13c877b145d 0xa0c51e80d30b71) (w 0x2a2c128810d126e 0x3944c78547081e 0x39613c8a2f0a16 0x7a128c01d04d5)) (q (w 0x5c00680151b6a 0x23c27387bb11ea 0x10c022808d010a 0xd540c7426b9192) (w 0x139c3dd826b116a 0x1140468085011e 0x232464386f90086 0x1c43c084b084d7))) (q (q (w 0x222c43a80d31126 0x5445a835506a2 0x1eec47a8017001a 0x9e66438043008a) (w 0x23d4141c51909f9 0x9e402180450f76 0x9ac464871911c2 0x234042808f09ce)) (q (w 0x230462088e884d7 0x160446283ad1a52 0x3024563818d01be 0x7c0c787cd0b26) (w 0x222c047808d010a 0x23d400b8015001a 0x1b2c43a8781075e 0x3447086f90daa))))) (q (q (q (q (w 0x13f20c6c017002a 0x2b1c06982799616 0x3400a83990096 0x23c0468085002e) (w 0x4646404b8d96 0x12c46280d11812 0x3400a8875002e 0x222c0c688f1002e)) (q (w 0x1c6413583c707ce 0x23d400b800d002a 0x21404784e70f76 0x23240218045011a) (w 0x5400682788097 0x1143dd88f5002e 0x143c565418d8086 0x10438f87210c3e))) (q (q (w 0x6340c786fb008e 0xc141a583e70df6 0x10c02287bb11ea 0x9ae3c0818e831b) (w 0xc141a583e70df6 0x10c02287bb11ea 0x1cc46e887484f3 0x16bc23a8545075a)) (q (w 0x1334292850d035a 0x45638ab70dda 0x21402382791812 0xf9c445808f011a) (w 0x5400683050696 0x10c02287bb002e 0x2acc55b4073831a 0x9e60238043035b)))) (q (q (q (w 0x224c038c00100e1 0x222c2588279075b 0x9e600b8015001a 0x302400081ad158d) (w 0x6340398279199e 0x12c1a583e71116 0x139c18287bb11ea 0x5c0068043002a)) (q (w 0x2340428047008a 0x21d2025c8c9011e 0x4563807381be 0x3624604834d1116) (w 0x10c00a8427199e 0x2140228017001a 0x636464808f011a 0x14946048277003d))) (q (q (w 0x10c00a8ab71a9e 0x23240238017001a 0x23120d6c18d118a 0x6b4449818d0216) (w 0x9e600b8015001a 0x7c62283f50b7d 0x143429688f50b1e 0x1b9c6f583c707e2)) (q (w 0x22d41aa83470682 0x11c022804304f2 0x23141c980091192 0x6b4449804b031a) (w 0x9e600b8015001a 0x2d8447285a51545 0x445a803d10de 0x6b444982791116))))))) (q (q (q (q (q (q (w 0x63446280090726 0x11c00b800d002a 0xf602588f11192 0x35ba0c6c3571179) (w 0x34c43a41ad8a26 0x5c006801504f3 0x333c46281ad158e 0x238402288c90086)) (q (w 0x214047808d007a 0x345858720810b 0x238437f8017002a 0x239201ec03d010a) (w 0x143c28b81270356 0x21d2042c0410086 0x18941ee41ad97d2 0x21bc3bb803c87bb))) (q (q (w 0xfa600b800d002a 0x10c55b82791615 0x5c00a800d008e 0x2dfc6b783ad0a1e) (w 0x10241a582fd118a 0x5444583e90ebe 0x11400b800d0086 0xd9c464808f011a)) (q (w 0x1e0c01e40458096 0x214585403d808a 0x238400b800d002a 0x116464803d0e32) (w 0x112042c71b0079 0x3400a8b0b06aa 0x232401e8719002e 0x6345854045810a)))) (q (q (q (w 0x39438c84fd1a46 0x5c00a800d0e2e 0x1142048c8711ea 0xd9c01e8713011a) (w 0xf6464808f0096 0x10428d8acb11c9 0x11630f850f008e 0x12e023804117f9)) (q (w 0x5444980450e3d 0xf43808017001a 0x134430f8aca808b 0x231428780470082) (w 0xf42020c04501b2 0x5430f804b00ca 0x1c7c0238017001a 0x10458584cd15c6))) (q (q (w 0x5c0068043002a 0x114287803d0e02 0x1040d68aee8083 0x3400a804509b6) (w 0xf43808721002e 0x566468874801b 0x2fe200bc6a50ee9 0x7545e1403d8c4a)) (q (w 0x3402020c2ef151e 0x18ac07240438cca 0x11e52680e4808b 0x392025c607059d) (w 0x177407240858bae 0x23e34a80e4811b 0x3920c6c61301c9 0x185407241ad8c32))))) (q (q (q (q (w 0xb3e30b80e484f3 0x87210fc607043d 0x181c2d9421d8c0e 0xeb631880e486cf) (w 0x3921e8c71701c9 0x1c5407243e98c6a 0x111e38780e4884f 0x392109c21301c9)) (q (w 0x1a3c07244b18bbe 0x139e34b80e489b3 0x392229c45301c9 0x8340724217842e) (w 0x140630880e4841b 0x39210cc21901c9 0x2b8c0724215842a 0x14365e580e48a17))) (q (q (w 0x39228eca9d01c9 0x30fc072453d8d42 0x157e57b80e48a8f 0x3922d9c76901c9) (w 0x2f6407245b9969e 0x172e60080e48b8b 0x3922e7c85701c9 0x1ff407245d3994e)) (q (w 0x17763d380e48baf 0x3922efcc0f01c9 0x34f407245e598ca 0x17b669980e48bd3) (w 0x3922f7cd3701c9 0x13e407245f19a4a 0x17de69d80e489f3 0x392140c28101c9)))) (q (q (q (w 0x3324072460b9742 0x184630d80e48c1f 0x3922e0c5c101c9 0x313c072461390a2) (w 0x185e4a680e48c2b 0x39230ccaaf01c9 0x2734072461b9956 0x18a631780e48c3b)) (q (w 0x3921a4c34901c9 0x4a4072462b8d36 0xe561ca80e48253 0x392317cdbf01c9) (w 0x2bcc07246319656 0x18d661880e48c67 0x392303c60717e1 0x19fc07246479502))) (q (q (w 0x193e41380e48c93 0x39212ac25501c9 0x154072467f9562 0x1a2636d80e480ab) (w 0x392345cb9f01c9 0x2dbc072468d942a 0x1a4e59480e48d1f 0x39234acd9501c9)) (q (w 0x387407246979aba 0x123e24780e48d37 0x39234fc90701c9 0x394407246a1980e) (w 0x1abe5e080e48d4b 0x39235ccdbb01c9 0x395407246bb9b22 0x1b6e5b980e48d83)))))) (q (q (q (q (q (w 0x39237bcd7101c9 0x704072470f9a8a 0x121e24380e48383 0x392245c48b01c9) (w 0xca407244118822 0x12ee25d80e48653 0x39227ac4f501c9 0x84407243918722)) (q (w 0x224c376842081cb 0x10bc287851f15de 0x846006888f0856 0x38a084c1090a11) (w 0x42436584219cba 0x34217842d0a4a 0x10bc37884208213 0x13042424421801a))) (q (q (w 0x8446b744858c7a 0x2c2a108c889021a 0x5410845259a82 0x149457740158002) (w 0x34217842d0a1e 0x120c30e81088423 0x143c5778b0b0c42 0x11f423f87210e3e)) (q (w 0x4449810d08e6 0x149600680090622 0x1c7c292862710cd 0x143c577842110e6) (w 0x224c08685591ade 0x149600483110002 0x1a1430f838d0501 0x163c55a87610e3e)))) (q (q (q (w 0x1ca46568a9f112e 0x1084084886f0e32 0x143c5778b0b0422 0x224c0868431085a) (w 0xe6400483110002 0x4266b7800d0a4a 0x224c08480731111 0x149c03240738002)) (q (w 0x1cc00a88908213 0x1bec3af826a802b 0x1ce2078015111e 0x265a135c5270a05) (w 0xec005438d8042 0x265413889208017 0xde403380948077 0xa5c528825906f6))) (q (q (w 0x1b40968a5f1412 0x341d584930936 0x4041aa8d6480cf 0x3452542719bd6) (w 0x256006809486f3 0xfaa1bdc00d15b1 0x3445343eb801a 0xb5600682d48843)) (q (w 0x2bc2292c00d1621 0x341fe4715801a 0x1c5e0068b3287fb 0x39a1f6c00d07d9) (w 0x3423940e7801a 0xb3600682cc88e7 0x11fa217c00d085d 0x34581447f801a))))) (q (q (q (q (w 0x11f6006847c8e37 0x10aa218c00d0861 0x3452f442b801a 0x1cae00689ea8e4f) (w 0x2bf2399c00d19b9 0x342ee4741801a 0x1d360068c788bbb 0x2ba23adc00d19d5)) (q (w 0x347204769801a 0xd2600683488edb 0x191a319c00d0c65 0x340d34647801a) (w 0x1dce0068bb2834f 0x2f3a057c00d015d 0x3435c4791801a 0x1e560068e2e8d73))) (q (q (w 0x35a2360c00d0d81 0x346f0479b801a 0x1eb60068e5a8f4f 0x51237bc00d0ded) (w 0x3440f4145801a 0x1ede0068e4c8f5f 0x7d20e8c00d03a1 0x3403d41f5801a)) (q (w 0x1ee60068e4680f7 0x64a04dc00d0135 0x3421d4193801a 0x6e600681b88877) (w 0x97a1f9c00d07e5 0x34156425f801a 0x14560068514855b 0x1542111c00d0445)))) (q (q (q (w 0x3409e4551801a 0x4ee006813a827b 0x2982006c00d1865 0x2e8c45187bb9542) (w 0xa2c6f947c1873a 0x5623e1c01904b6 0xd0a0acc30b04c2 0x85c2e282619926)) (q (w 0x1f2607e80948f8b 0x13d61ab821309e9 0x3b23e5c3570d41 0x28640048a310f9a) (w 0x1f3e1858c368f9b 0x1da43e9c0fd0681 0x1e0c4e9441b8836 0x1f3651887cd0faf))) (q (q (w 0x7a3ecc3eb0701 0x2e467e87db872a 0x267c285842708a6 0x15b4376850f15d6) (w 0x1ddc0c78d6f099e 0x10ea3eec40f0012 0x63c5758cf90bde 0x143c37680090eee)) (q (w 0x17bc2a58aea8fbf 0x35bc00487df0fca 0x1f341f4840f0fba 0x1884268454b9462) (w 0x1f7e2878dde8fbb 0x2baa3f3c50f1add 0x28b46b7850f1a12 0x16043bb818f0fba)))))))) (q (q (q (q (q (q (w 0x24518854b1266 0x153a2a5c40f0f9a 0x26f439e8933075e 0xebe4b880ed0f8e) (w 0x398426886031699 0xef439d873913f2 0xebe4a983af1266 0x1b142fa8a671c41)) (q (w 0x143c2768aff0866 0x1f9426783971bbe 0x25c45168b4d1876 0x19c433386770d8e) (w 0x1bb41d786570cf2 0x1f34518854b12a6 0xf4418386e8875f 0x1f946b0454b8962))) (q (q (w 0xebc3eb45f58dda 0x37c49943af9462 0x142a333c98b0c07 0x23c30846778a4e) (w 0x1d7c07646c78c42 0x1cf62cd8a3281db 0x37c48880011431 0x24cc1d7898b01a2)) (q (w 0x1f3633885ce875f 0x1f5a3f2c4530971 0xca21d7ca31075e 0xc0c00f4329819a) (w 0xf1c74047d78602 0x1fb61c98a568fd7 0x1c9c13e812d0a29 0x214374427d859a)))) (q (q (q (w 0x262c0738a18859b 0x68c20788631cc2 0x24cc14583af07d6 0x5740878dd087d7) (w 0xe7400484150e42 0x25c41ce8a60821f 0x32b4519415d875e 0x294c0ae47278efa)) (q (w 0x1234419415d9002 0x34746568ba30a76 0x243948c450ec6 0x21424347ef873a) (w 0x1fbc63447f1808a 0x207444e8e1113a6 0x8043f98a59156a 0x27a44a98c890e16))) (q (q (w 0xbbc1d78971073a 0x31b2100c15d1252 0x2a4452c881d021e 0x280c47187f1145a) (w 0x1fba385c2ef075e 0x2444e88ab026e 0x296418a41378e52 0x27a43858a33026e)) (q (w 0x7fc17783af073a 0x1c2e1af8c42826f 0x286421285590e4d 0xe743858aeb192e) (w 0xebc1728a59113a 0x197c020470b8c72 0x1c2c3904041873a 0x296440e810f13a6))))) (q (q (q (q (w 0x7fc50188e31832 0x80409b8041145a 0xbbc0ae832f1252 0x43e1d789710012) (w 0x27e428486d10ea5 0x14e422d843d08ae 0x195c41d8d990c0a 0x1e5c3be8a330f82)) (q (w 0x244415b80ef1446 0x18e4121824506be 0x280c4f488e305ca 0x28b410281ff01d6) (w 0xcbc49481370082 0x3be1d7800905de 0xe74102cc3d1035 0x18c1b042b7875e))) (q (q (w 0x104c15c8243048a 0x18e407789d3056e 0x28b408781c503a6 0x7fc10081370082) (w 0xc440ae832f1252 0xebc4b8839d0012 0x1342020c2ef064e 0x13bc02540ef8c3e)) (q (w 0x2864220852308c2 0xc07a410f8a1e 0x1efc0878513009e 0x1eac08f87a910aa) (w 0xaec02481670222 0x8c411983310586 0x238c3128203007a 0x72c17780091406)))) (q (q (q (w 0x1fe43cf87f314d6 0xe1d7839d1912 0x34740b581691995 0x3384519872907c6) (w 0x2ad400489e90a26 0x322452c889d0fe6 0x3bc00183af073a 0x13e2ac8754807b)) (q (w 0x19944fc84cf13c6 0x227409f8c050cae 0xebc1ce8c8914b2 0x143c0778003010a) (w 0x10401e8a190de2 0xe004872112e2 0xc01ecb4d09a1 0x137c2b340038442))) (q (q (w 0x1afc39685f30912 0x27a468e874f04ea 0x22743fc8a651406 0x7541778a9114b2) (w 0x1c841d7839d0cbe 0x3be4b88009145a 0x7740f780c70e35 0x31b207ac0630f5a)) (q (w 0x15646568a33007e 0xc9c1d7839d0e96 0x1094001895312e2 0x2bac5308a59113a) (w 0xebc1ce80f51222 0xc4a9863912e2 0x119201fc0ef0a1e 0x2292087c4970926)))))) (q (q (q (q (w 0x11144f387cf02aa 0x3fc23280950326 0x16c00b86990d4e 0x43c2c2854517e6) (w 0xda40c787430e22 0x1d2c0a38589081e 0x28641e38009075e 0x63c2c88368802f)) (q (w 0x36aa088c4d313a6 0x444172835f168a 0xc9c004893300c6 0x130413180948223) (w 0x1d044e986b506d2 0x1dd432a85ad0efa 0xf1c38886910e7e 0x2d146d28932823f))) (q (q (w 0x47c0c782e506be 0x4444fc86650bb2 0xc9c0048445087a 0x49a09bc0630c72) (w 0xd7c07d85c902e2 0x7bc365818f003e 0x18145dc811f03ba 0x12cc4fc86650bb2)) (q (w 0x444031863908ca 0x325c0318017026e 0x143c01f8a190b62 0x18e402083270012) (w 0x35bc001895301de 0x29ec1f684ba8007 0x5e109835305ca 0x91201fc26508fd)))) (q (w 0xa43a08795066e 0x2eac28380e3020e 0x19cc14389f90a8a 0x131c58686050dba) (w 0xc6c17689bd038a 0x1094378831514fe 0x1c641d783110882 0x20c63d099a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1008900880973881397),(2,14020088496555383291949),(3,19647332235249081842401302),(4,974901),(5,212945636025510547506212257796),(6,58337054090500026745225269),(9,128657491853445),(10,729663412841750553),(11,106115154387046),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(16,12953501750),(17,1387164214124494853),(19,15827612679809471152133),(23,8117522257818525302825),(27,810742501396193341),(28,29017097570010325697363977),(29,819744746271850540),(30,1026943871617859637),(31,1058448728246075524),(32,3434626496444580958259665212123945559954784309),(33,1126030764498788522),(34,15638241382),(35,6789226074625289551974),(37,14362927207),(38,1144013822027341950),(39,1711489362825150524),(40,1026937271796375576),(41,9408663734191960432790),(42,9408870920116321329254),(45,9408947483511224983702),(50,70126147119328881896915096),(51,547231461933678811951114969221),(53,77078245363381793302241437),(56,954832945695694908),(57,9334782164709875376193),(58,529870376669163829950157144080),(60,9335183021364219150377),(61,4787228079226556281432398797979805),(62,954846692409614360),(65,14942214005766452543494),(66,15369789542),(69,1139539363417579677),(70,15772442726),(71,17114718310),(73,8052879221496571355089760751337478),(74,11678236816),(77,9408668240540568199334),(80,4686035998007800537148),(81,123160269340827),(82,75566940623001157109194899),(83,756693258285949060),(84,8560118005452542083217),(85,8523538517),(87,74357387487971836664553625),(91,6778716201),(93,117110874611776),(94,6778429481),(114,77078097816448050262253670),(115,53199119357137852752724021),(116,954862088123285650),(118,17114832992),(120,846844682090599979304085807129),(122,8560320693277451165849),(123,9076667383459068944550),(130,55531041792025),(132,70126147114825282269544600),(133,5704687641),(135,1044956624082018440),(138,11363649245956488470573),(139,8634085154322931490912),(140,11806488200064876781609),(141,77078319114303449845997593),(142,15975452360723302637616),(146,8560081976655523119257),(148,968381683366830182),(149,262470492037476332791312637970),(151,70126146975197199670255779),(154,986391685037916307),(156,9298023790596242014249),(157,869297544030855325),(158,584366036150313937223810293917),(159,129757741859029),(160,75566534551416262752616611),(162,824258248953856158),(163,995364242830393397),(164,229252201373749),(172,8338770590665645785251),(175,29017097646578666389569545),(176,1720513604644421711),(182,6936768500367971164203),(185,9076667381809801404573),(188,9076626847213796245663),(194,139098422493208),(195,34714232175998011382568290275386300969195655241734),(197,584378428746742609997659922589),(198,9076870068534930620518),(199,1144037463540572278),(200,896315288739037236),(201,95668317429913),(206,125909249728621),(211,106114550341785),(214,9076843043636752203878),(215,6287856492972325566014228819009542),(216,9408681751889541742758),(217,100067638698036),(220,7121285480700766822554),(224,1148526768912932966),(227,1134990673343651864),(230,126035128849273409461657641),(231,3434484914718488191913228254549101483460263942),(232,1031441424804364457),(245,604185469892033728732838142157),(248,94566456492076),(250,70124486718683272657010846),(253,125908376985769),(258,176475643224114),(259,64079820677573586363383892),(260,1053939631060721826),(262,92919941062758),(264,9408569144304188031065),(265,100616656707686),(266,96218475946086),(267,100616522457190),(268,100617059360870),(269,5608382211641445982232),(270,783718705347706983),(271,819750800901554279),(273,1044961021926867097),(276,936857583271878725),(277,9076766462650938220691),(278,37782916828106973583417380),(285,1144031967324332116),(287,156),(293,8449437544858776797320),(295,9408915957763809050708),(296,8634058123377506631851),(297,9002880406064719110308),(298,8449437548707738624102),(303,584378730055891841214181515404),(304,63475626863283187360505185475377447030),(307,125909182619846),(309,9076798001594171539654),(312,65289927228437015951573145),(313,6510010393),(314,4612140932570844381229),(315,6509994009),(316,9076870068534930358374),(318,8117436689976502100125),(319,1144042962843959422),(320,1071984269831364710),(321,8523538457),(322,1387164214527172653),(324,534847829968333896031388483717),(325,102815948365981),(335,11806479192865353621549),(337,6899816456628497383448),(338,8052879221495280078498252676505606),(341,64878098972713),(342,9371729704300569567350),(343,117110136471596),(351,1031443075212386440),(355,435577381976939552254095756204731376271366),(356,99517144965164),(357,26900997842411247316148249),(358,75566940623002805772632166),(359,1071984267951915110),(360,1135012671696379957),(362,12953460894),(366,9076653869361651818659),(369,8449437547608025669768),(378,169328817643539),(380,1144036915261628574),(381,127558718431396),(391,64878501732389),(395,1148520721666203798),(396,139094730997785),(404,1031441426012348518),(405,1396149973036613654),(409,11437512784544772055078),(413,1144039658134110249),(414,64878166056985),(416,855785096552431766),(420,70124818805112594830000230),(434,6913040472),(435,100067035111527),(436,8264979114614571147327),(440,94905178115550792137392154),(441,5152341175044940268721173840601251),(442,8523620437),(443,74355837817346209709605008),(444,6420241650806150021252),(445,1031449123533037700),(446,1008908581313650746),(449,855787295844155546),(453,123155570753588),(454,12214337590),(456,8264825961991073439768),(458,1044943977483362406),(466,6510256181),(470,1908838),(471,15033401440),(472,106115557138476),(478,9335178530960543424669),(479,124825944730198607066210374),(480,8449568151996481077272),(481,9003002020299303198916),(488,16577388646),(494,531481387388444697),(495,1135024762163830873),(498,37783433336941037450797097),(500,15637749862),(501,67706967201922030648008800),(502,106115691372688),(505,1031440325292630162),(506,3137917),(510,140200551866512),(511,720951),(514,3383611),(515,77078356151941973136547997),(518,130307497607301),(520,1148542162075721830),(523,55617339989819574940057736),(525,58337460022481032725184665),(528,9224214310602019152016),(529,75564874330933331781591194),(530,125908847091925),(531,16577650790),(532,1860053724232704050),(533,108312768168068),(534,109412279795844),(535,116009349562500),(536,124805442584708),(538,130307496837164),(539,1144052309028421790),(540,8762575415826386485493308668231740),(541,128657491927237),(543,9002857885317668905129),(547,17114783846),(548,604171565474004530245985992744),(549,116558433886297),(550,1026937276964839556),(552,37783433354935644885319712),(553,14430036070),(554,1144036915530088606),(559,815235103961128984),(567,117108189331480),(568,58337681405931214381228185),(569,112710814679172),(572,14020097521898660306997),(573,58337681405925716353327257),(574,120407396073604),(575,129203489095812),(577,73753109063630655013429452),(578,108864805871761),(579,1148545463496261734),(581,1148542161136173158),(583,70124191570778093102628966),(590,864774699862466624),(592,12953559221),(595,14362771575),(596,1396207697866973237),(597,11806208974139200823344),(598,11806208973589176516653),(599,11806488200064876847136),(600,15235047526),(602,1135012670756855861),(603,9408807857626910466201),(604,9076770979995400216723),(605,7010591510958192271462),(609,1062975417483559045),(611,74357608907455764484284594),(612,609132695986992818824632541237),(613,15052948535398095282194),(616,852021),(620,16040943718),(625,186923151450197),(626,968391030155321497),(627,16040452198),(628,21104029984378901195872818560227532853),(634,824251651548455014),(635,74355727132375418844422291),(636,9408884431467106713702),(637,579423948617331551006385995928),(638,1040472),(639,7748464846418852977324119278141534),(640,131404995551334),(642,999917878962077846),(645,972895731106103398),(646,125908511146086),(650,66498041364285305107202188),(654,8560262145929385263206),(658,11879686302),(670,125908376911974),(673,69218825353623829635694676),(675,1148545463496523878),(677,9224471030624857383014),(679,9335178530960543547549),(680,38552257076983496292737289695367962660),(685,38388006945207401260097577),(687,7748447510422857840865195613667430),(690,63144820938417279070136987712217341958),(691,262472305979671137239970709570),(696,70126146975193350909665413),(701,7896021708000048857174),(709,95118293147793),(710,7121285486199331594393),(714,124524045456307010006327346),(717,1040488),(718,1648378493627318318),(725,7932928714642595979400),(727,1144037465621479582),(728,123159665344601),(729,134701919838310),(732,1148547113166618726),(733,1031441425945141401),(734,1022576860345975360118189383733),(735,14020088499304699232315),(736,968389380887748710),(737,1053962173800874068),(738,1071984266945257574),(739,7919673385),(740,9076798002144061104275),(741,130854165962854),(742,11806488200064943972400),(743,1099008066819752038),(745,1099008066820087910),(747,972895729294139494),(750,7121267469050499432550),(751,562187348620339343137427411521707780530258),(752,6912663593),(754,140203102093414),(756,139103590449254),(758,1108014716520022118),(759,15772344422),(760,8449577159745693040742),(762,76473192148755271688798304),(763,9335115478367810912358),(767,3547451),(769,123159597981792),(770,1062977070777794724),(771,17046626407),(773,40878466949022954550415721220490584117),(774,1026919682362122292),(775,125906229502054),(776,1071974920156921958),(777,63475342877371967802991994564554702950),(778,842268249416818790),(779,129205167038566),(780,125908376985702),(781,999917878961684582),(782,1103500118488064102),(785,56631627546665),(788,8449433037409784873062),(789,8560113501852042043494),(790,963886876409471060),(791,140202900766822),(792,9003074085041038983270),(793,7121267459704650645606),(794,7010586999660439847014),(801,6778445865),(802,28683330126454147512456834814838543505086860214290),(803,6789226070776260657254),(804,70124486763724767159984230),(807,139103590588518),(808,3501383072076922303766703468608220642710798359),(809,8670825501389309190301),(817,269902968788186869195566759980),(819,123159597285428),(822,75566940623002805772632227),(823,1139541012483776675),(827,968391031967105126),(830,1053962173263577112),(831,9076870066881837711462),(832,9335178535358053064861),(833,71333560125763489614766213),(835,14093884496543895527471),(836,77075810226508333615022182),(837,828762947690086502),(838,968391030155190374),(839,9335083943821416136806),(841,1139536611954237542),(842,609136625364764877852272533606),(843,69217755442460957411967078),(845,76473634848091742301085798),(846,7969817691493806317718),(847,1031433178601300070),(848,7010591510958326489190),(850,7010587006259187490918),(853,8670816488142069334179),(855,6752323580378127450214),(857,1144045712361414830),(860,8375637058863494217830),(861,9076870068531105128550),(864,73753182891128349166551142),(867,9408807844431629459557),(868,15938536383717355175986),(877,8781695136259584483430),(891,73752850809212523366490214),(898,12618144956902162473030),(903,6752301057431114416230),(906,74355948493304303560368272),(907,140200551833744),(909,8560262116790984835204),(917,120409074065540),(921,75566940622974765004636292),(926,139653009965152),(928,11879653534),(934,108314177724548),(937,1099007517265797284),(939,139105067114622),(940,9224227824150620053674),(941,5152356035465264874516213589491844),(947,1720444884026638398),(948,106114751733918),(949,140204578537635),(950,9224480039473245470882),(953,9224214310602019152025),(956,95668116070537),(965,9408663734191557648528),(966,117657945686101),(967,1044961022799421613),(968,8560320677332385112221),(969,71333523232275341860118673),(970,828762948092854430),(971,15089733908562725355524),(972,15089787958356128956422),(973,828758000290529438),(974,11400650838089163898940),(975,3481897),(976,14610172612439680614406),(977,3449173),(978,3547417),(979,828755251108757640),(983,73752592536779443454361757),(984,8560158545546373832840),(985,1008922873286893592),(986,75566940623001156505264311),(987,619044377583661507287331520658),(988,108312969625746),(989,238048294395957),(990,70730425507637967457575008),(993,75565907353110007013286051),(994,519992335122039003631696772935862404956262),(995,4685765761137155350569),(996,824254399589310608),(997,7010587004609315938406),(998,1139544861512597606),(1000,5704704025),(1001,7010591510957521100953),(1002,3514711),(1003,1008905834346872928),(1004,75564985015906321535549584),(1005,574471885380049758980976459872),(1006,6913040437),(1007,14563475509),(1008,2531625),(1009,3547433),(1010,9076770979992380268646),(1011,1777717),(1012,193133457167108237248782532614),(1013,968374537346555967),(1014,1711436585125765173),(1016,140203101831270),(1019,1031425481348817032),(1021,70126146975197199200444552),(1023,843864),(1025,3449143),(1027,3547447),(1028,1396185707433091094),(1031,6899911046515867852950),(1040,3547457),(1045,70729687561297332601552920),(1046,9076667381809868628134),(1048,8449410519962276364451),(1049,33551602663466231138893870),(1050,14610298737421724516418),(1051,125352782102624),(1052,119686534126683053747281926),(1053,123315045777652445849600045),(1055,8117522257819062173820),(1056,564532698138107373520033136656),(1060,68725651234869),(1065,89070240825423),(1070,1031430429822328876),(1071,774708206148550700),(1073,123157450342496),(1079,1144003375592931454),(1081,1026909785281298532),(1085,1603340847884836900),(1087,71032730632416633300484259),(1089,959366237305110552),(1090,963859390498111574),(1091,963859391236481110),(1092,810737003167514676),(1093,864780198695960640),(1095,729666712316706840),(1096,1134996176338190460),(1097,954852191243370580),(1098,563009331009069092),(1101,1144032516946206839),(1106,8080529691580627828893),(1128,1134996177076559996),(1129,63473212966842433501781209536843579458),(1130,65894279507321682803384404),(1134,9335038892430503157900),(1157,529902416081260367648156778536),(1171,47152018080079915230937104),(1172,1396149973036736550),(1188,1396149973036736534),(1202,9408708773487305965718),(1205,74357940935343790536409266),(1218,8523653161),(1229,38388006945207401595723824),(1231,9003002018649834406021),(1252,1144006124372000887),(1263,109413689352324),(1265,1031445275444158674),(1267,792721505616273548),(1274,63140905975317195086882775011005268013),(1276,1053965472738410592),(1278,9372081002112122069045),(1284,61964385023750113577902213),(1286,9372080991117005791285),(1314,73752924596187718491054169),(1315,1044952224827121797),(1316,117657945514073),(1321,3416373),(1322,7919689829),(1324,3449141),(1328,169328817659957),(1330,3481957),(1333,3383607),(1336,852071),(1337,3416445),(1341,101166412513425),(1343,169333179768885),(1345,8375632551966338752644),(1347,8560118005452541993105),(1350,843877),(1351,11363649245956354228269),(1353,14362787959),(1354,11363464594523139973161),(1356,15237560108916392214578),(1359,9076798002144061595846),(1360,3547445),(1362,959355791609102360),(1365,1908839),(1369,1777791),(1370,3383679),(1371,9076770979996407218326),(1372,8375812720143709257879),(1375,609122116668419432823647404168),(1376,837758600931737658),(1377,73752924596188818204934349),(1378,1777782),(1380,7919558741),(1382,2629941),(1383,8449401514412490408072),(1384,97318120980524),(1386,7859141725702904266888),(1389,279256165937225750),(1390,14020097521898190503981),(1392,1031427681110368419),(1394,9002857885867424686243),(1395,4706083584322330994628697533776004),(1397,123159664853081),(1398,9371810785588751483025),(1402,74355727132375418508853392),(1404,7010591510957722460310),(1405,852055),(1408,1053962173935091798),(1412,9076626847213192241302),(1414,1044961022799683748),(1421,1044961019779457187),(1422,9408668240540568117398),(1427,109412682227752),(1430,852023),(1431,139103590695076),(1435,609137229680181815514833797252),(1436,1135006073687121981),(1437,76168082591883120215760956),(1438,128654404575399),(1440,1135009372758876221),(1441,9076667381809868628118),(1442,8560118009301034098824),(1443,837768498280669245),(1445,7919640663),(1446,1026943871617933408),(1450,8523669605),(1451,14093884498192760496190),(1453,1044953874094497928),(1454,1950094376739184676),(1456,7919640661),(1457,837764099160416317),(1458,1076460377775333541),(1459,1139541010738348096),(1466,1062977070777671843),(1470,1062977070778040533),(1473,1053962173263740972),(1474,237708063293524588112805756934),(1477,2398355981899552628777),(1479,139102448779348),(1481,9002857885867424719011),(1482,945879886451055117350778314799),(1483,94905362591999278646181930),(1484,1819515279467397166),(1486,7822284280641524047925),(1489,1711437685778645052),(1490,1031425481080356997),(1491,1053962173263904832),(1492,1053962173263806516),(1493,999917878961954963),(1494,9113493306615820222627),(1498,14093884498192558989367),(1501,1099007517265797316),(1503,6510256183),(1506,1711436585126092860),(1510,7932928714643804045465),(1512,1387141124380270633),(1513,9408695264887715373203),(1514,9003056068993060470917),(1515,121504423960629),(1517,1026926276076109865),(1518,71334187369106840803901597),(1519,9076653869361651851427),(1520,9003056068993060610181),(1521,712789),(1522,7932955736791659724953),(1523,257522057164172485525500239908),(1524,89070979194964),(1525,1031448024156119197),(1526,1062975420302172324),(1527,1130533264211386532),(1529,1148548761561784510),(1530,7969961829224420925593),(1533,17047142519),(1535,139650124685438),(1537,8449478083853298319529),(1538,134155788370125),(1541,64878099079256),(1542,9408668240540568117401),(1545,11806488200064943906857),(1546,139652272398462),(1547,14094388902452215595102),(1548,11363757329598632009764),(1549,9076793500193768792262),(1550,9335178535359059820717),(1551,14093884482798926413883),(1556,1711436585125814331),(1557,1711436584052023349),(1558,11437512780696078565398),(1559,169329153237045),(1562,1711498158918041660),(1564,70126147110307387849490476),(1570,14093884498194169839678),(1574,74356833941526190629372056),(1578,11437553318590417379350),(1579,68626385290013864731876430770409496629),(1580,963875881293094976),(1584,792376530320781445275872280607),(1585,9408870918461617520724),(1587,1745049),(1588,123158255353952),(1592,119688341966159519812812806),(1593,4612100397975174750249),(1594,6980165720),(1595,6980116565),(1597,16979329103),(1599,105565330800704),(1600,1391648023146627120),(1602,9335047891933444989085),(1605,1098996520874254493),(1606,99516675235924),(1607,89070979194932),(1608,1044956624082018502),(1610,123159664336981),(1611,123155503587413),(1612,209460992057380),(1613,139650191237145),(1615,100067101573164),(1616,55531847458857),(1618,130307497607292),(1620,1031423831544315944),(1622,1711437685778513980),(1623,1044961020786090148),(1624,11806208974138261184544),(1625,7919542297),(1627,8043699253277296402579),(1628,75566940623001156505100451),(1629,139649520173100),(1630,4612235508163488948260),(1633,1908824),(1634,14093884494344268292155),(1635,14093884496544901898271),(1637,4259615216634865379300079022350520556188090398),(1638,8523522073),(1640,16979574848),(1641,11806208974139200757801),(1642,11806208974139200626713),(1647,123155503898709),(1648,77077581321130277935513686),(1655,9224227824150619857043),(1657,999917878962077875),(1659,1062977070777933957),(1660,9003002018649968648388),(1662,74356907868128918665347224),(1665,11806479192865823391789),(1666,38388006945207401595723808),(1667,8375794705194437501081),(1670,572008833682432038),(1674,63307059402984346203805621696369721350),(1675,1711436584387829820),(1678,1711436585058664493),(1679,1387141674270367780),(1680,7919689769),(1681,843817),(1690,8560158544446459527332),(1699,65288746528717261757423752),(1701,314474552747727231760135004205),(1702,7919640601),(1706,6980116505),(1707,9408938480160462266546),(1711,9298113881829370470453),(1713,9297992278594801811496),(1714,7969822190145161576581),(1715,1482905),(1717,8560118009301034107033),(1718,9003056068993060733037),(1719,720949),(1722,55531847098393),(1723,14020097521898190544941),(1724,8264893536879158263904),(1727,1031425481550143621),(1728,9076653869361651925139),(1729,70124486732196270763475077),(1730,8412526010422581198900),(1731,9408668240540568248489),(1735,999917328065290387),(1737,210015244378174),(1740,1112518865903722660),(1741,1062978720045375657),(1742,8670965113527781843101),(1744,941344691298836612),(1746,8264871014483444662368),(1747,794711),(1749,1008895387510186080),(1752,9371972910221762240575),(1753,226503422287922),(1754,8523620377),(1758,14093884496544902397999),(1760,6913007701),(1761,123156175200352),(1762,11363757354887802167341),(1765,1058449279075770522),(1766,579421832369809290518511001762),(1767,38388006945204652346851364),(1772,73752444949314404688830619),(1774,8264956589474239889504),(1775,6980042805),(1777,1026937274548166740),(1778,15637332056),(1780,8154415749262129758261),(1781,7969961814379738636420),(1784,92369245077544),(1786,8523620439),(1787,105564391399488),(1789,123159665344630),(1790,117661972045908),(1792,1031443076219535558),(1793,123156577443936),(1800,11806479192865823367209),(1802,1008923425392238688),(1804,138552827412577),(1807,1026943871618039904),(1812,8449455562006669369497),(1813,954862637677748308),(1814,70124486763723117422739619),(1823,968374536876777616),(1828,864793395117391933),(1833,9297983254902872915992),(1836,8449437548707067486344),(1840,1008923425392271456),(1841,1950127362490671140),(1842,4686036000205347135533),(1843,842272647731716180),(1846,229256563482677),(1848,74357940935341590908985522),(1851,1144036915530088593),(1855,9335151509363249078453),(1856,968378385771700377),(1859,4686036000205011591213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480546 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3451984530381 0x24cc0b989d31cca 0x1045168285137a 0x10638c83af073a) (w 0x274c0e08e651465 0x75443d801708a6 0xeba071c3af0cbe 0x184087404f809e)) (q (w 0x14c2d689f9012a 0x84405c8bab00b6 0x366c67b86e50376 0x18f438c813f0c0a) (w 0x28645758441084a 0x28cc61a850f192e 0x28b42128559195a 0x29941d7839d01c6))) (q (q (w 0x10452c889d0ff2 0x143c5758c971432 0x2d3432f822c8083 0x254c0e5839d145a) (w 0x33dc5414053875e 0x13c32b813f0c0a 0x109418d8a59113a 0x72c02986370882)) (q (w 0x2bac50c804112a6 0xe741888d6f192e 0xc4d283af12e2 0x2bc69089528083) (w 0x269438980410012 0x8b2027c04b0006 0xe7432f81d50c42 0x14c0278a2c80a7)))) (q (q (q (w 0x13e4b883af0fce 0x254c1ab8b091b85 0x40438984d10c4a 0x10400189a5009e) (w 0x14bc683862e809f 0x16c41df405388a6 0x35c3f9858f1432 0x1b844ef8bd10eea)) (q (w 0x2418b8345137a 0x38e2278a230e26 0x207411780391961 0x29641e583cd0f3e) (w 0xbc45e88b8b0ff2 0xe616081cb073a 0x28c1c08dab0789 0x171438983110eea))) (q (q (w 0x1d2c01c89bd008a 0x4340ff877d13a6 0x179407183351406 0x254c3f88053011e) (w 0xc4d280410c52 0xfec02783af12e2 0x274c01c89bd0e86 0x254c3f881ff0efa)) (q (w 0x25c41d78a030c52 0x1040868003134a 0x1b942084039809e 0xf41ab8213068e) (w 0x269438980410072 0x191a01cc04f0006 0x1192051c35700c6 0x86404a84c10fce))))) (q (q (q (q (w 0x1641d687f1088a 0x3f404785cb003e 0x35c2d840e381f2 0x7c0718b4d1bbe) (w 0x28c04780530b96 0x13c01c80f901fa 0xe60208003134a 0x2432b8b7d1bf5)) (q (w 0xd22027c045010a 0x72c18d405380c6 0x228c550805312a6 0xe74022804f0e9e) (w 0x13e08083af0e52 0xe744a98b4d07c9 0x14a071ca2d075e 0x13c071805387d2))) (q (q (w 0x352a027c3af0e52 0x38e1ce86210baa 0x1da40978d7f003d 0x18dc1aa8e0301df) (w 0x13c0718a2d01f7 0x13e1d780f901fa 0x14f42d585b11add 0x18a42ee81f900be)) (q (w 0x13c1aa83110c66 0xe45198009031e 0x6400789710082 0x348c00189a50612) (w 0x10400c8dc2821f 0x2ad4691855e8223 0x35bc3f9850f192a 0x24cc2c689bd17a2)))) (q (q (q (w 0x13c1d787290012 0x1a2c6b2801e823f 0x286429a80fb0c66 0x3bc4a982d5023e) (w 0x63c02783550222 0x18dc4d28a330012 0x25c400180410072 0x88c6b28d7881df)) (q (w 0x1f8418d40fb8a6a 0x1f9c0938049045e 0x3ec50c811f0572 0xebc1ce81cb021e) (w 0xd040ff81990c6e 0x28cc02780ef07de 0xe40c7835512e2 0x10400189a50012))) (q (q (w 0x254c57c8dc28093 0xd5407783ef0092 0x28cc004818f009e 0xc4d280410072) (w 0x37144de404992e2 0x228c1e88aa11686 0x1245168add01c6 0x28cc0c78355009e)) (q (w 0xc4d280410072 0x25c41d78009073a 0xe61d989328007 0x151c14083290b61) (w 0x187c5a68085011e 0x1c0459687211a46 0x18ec5ea404192a6 0x13e001838a8093)))))) (q (q (q (q (q (w 0x38e258820d0915 0x3be5a6877d0e79 0x262a07dc0030ccd 0x286201cc0030072) (w 0x13c48880fb1966 0x2862087c9a50e02 0x13c48880fb067a 0x254a088c6210dfa)) (q (w 0x3ec50c851f0556 0x47e37e804f1222 0x1f5a088c1111459 0xb941718c030052) (w 0xc4c5811f06b2 0x218a01cc1110072 0xe4001898b042e 0x4441ff89a48223))) (q (q (w 0x244407d8a190a3e 0x377469a40fb809e 0xbf41a380b907d2 0xe41e880031316) (w 0x387a088c0fb021e 0x28cc37d81110a1a 0xf441a18c4d07e2 0x262c07d810f05fa)) (q (w 0xe601c804f0006 0xc4c5834d021d 0x180c50c40398072 0x244401c89d30002) (w 0xe001898b009e 0xa01cc085027d 0x13e0008a1903f6 0xc08b86ab1cc1)))) (q (q (q (w 0xda4165872081f7 0x26941d783990012 0xa2c065801e821f 0xe543d741118006) (w 0x187c31084cd08a6 0x1c8438f850f15d6 0x37407d8111021e 0x262c004804f145a)) (q (w 0x24cc00182db01be 0x3ee08680011432 0x114c06e85d70fb5 0x143c575861f0c42) (w 0xeac08787210e3e 0x240278a2d01f6 0x24cc00180df1316 0x3ee08680011432))) (q (q (w 0x1c7c57586210c39 0x13c516810f0e42 0x24cc06f898b0012 0x3ec08680011432) (w 0x3ec06e811081f7 0x3ee49980011432 0x143c57586210bad 0x2408787210e3e)) (q (w 0x79c00f898b0222 0x28b407d81d903ca 0x450c8933009e 0x1c82027c003021a) (w 0x7646d240fb8aca 0x13c488800303ce 0x44618484f6821f 0x35aa087c10f1265))))) (q (q (q (q (w 0xad410f41178c7a 0x26941b48332823f 0xb6c08b4137937a 0x55602789110006) (w 0x269417e81010d5d 0x1bfc380898b1446 0x20020aec0090dfa 0x5a60d781679cda)) (q (w 0x2b3c0ff8167026d 0x188451682db00c6 0xd5c4c589a502d2 0x238c0aa871f06ba) (w 0x26f40018a0313d2 0x24440ae83af021e 0x3e418b410f809e 0x57606385b0826f))) (q (q (w 0x1c8428784470fca 0x4dc4d28b2d0c42 0xc0ec81e7003e 0x13c488818f021e) (w 0x5560aa8009081e 0x3ac27c8e150b61 0x143c3f98a6b0662 0x1f740718d6f062a)) (q (w 0x63c1cc81ff047a 0xbbc1d78009081e 0x28b40aa8357134a 0x4920b3c04f1222) (w 0xb6c0b384d10c3e 0x59e02789110006 0x7c363815d0e41 0x7640f38237165a)))) (q (q (q (w 0x5541ab89a502ce 0x24440c78003145a 0x556004840f009e 0xeac3c983fd17a5) (w 0x24cc145801f02bb 0x18e46578675088a 0x240c7815503d2 0x43c0278911081e)) (q (w 0x24441c5800305b6 0x5b43f6404f809e 0x2964202889d06d6 0x36ac53f81d90fe6) (w 0x26f4397839305e2 0x11ec4c583c707d6 0xed416b83af01a2 0x43e001804f13a6))) (q (q (w 0x1a456d83ed1349 0x93429f82930ca2 0x27a41e3836b06da 0x1cbc00183b51406) (w 0x195c17883af0726 0x38c5194155891a 0x398451684e90c42 0x1c7c5758a19084a)) (q (w 0xd4c4d28d6f01ce 0xb5c50189e9083e 0xc02789d3076a 0x59e1d78009021e) (w 0x19640b2853f0255 0x28b41b583710166 0x7640f4824d003e 0x59c0a582970526))))))) (q (q (q (q (q (q (w 0x195c246868302aa 0x29642ac889d0fda 0x280c4f48a7f1092 0x13c4e983b505ae) (w 0xebc1c9872f0006 0x296453f401f85e2 0x7e1d7801f101a 0x82c3108b2d1349)) (q (w 0x36c3eb81c3041a 0x2b845168b930d9e 0xed41ac81e510c6 0x2ce001804f13a6) (w 0x2cc0de8cc30485 0x37c4318a190a3e 0x7c4c581e506b2 0xc02789d305ae))) (q (q (w 0x1ef200fc10f1222 0x4f40dc867b0cd2 0x2862059c003076a 0xebc05980e71cc2) (w 0xc14589d305ae 0x26f414588631316 0x7e001804f003e 0x13e213845319f9)) (q (w 0x286200fc01f1265 0x44e98c6919be 0x32059ca191222 0x28cc0c787b3033e) (w 0x24cc50c8003075e 0x380a087c0b3021a 0x183c077412b803e 0x43a077c003003e)))) (q (q (q (w 0x3bc4c580090efa 0x2b2467040ef8256 0x7c268861f169a 0x7c020410f8012) (w 0xbf42c586888083 0x262c02089a506a2 0x274c3d98a33021e 0x2cc086812b01de)) (q (w 0x10650c80031266 0xa059c38f0955 0xe09580410c32 0x199c001801f0079) (w 0x276c24e80038082 0xa00fc009031e 0x372c1be403d84ee 0x54c552867d1092))) (q (q (w 0x322c6ec85590ade 0x29242668441084a 0x10637880030a1e 0x35bc0208a8d1225) (w 0xf448c83910f66 0x240c7823f003e 0x278c3ee8912803f 0x7c48b83910b02)) (q (w 0xc52484cd0a1e 0x240c789190f66 0x1c84004818f11ee 0x7e00182770012) (w 0x7c4818db513b5 0x7e004818f0006 0x134201ec4cf0905 0x2fac27d40418c4a))))) (q (q (q (q (w 0x99c5dd804b084a 0x27ea077c6f10882 0x12a087c0091966 0x99c298857319f2) (w 0x43c37880ef0882 0x3be08686390622 0x240778d4d0005 0x43e3c3800281df)) (q (w 0x283a095c3d51b25 0x27ec03883990f02 0x54c3c389ca82a7 0x14dc07a877b1426) (w 0x54e07789090c72 0x1c844fd850f01e9 0x24240a9800316c2 0x252c31c800901de))) (q (q (w 0x1dec00140ef8082 0x281a0aac51b02a7 0x3be00480ef14aa 0x59621384530359) (w 0x1b7c39c873b0be9 0x5a62da8c7a82cf 0x24245b080d313f5 0x240b5c92b1a9a)) (q (w 0x214a0b4c1690006 0x5b600e801b0026 0x281a0b8c07113f5 0x19ac5be41738b8e) (w 0x1ddc3c0801e831f 0x6662988002803f 0xa0d6c7850005 0x1e0400141af8efe)))) (q (q (q (w 0x74e2ba80028377 0xa0f3c5330005 0x68400141a5834a 0x7ee2bb80028343) (w 0xa100c5790005 0x169400142118ae6 0x8c62d08002843f 0xa119c5a30005)) (q (w 0x12f400142378b4e 0x99e25f8002847b 0xa142c5370005 0x14b400142878a56) (w 0x6ae0d580028527 0xa155c5690005 0x167c00142b78ad6 0x66e0cd80028577))) (q (q (w 0xa0cbc1970005 0x174400141a98352 0xb0e2da85ae8007 0x161a171c5b50b09) (w 0x16d43c442ed8b6a 0x7e3c1801e862b 0x59a044c0890559 0xe5c08a41678332)) (q (w 0xab629787e4822b 0x7aa07ac53501e9 0x103c00641eb88ea 0x27fc37f8d4c801b) (w 0x14d429381991212 0xe5417e876c8663 0x1c0403a899d08a6 0x1dc29087211b4e)))))) (q (q (q (q (q (w 0x11a4233808100fe 0x2424076873708d6 0x4a076c0d91426 0xcce23184610922) (w 0x1fc03b80d1124d 0x11ac23484670102 0x3b44fd80011212 0x1ee2076c7831396)) (q (w 0x17a403a81e3055a 0x2f8c4848085165e 0x1dc26d800100a2 0x11a4233808100fe) (w 0xcd63c189cb08d6 0x33402783950029 0x133406c890901c2 0xcd44fd833108a6))) (q (q (w 0xcc63c189cb01da 0x27ec06c82831211 0xcc44ff80ed066a 0xcc606c890881db) (w 0x27ec40387d501e2 0xf545f188b1115e 0x27fc509899d0256 0x128c213844707a2)) (q (w 0x3c63c189cb094a 0x3b607883ad01d9 0x3b607681691305 0x31ea078c0df124d) (w 0x3b44ff87091696 0x242406989268257 0x1dc28d852113f6 0x11a4233808100fe)))) (q (q (q (w 0x17640c7416988d6 0x2a340b6861f1082 0x27ec2be856d0e4a 0x20403f807716c2) (w 0x1bf4235846908ce 0x21020b4c16901da 0x2d8454689fb084a 0x119c040807f00ee)) (q (w 0x1bf4095846b08d2 0x3b663d816901da 0x109c095c45304d5 0x36820b4c4cd01de) (w 0x11740f681f701b2 0xca4220853d08c2 0x13b20b6c0450332 0x11720c7c5450a9a))) (q (q (w 0xaec22985ef0876 0x3c219ac23d0332 0x20403f846708d2 0xc6a19bc46b00ee) (w 0x195c01c8a070bd6 0x260c077839908f2 0x22c45508a0f066e 0x1bec0b088a914e6)) (q (w 0x5864e5859b01da 0x43c0b081531425 0xc0c180885282c3 0x58429083308693) (w 0x78c06688528663 0x7444a543618a7a 0x74607083610c4a 0x1b941a481f70c01))))) (q (q (q (q (w 0xcc438e861f03a2 0x2d920e8c6f10882 0x594140812900aa 0x145c29080751212) (w 0x20403f80770e42 0x584235846908ce 0x3bc29e8045010a 0x7460e889830882)) (q (w 0x36d448480d31255 0x7460b081d11426 0xad423080ff0ef1 0x59414084530a16) (w 0x35340b04349875a 0x3bc198898286c3 0x145c03a84cd0692 0x20403f80770e42))) (q (q (w 0x584235846908ce 0xd261b089090a6a 0xcde19b8d6f1305 0x17bc1b0cc1b0875) (w 0x5ca1b4c42708a6 0x834429417383a2 0x3bc2138165055a 0x252c31e80d91306)) (q (w 0x1d4484844302e6 0x1dc19b85170a42 0x11a4233808100fe 0x5ce1a4816108d6) (w 0x149c36783690ded 0x36448485211816 0x5cc0e88a0702c2 0x142c1b08ab8866f)))) (q (q (q (w 0x3bc258808d08a6 0x1b8c36b83371306 0x1eda19bc52702e6 0xeb40c78c910172) (w 0x5a404684530a16 0x1b9436e86d701de 0x1b3c29386e309da 0x1db431084b0811b)) (q (w 0x2344c183310e3a 0x1b5c0e88a07066e 0x2360b986e50dba 0x2344ff8b4b02c1) (w 0x240788982811b 0x20403f8077011a 0x236235846908ce 0x3be0a984fd1425))) (q (q (w 0x18bc48486e30b81 0x2344fd89cb0002 0x1c044ce86fb1426 0x11a437f807508a6) (w 0x1dc040807f08ce 0x284c3be86fd08d6 0x1d6077816b0df6 0x27ec03a851b021d)) (q (w 0x1e444954077811a 0x18dc4c18969136a 0x1441cc839b071e 0x3b45078a1302e2) (w 0x2344fd80750a3e 0x146c0a980771396 0x1d604689fb00ea 0x2543bc826708c5)))))))) (q (q (q (q (q (q (q (w 0x117203bc52f046e 0xa1c22e407f847a 0x184120408188a6 0x2f7c0bc83ed0ed2) (w 0xd3c17e81db0416 0x23ec0008962811b 0x10fc549878c81db 0x3bc01788f881df)) (q (w 0x1ec03586d109a6 0x52c0a882510ed6 0xa5c5ee825704ba 0x1f448c83b9051e) (w 0x223c14581df09b6 0x34400080db0192 0x2b84321891280d7 0x1ee47c88ff06c6))) (q (q (w 0x2b40cb82570129 0x12c410b802f0386 0x1d442df8d230ab2 0xe3c26d881b14e6) (w 0x414589010e5e 0x243c1708e3e815b 0x95c3d1834b09c6 0x1d4414a889d037a)) (q (w 0x604017855902a2 0x2b42098419078e 0x77c1dc838f0e5e 0x223c14589010602) (w 0x1ac15c80db0192 0x1f448c871311f2 0x2b600080d109b6 0x77c3778c85080d)))) (q (q (q (w 0xee4056807a81df 0x1f448c80ef122e 0x36c064888f09b6 0x1ac16d800101a2) (w 0x1c5c030841680d7 0x1c4c1058bdf02f2 0x2e12056c301069e 0x1144630809f053a)) (q (w 0xbdc0598b61065a 0x2b447f87010792 0x228c53584051042 0x2464459874f112e) (w 0xe3c00084db00fa 0xb1a056c0750e5e 0xdbc0ad86bd16c2 0x1014000845106d6))) (q (q (w 0x228c4108cd3112e 0x1d41c7872f0e9e 0x1c7c30f84868167 0x355c33d825081df) (w 0xc7c07786ff121e 0x95c05983c70686 0x85c43f81c3049a 0x1ec3898d230962)) (q (w 0x22cc1dc80ad11f2 0x77c26d807d1232 0x223c14589010602 0x34400080db0192) (w 0x245a035c06b0cae 0x1f448c806b0eee 0x34407684db0002 0x188458d89d480d7))))) (q (q (q (q (w 0x38c37e833d0c3e 0x1ec66689da80f7 0x3b406480db1116 0x1ee068806b1206) (w 0x2b62c181390401 0x1d72059c197005d 0x2b4059813900f2 0x974128818b0a4a)) (q (w 0x1e614583b904ae 0x1ba2071c73b1839 0x25aa077c5530aaa 0x1d2c41f40f18a9a) (w 0x34415b802e82b7 0x32406d888b0516 0x32140ad4161928a 0x58409c815b8516))) (q (q (w 0x222c0ef80d109b6 0x5864a280c901b6 0x53407181391289 0x95c292828c81c7) (w 0x5360cb81a5012a 0xee40b0814b01c6 0x32406d888b03be 0xee40a640e3863e)) (q (w 0x32406d888b03be 0x1e414a414d8296 0x52c0a681390cde 0x77c06883b909b6) (w 0x251406480db1116 0x2ca03cc0e3063e 0xa5412e8251015a 0x62a056c0910516)))) (q (q (q (w 0x2ce0ef83b90d56 0x14940568151005d 0x77c1dc80d10166 0x32406d888b0516) (w 0x19ec3348ba6815b 0x56c4a28139015a 0x32406d888b03be 0x136c071807901a2)) (q (w 0x2b8408289d480f3 0x222c03d894500f2 0x3b41dc806b1206 0x1e606480db01a2) (w 0x373203dc2330005 0x4c03940ad803a 0x1ce5d3801b003a 0x2ce4c38c2f1371))) (q (q (w 0x7e2071c2130cfd 0x872082c00f0032 0x1d43d0414b836a 0x56e03a8834829b) (w 0x1e62041c0750105 0x1d42b3416180ea 0x5ae03a866282d3 0x19120b8c07518e1)) (q (w 0x1d4328417380ea 0x63e03a8b848317 0x61a0dec0751a29 0x1d43f4418780ea) (w 0x74603a88388387 0x20ea0efc07513e9 0x1d40af421d80ea 0x73e03a81ce82bf)))))) (q (q (q (q (q (w 0x24ba03ac07501f5 0x1bac60240fb80e2 0x1ce439d80730dba 0x25fa128c7830eae) (w 0x1f1c4b64257803e 0x1c44c389b9129e 0x3674646425d968e 0xa364c385c3074e)) (q (w 0x4ae21384cd0255 0x2df4155866504fd 0xf4437442c78422 0xadc11f42e185fa) (w 0x18943038722863f 0x9ac1d68334865b 0x9ae266842708a6 0x9ac51243319456))) (q (q (w 0x1484198859b0c4e 0x378c2cd43358a32 0x348c19a43379442 0xcd628f8221066e) (w 0x2eec10882ab04fd 0x18dc19bc441084a 0x1484312859b1456 0xcf619a86f10a32)) (q (w 0xaae26782ab13c5 0x18646028bbb015a 0x1bc4220816d0a7a 0x7ec11f40ad810a) (w 0xd2e06f823e8693 0xcc42cd861f0159 0x14842878221067a 0x140a198c3350a32)))) (q (q (q (w 0x10f42e184d30576 0x114c11e85ef0102 0x166c691861f084e 0xcd41988a21142e) (w 0x143c290851f0a32 0x3de10c80f68663 0x3c46c78be110dd 0x17bc602821704fe)) (q (w 0xbf4379850d08a6 0x1bfc5fd89931456 0x11439086f90012 0xcc427e832d010a) (w 0x3c619884fd0676 0x186c269817d0585 0x40437e852f1136 0x3144e4432d97f6))) (q (q (w 0xd445e681011aca 0x2f92198cbfb05fa 0x2fec17e8351065a 0x1bfc51580091326) (w 0x1432196c0f11232 0x28e4437853d036a 0x114c30f8627148e 0x348c38f8427055a)) (q (w 0x146c28b8a211456 0x3c448c832d0e42 0x306c0cd807a865b 0x10f410a801d0ef2) (w 0x20428685f108c6 0x8f42f7842708a6 0x278a10ac3ad050a 0xb1c5dd8c05007a))))) (q (q (q (q (w 0x144c51084410de2 0x28e404282151456 0x884390871f0c4e 0x24641d6828517f6) (w 0xf6691832d01e2 0x24643468afb1455 0x1c7a163c03d01e2 0x28e431382c70c0e)) (q (w 0x17c1f68be4858f 0x6ac0938271066b 0x2bd20d5c10106aa 0x1b9c19883510352) (w 0x1c7c004889b1326 0x144c51587190202 0x246428782c71442 0x189c01e832d01e2))) (q (q (w 0xa4c19842719472 0x2437f89931456 0x189c1388724858f 0x40457a42719472) (w 0x28ac0d482fd06a2 0x2437f82c71326 0xf438f82c78df2 0xcc60788919065a)) (q (w 0x114c282821900ed 0x28ac03bc1010a1a 0x1c840568a210a26 0xcc430f8625050a) (w 0xcb401e8271058e 0xf607882211232 0x26ea03bc28500ed 0x852138c9891872)))) (q (q (q (w 0x43c4e842c780ee 0xcee1cc80708663 0xe6c1cc838f04e1 0x144c198807104e3) (w 0x2b401e86fb0e42 0x187c31282c7050a 0xde41c343318442 0x5f40bb825d020a)) (q (w 0x127c22a806f0122 0x1b3436982010006 0x1194015892f08ea 0x884339843d0c0a) (w 0x806188823d050a 0x86429c8e7705d5 0x9e435a88d30ee6 0x1a1432089a11372))) (q (q (w 0x1d943b083d5079e 0x1b3436589cf13c2 0x26e210cc6570b1e 0x93417583710846) (w 0x21c0be81770d6a 0x115426c86550122 0x5de29c853f0b86 0x25429284e70d69)) (q (w 0x18fc2c585c300f6 0x5dc0ef816912da 0x123410c88b10bfe 0x27843948ba30cae) (w 0x1b4c497874b1abe 0xa1411e80030d9a 0x32c40af822e82ef 0x7fc4b681cb0582))))))) (q (q (q (q (q (q (w 0x1a144d082790ee6 0x1d946de876107aa 0x2ad441087e31372 0x1bec44b88a3037a) (w 0x24bc46d86250c3e 0x32b20afc6cd0d96 0xc2c7815f02ee 0x187c39480f10442)) (q (w 0x8f44e7874b1abe 0xf437d8625050a 0x106404b818e82ef 0x235460982b905d6) (w 0x26e42cc86b504c6 0x136433286551042 0x170c45181bd02be 0x5dc2ac82b7195a))) (q (q (w 0x1ca407886cd0402 0x24bc1638a17010a 0x43c4e7874b1abe 0x2b401e823d11b6) (w 0x88430f8625050a 0x6dc3dc415f8662 0x195430b810502ef 0x1d4c5dd86650e8a)) (q (w 0x1ed2082c08509b2 0x1d941ea89a107a2 0x1ec00182f90b1e 0x4142e182b70e8e) (w 0xc44059892f0342 0x2144e7861f0df6 0x2ad431282211bc6 0x2ce4518aa1112e)))) (q (q (q (w 0x3541a287c5040d 0x268417f83d106a2 0x38442e689b9078e 0x183c4b682c10232) (w 0x1bec60280b3130e 0x214142823d0e52 0x187c3128de3058e 0x225c55a89cf0442)) (q (w 0x24ba059c8a31042 0x3c4486815f0342 0x261c3758a1f0ebe 0x57e1108de30de6) (w 0x1d7c0c7c0f100f9 0x140c07f82c2837b 0x285c229850b0992 0x6f427e8da70a1e))) (q (q (w 0x1b44379898702be 0x18944e7875f0d96 0x170a0afc2211bc6 0x17bc22984270992) (w 0x13f46d3850f142e 0x1d143a385c2837b 0x57c60281bc8397 0x18941108de3010a)) (q (w 0x22c408e89a0837b 0x170c26986130b82 0x369c2878a170bde 0x183c4b682c109fa) (w 0x273c37d81bd130e 0x2140af8c050c3e 0x1ca431282211bc6 0x261c307896c823b))))) (q (q (q (q (w 0x63a0dec3990736 0x273c3af81bd023a 0x4761108de30c4a 0x806349801f130d) (w 0x39fc09a828d05d9 0xa0209ac9870752 0x307c3b18a170d0a 0x46439a8819156a)) (q (w 0x1ee409a89b9079e 0x25b400f898716ea 0x19c459785f70402 0x273c37d811d143e) (w 0x2140af8c050c3e 0x46631282211bc6 0x13f405985190435 0x287c0de875f195a))) (q (q (w 0x378c0af81190376 0x4764e786250442 0x1ee209ac75f01e1 0x26e42e58105018a) (w 0x13641ea83cf1342 0x252082cbbb0ea6 0x20cc0cd81a90532 0x1d942c785970006)) (q (w 0x104c40c8ab50ec6 0x2cc5d1848d020a 0x156409a890d050a 0x285c35a82b9023a) (w 0x18fc2f784d90cca 0x1ca44f086fb0ebe 0x8f40dd8a1f037a 0x378c30f815f0232)))) (q (q (q (w 0x4164e786250442 0x9b414c81a905d5 0x163c0b588330006 0x2ad43b187650c82) (w 0x47615c84131032 0x1ec04a858b125d 0x1054708818112da 0x1ad421c84e71042)) (q (w 0x189c4f086fb023a 0x4142e185390e52 0x2e8c2468657050a 0x1d7c0598cad0ab2) (w 0x6ec50f89cf037a 0x57c6028119047a 0x18941108de3010a 0x135c0bb411d8c3e))) (q (q (w 0x1d1c07786e9070e 0x26844dc83d1060a 0x4741e383d5079e 0x2e8c32b85fd0bf6) (w 0x287c0de875f0166 0x273c30f81190376 0x57c60281050b86 0x18941108de3010a)) (q (w 0x2ce4e7875f031e 0x146450b40ef8b36 0x1234320816a820b 0x38e1e880e28233) (w 0x299444e8bc50be5 0x47668f87f914b2 0x170a0afc76f0d69 0x2294677837f007e)))))) (q (q (q (q (q (w 0xf1c1ed89b90746 0x5ae11e8462807f 0x70a0bbc1d51831 0x331c04f82a10166) (w 0x1d8c20a84130e3e 0x225c4518ab51042 0x1ca437d89cf11b6 0x5a62db8168831f)) (q (w 0x1c820dec3d50595 0x3c44a742018896 0x288411d8c44840f 0x8662c782310576) (w 0x2432117c6fb1889 0x114c60d42319b6a 0x1c04100423b884e 0xe3c1e7818e849b))) (q (q (w 0xb6c121418f939e 0x7941a7821307d2 0x145c7408a1684bb 0xbf460642638896) (w 0xa36259846284f3 0xb2e1d98ae11919 0xb2a175cae11c55 0x69404a42cb869a)) (q (w 0x1fe31e807e834b 0xbb631480f90d2d 0x378c05987f11441 0x399c4dc433d8442) (w 0xe6c1c7892f12da 0x33c061886e86c3 0x96012831a86c7 0xc6e1f482130bd9)))) (q (q (q (w 0xbf410981790c8d 0x4040448af486d3 0x8f4232436f8b56 0x2b9402643718c7a) (w 0x24621acc3b306b2 0x28821bccbff1936 0x7b43a9437d982a 0xde61bc837c86ff)) (q (w 0xd64365808d0099 0x2361bc89db1276 0x2464046800106f9 0x18ec586408d97fe) (w 0x28fc0a38a2086b3 0xde646e856f028f 0x9fc2bf8583028d 0x1454026899306f2))) (q (q (w 0x97a026c28b13b6 0x140435a41478cd2 0x189c63b81ba84bf 0x7c4c9808d12b6) (w 0x7c06f899286f3 0x24621bcc3791442 0x2884668800101a2 0x28e412886710a9e)) (q (w 0x7c4c983bb06f2 0xdf60048c2c86f3 0x21ba116c1d50459 0x9fc145813100ce) (w 0x54402640678266 0x13603381b9081e 0x96424a80b10129 0xc45048029052e))))) (q (q (q (q (w 0x55c098812d10de 0x1f62033c28b00de 0x1454034806d0e56 0x19c13f87470266) (w 0xe84026827d0276 0x21bc0368146809b 0x13423b8481196e 0x271449d83a10516)) (q (w 0x1363a58393141a 0xffa033c65f0459 0x7bc024406d8a2e 0x4c629a89e28093) (w 0x249209dcdb5122d 0xa8c55241398272 0x1920a3c90111ee 0x1b408740658c6e))) (q (q (w 0x1bb4375805082a3 0x12c41068164845b 0x96614e81c2841b 0x13942dd804b05d9) (w 0x66c04a427d80c6 0xcc3a6419b8352 0xd5c1728116852f 0xa761db88d0822f)) (q (w 0xa8e0318285024d 0x2d121c0c6391319 0x291c6a3871b0ed2 0x1ec40d383570a6a) (w 0x14c272804b018e 0xe2e1f787d2870f 0xd5c0da841b1689 0x12c2424391822e)))) (q (q (q (w 0xc408b43a1812a 0x224c061892e8753 0xe441c383a9075f 0x2cec49d43878c7a) (w 0x28444343919262 0x2861c48363053a 0x43c05087830721 0x8d420f83890416)) (q (w 0x2f9410781a7022e 0x2b9a050c38706ae 0xed414e88951ada 0xa5c07488891582) (w 0x1b943698309060a 0x82c1c384db038a 0x107c19080310472 0x83c0d38357046a))) (q (q (w 0x259405040e9822e 0x247a050c35701d2 0x82c647811703da 0x14c37e8d8481d3) (w 0x1e0c3ad42978a1e 0x3a414b80c50646 0xfc408b80310416 0x3a619f833907ce)) (q (w 0x28407483a5021d 0x69c1c38357024e 0x1ee41d040a1841e 0x28407c80fd0202) (w 0x45c029820f0416 0x187c63a80528143 0xd5c1c587690492 0xe1c087851b0142))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c134405380c6 0x5e41a086cb07f2 0xaa43a082db01fa 0x82c0ee8831025e) (w 0x360a050c357060e 0xc1c3c540e980ae 0x4be1fc8094822f 0x15c02e81171109)) (q (w 0x69e0388a16822f 0x2744714838901b2 0x142134c2fd00a6 0x28ac086826901b2) (w 0x142134c05313a2 0x28ac08685e301a6 0xa5e498805313a2 0x27441cc801f1451))) (q (q (w 0xa7413e81a6853b 0x9a44c48297144a 0x9a602989d11456 0x57a14bc2e70ae1) (w 0xb9c1a2879b0bf2 0x1e2c6c380f9010e 0x11143a68459110a 0x2bc1ab863b0ff6)) (q (w 0x1c4c03182ed0096 0x124442429d84d2 0x1e2c37286d30612 0x1fec025829d090a) (w 0xd5c031863b05da 0x18843ef429d84d2 0x10444c4804b08c2 0x289413486e505fa)))) (q (q (q (w 0x84a154c063053a 0x1e2c04d84850096 0xaa613483570552 0xaa4191caab07d1) (w 0x3c063844c8553 0x8e411a815e801f 0x126438980f9068a 0x9a4184800f0922)) (q (w 0x1e541548357053a 0xd5c18480f9163a 0x33c498400f84d2 0x3e154800f0856) (w 0x1ee412386b10481 0xd5c0078111022e 0x3e15482690e26 0xd5c38981790145))) (q (q (w 0x3c183820b04d2 0x15ec5f3898882bf 0x17543108abf038a 0x45c0d889bb02be) (w 0x3c00c83070416 0xa7451282a90866 0x1c4c02989d106ae 0x323c48f400f84d2)) (q (w 0x37ac02489348033 0x18c2d5852f0326 0x83c5f286d30dca 0x3c08083570682) (w 0x40454686348093 0x2bd2024c049001e 0x359414481a90672 0x12438c810106ae))))) (q (q (q (q (w 0x49a08bc00f0526 0xa8a0afc05d0352 0x45c6f5815f15ea 0x1c6408083570526) (w 0x40434e4117801e 0xa246f5415f801e 0x3c08083570672 0x1dc41b741938092)) (q (w 0x1e520d4c7190dfa 0x57c1ab803102de 0x6a42e441b18092 0x48c0248b09085a) (w 0x84c0af87190202 0x3c1ab8193179a 0x12e421740498362 0x2c240d8804917ea))) (q (q (w 0xd5c00787190202 0x40617e86ae8093 0x48e4c380711325 0x3e007852f0091) (w 0x62024c0110031 0x155c5d4415f8516 0x5d40be822d0d02 0x5d638b80951326)) (q (w 0x22c0ba871315d9 0x1b5c36c86d510fe 0x22241838b0903b2 0x247c0af8b410186) (w 0x22e0298357021a 0xc1c58481d91759 0xfdc1588e49191e 0x22e02983570116)))) (q (q (q (w 0x1740698e5900a1 0x30c4c980951112 0xdc18b880f07f2 0xd5c086808b168e) (w 0x18c56a40378092 0x14c1ab840902de 0x1740448ad48117 0x48c04583f9012a)) (q (w 0xd5c58486f90e26 0x1c4c06381228113 0xd5c04488890222 0x1e9a044c0370092) (w 0x48c063888900c6 0xdc04480910802 0x6201bc3570092 0x6201bc0370416))) (q (q (w 0x661ab803715f2 0x1bfc07e8a550145 0x1bfc6054037931a 0x1264c6800f0a2e) (w 0xde00780370031 0x83c1ab87410491 0x6407e8de500c6 0x22600785170dfe)) (q (w 0x25402e80490c8d 0x6407e83570112 0x2842b888888093 0x18e4044c3570e82) (w 0x6407c80fd0092 0x18c142816a8033 0x178c00c83810093 0x3c27786290096)))))) (q (q (q (q (q (w 0x3f41c080888033 0x662f1801901f2 0xda044c1530245 0x3943e440198032) (w 0x1e2c38b86e50682 0xf4400784ef06ae 0xe2407d40378426 0xd4413c8bfe8117)) (q (w 0xd140a583d08147 0x2d8c03840e58682 0x34419081f305d6 0x3ee08680d900a2) (w 0x36407d808b0649 0x28c1a882fd01a2 0x1bcc02840fb87f2 0x364045414b8dea))) (q (q (w 0x3ec072832501a2 0xbf408680a30296 0x22e07e809106a2 0x177a051c63d0091) (w 0x39626285110b26 0xb0a07dc56d0785 0x114c2858a9f02f6 0x57e37582cc8297)) (q (w 0x152c48e85810f5d 0x23ec0d5896e82d7 0x314224416f8a26 0x1e603c891c82eb) (w 0x25720bec62712e5 0x8445c1407980f2 0x64e1558425098e 0x25b40d4c2af12b9)))) (q (q (q (w 0x176c1ac407980f2 0x6c61f4820c8357 0x85c25883ad02c9 0x1464135896e83e7) (w 0x2438f87210c42 0x8d65eb8424845b 0x8d44b785191add 0x9dc4b0822d12e6)) (q (w 0x1e2116c07912ee 0x10944b7423984ee 0x25cc120cd6f0a32 0x8b411c81d300f2) (w 0x59c3ee816a83a7 0x143c28c896f099a 0x74c39086ed00f2 0x8b403c80090472))) (q (q (w 0x74e00f807882d7 0x188401b82e70e1d 0x24031871f045b 0x172c42f423980f2) (w 0xdc4342804b0886 0x2ad45ab87630146 0x31c4bc83cf0b2a 0x2403185350472)) (q (w 0x1e41788311168e 0x1cbc4b1800f09de 0x9f44b9423992c2 0x23ec0e989770472) (w 0xa120b5c93d02d6 0xbb402580af1b4e 0x25e4389897300c6 0x1e41888b4700e2))))) (q (q (q (q (w 0x3b400784ef12c6 0x2be0b5896d127a 0x24031822d0e45 0x3b4007851300f2) (w 0x25b40388979015e 0x1e41888b4702d6 0x1e2057c93d12c6 0x2a1c1bb416b8fba)) (q (w 0x5ac1e8821307d2 0x5ae49e8357015e 0x2a43fd81ef10bd 0xd5c088837700ba) (w 0x24f41ab8a868153 0x203c09783408223 0x217c0ee8158825f 0x4bc07e80f9012a))) (q (q (w 0x2a436b8ba50222 0x25cc49e8357015e 0x5ac4b9863902d6 0x18e44b940a9927a) (w 0x12d207ec93d02d6 0x25b40388111803e 0x24f403c896304fa 0x217a097c16b12e6)) (q (w 0x25e409b878b052e 0x2a410580fd025e 0x24f41ab816b12e6 0x23ea054c0af060a) (w 0x54c03c80a904ee 0x64a07ec4fd12f2 0x14644b784cd0e32 0xc1407e850f0a42)))) (q (q (q (w 0x3b44b688fb015e 0x7c4bb40af8152 0x4be3ee826a81fb 0x14644b7852112da) (w 0x3b4057897300f2 0x104a054c0a911f6 0x1ad2057c2a70542 0x35bc03c4137847a)) (q (w 0x1e405e80a98152 0x187c28780ac82d7 0x353438f87211a46 0x44b682210012) (w 0x1e40b589730152 0x7ac5c140a992c6 0x35c5dd837b099e 0x18dc220853513c6))) (q (q (w 0x5ac4b985590de2 0x15420c9c0a911f6 0x18dc2208223038a 0x25cc05488fb0326) (w 0x3f403c811102d6 0x5544bc40a980f2 0x25b41cc80711ade 0x3f44b180790152)) (q (w 0x2a63be807980f2 0x19b207ecb4b12dd 0x36d447d4111860e 0x55603c8053021e) (w 0x23ec056868d01f9 0x187c49e80f11a46 0x5f44bc84fd0a1e 0x52a07ec93d0e3e))))))) (q (q (q (q (q (q (w 0x25b20b5c4cd0a4e 0x554054800901fa 0x25b40d480a912f2 0x3f61d880788153) (w 0x2f7c10b86231279 0x25cc48e80db10be 0x94c36586f30686 0x55603c82fd01fa)) (q (w 0x5540becd6f12b9 0x3f607e817c82ab 0xc2412986cb1b01 0x1e40aa80fd02fa) (w 0x5561f88cba81fb 0x5ba07ec07901fa 0x1e4287851f0a36 0x55403c40a98152))) (q (q (w 0x1de42d541558152 0xb74018885e82df 0x2a407e87190456 0x2a439040fd82aa) (w 0x3f607e896f0dfe 0x2a407e834d02f9 0x2a664f807980f2 0x247207ec58f0005)) (q (w 0x43c4b1415581a6 0x64e06f895c82fb 0x1420e9ca490e41 0x18c12542178002) (w 0x12340b9422386ba 0x1d440b180b50a7e 0x1cbc1c7836d0e9e 0xcbc40d8a73080a)))) (q (q (q (w 0xf2417b881914d6 0x7c0d440b58e02 0x2d840dd416392da 0x1e44af870102e7) (w 0xf4c197416382c6 0x136c03881f08457 0x7c4155896c83e3 0x1ac4b641f18a1e)) (q (w 0x103c59c891d01be 0x664155406b82c6 0x1ac0f880a881bf 0x8b628d80a883e3) (w 0x8e6290815511f5 0x1c840f8822d12da 0x7c603c895f0e02 0x8b44b682390151))) (q (q (w 0x30c06a885e8473 0x1c459c891d16ea 0x8e4332815312f2 0x58c0aa896d0c6e) (w 0x18c691893c848f 0x2e0c21e84650102 0x7c431b823d048e 0x144c4b7850f0472)) (q (w 0x5560aa896d0152 0x24740fd82410325 0x3b44b688fb0472 0x217a076c40f02aa) (w 0x23c49e8a470d76 0x18843138453055a 0x64c26887110c3e 0x145c4b688fb12de))))) (q (q (q (q (w 0x257c380822d1a9a 0x2474076897300f2 0x25b20aac1530152 0x5544bc806b00e2) (w 0x13342138c568327 0x3114279896e83e3 0x29ac55a81f11292 0xbbc26885950c42)) (q (w 0xf5439481930352 0x143c035815512f2 0x25dc07689730152 0x1e44af870102c6) (w 0x195c6e7406b82fa 0x21429e8b7d038a 0x2a6213816a80f3 0x3b622080450c61))) (q (q (w 0x1aa027c4cd009d 0xc2c0a0406b8472 0x1b44d041418e8a 0x1b44e84155942e) (w 0x5f60ee81aa82c7 0x6920c9c0091695 0x1e0c51b4197832e 0x6a61bc893a834b)) (q (w 0x7c611e83ad0101 0x1aa0b1c163132d 0x447e422d85be 0x247a120c9870473) (w 0xff43ba424783f6 0x29544c6424b8e86 0x247c37e81fb084a 0x1c4410f8a9f0322)))) (q (q (q (w 0x14644c485210a1e 0x9aa134c51f130e 0x263413cc71f0c42 0x261c48f81fb084a) (w 0x148428c89890a3e 0x9a613489930df6 0x4a415684431111 0x187c3068621041a)) (q (w 0x9f637a898d0d96 0xa7c0c385630009 0x1c7c13e88fc800b 0x261c378870104e6) (w 0xa266d38989177e 0xf546bb83f5045d 0x54c00189930b1e 0x18c0cd837109d6))) (q (q (w 0x263430686210b66 0x144c4c3823d0de2 0x9a447e850f0512 0x224378827c8337) (w 0x9a447e819b1312 0xe6c380871f0e42 0x48a044c97f0512 0x64436d8a9f011e)) (q (w 0x2d840a9419b9312 0x24fc07a89870246 0x66c3108d23131a 0x23f4287871f0c3e) (w 0x24fa0cdc72104d2 0x48c13ec98d01ea 0x109c38886211a46 0x23f40cd82898c3e)))))) (q (q (q (q (q (w 0x262438f872104d2 0x2ea460d84248337 0x2142f28c050246 0x291c4c342938bde) (w 0x8340518889177e 0xab40c882930c1a 0x23f4144850f0c3e 0xe6c38f872104d2)) (q (w 0x1c044bf80891312 0x48c5b0821e841b 0x348c13e4123930e 0x1c7c30f820d0c42) (w 0x48c390826911fa 0x25fc1cd89890336 0x66412041238e02 0x12c22e419b850a))) (q (q (w 0x26340768441047a 0x264a076c6570cbe 0x261c0768ba302a6 0x1c7c390861f0a26) (w 0x13bc044839b0e02 0x25fc0918da70336 0x31140c080fc841b 0x54c4c983d51a0a)) (q (w 0x91c380819b047a 0x66c38f861f01da 0x225c55a808909de 0x144c4c38da70736) (w 0x1c044bf820d0e42 0x95413040898246 0x3b607183d10426 0xb8a07ec2550d41)))) (q (q (q (w 0x1aa091c47308fa 0x12c4218419b83d2 0x28ac2868a3883d3 0x114c04782ce841b) (w 0x90630f87f1144a 0x1432123c78f00d5 0x244a12ac20303fe 0x6c21642618002)) (q (w 0x1aa13ec01d0026 0x66405641e183c2 0x20242b1818a815b 0xf6c1c98c2b0fda) (w 0x101453582ef0e52 0x157452c889d0fe6 0x189c12080f08317 0x2892144c20303fe))) (q (q (w 0x285a149c62708a6 0xcc214bc619001a 0x1e450b87210a36 0xbbc380861f073a) (w 0xa5c0cf893080f3 0x43a03cc07900d6 0x262406c8a1706ea 0x9544e8890f00f2)) (q (w 0x189c120820d0512 0x69a03cc20303fe 0x954138899b033a 0x89c30f808500f2) (w 0x80c3138241041a 0x2d6c04a407983fe 0x139c43980ff00b2 0xb3c25c851d0962))))) (q (q (q (q (w 0xa4c297842702ca 0x189c30f8913144a 0x193c0b98a1680b3 0x16403c850d1452) (w 0x1c0410181ff0512 0x1e428983fe80f3 0x5460a8807882cb 0xcf4056cda70159)) (q (w 0x7fc110815102ca 0x54610180790c3e 0x1e41ff851702a5 0x67610b8de282cb) (w 0xe641898acd0b99 0x6ec51b420385de 0x8941a5898d0406 0x1b4110819d044e))) (q (q (w 0x189c0a881651472 0x43c4ea416580f2 0x5440368165033b 0x21ca03cc62700f2) (w 0x25ea0a8c0dd0196 0xa414641658032 0xe542eb8ba91112 0x64429385a90b72)) (q (w 0x1c04253897b0256 0x264c39086fd0dfe 0xa6392861f09fa 0x1832101c4fd1325) (w 0x447e80550032 0x129c014897b130e 0x80c39086fd0e02 0x19d403540198e4a)))) (q (q (q (w 0x12c524807e8053 0x2d5410d40558a1e 0x7b40d5888280ff 0xbbc2de8db28357) (w 0x86c0d588fd09a2 0x1fc489807d0e52 0x7142ac8cbc8357 0x143c02a860519f2)) (q (w 0x23da101c6390de2 0x19cc106c67d0ade 0x18e45dd88fd0406 0x154378850f19f2) (w 0x71c10d807d0882 0x245c394807f1226 0xd3c1b98ae48407 0x15438c82031106))) (q (q (w 0x71c0d588ff0882 0x103c03f89130de2 0x245c10d807d0ebe 0x1f669088f880ab) (w 0x15610d86fb00aa 0x15422f801f11f9 0x99c35a405589fa 0x189c47c407f85ce)) (q (w 0x1bf42f281c11226 0x1bf422986fb1232 0x2f520d5c6ff121e 0x11ba0e0c1f7008a) (w 0xeb414042038012 0x112c0d587248437 0x80c37d891902a6 0x200c44b80748357)))))))) (q (q (q (q (q (q (w 0x80e380880d080a 0x3184112c29b0385 0x12ac04f820306d6 0xe3c39780b5082a) (w 0x61205ac2f70792 0x1e0c481418580aa 0x1544814185830a 0x9063838b60844f)) (q (w 0x9565148425143d 0x178c4ec8b67027d 0x2e605c8126827f 0x27f2093c26911f9) (w 0x2512026c74b009a 0x1c6a133c997001e 0x18c1f481b1148e 0xa2621382ad08a6))) (q (q (w 0x10aa07ac63b01e9 0x133467c80c7133e 0x1b9435c428d8a52 0xa6e1d5806a852f) (w 0x1aa14ec3b500d5 0xb6c03541e583ca 0xa9e16c806a8543 0x1aa0ecc1d900d5)) (q (w 0x19ec03542a98cf2 0xabe334806a8557 0x7f2147c28f00d5 0x1bc03541fd84da) (w 0xa46148806a80df 0x7e214ac29500d5 0xb5c03541f984da 0x96e12d806a8563)))) (q (q (q (w 0x1aa13dc27b00d5 0x1084035406980d2 0xb5e3fb806a859b 0x1aa16ccbdd00d5) (w 0x39c03542db8ca6 0xb763c9806a81cf 0x1aa16fc26d1679 0x162c035428b8516)) (q (w 0xc2613684b485c7 0x1aa18bc26d1671 0x7d403543218d06 0xc9621f806a83eb) (w 0x1aa0dcc1b900d5 0x3403543318c32 0x4f609e806a801b 0x1aa19cc61500d5))) (q (q (w 0x574035433d891e 0xcfe1de806a82bb 0x46a1a0c7c300d5 0x974035411b84da) (w 0x9b6733806a84bb 0x2752035c0e900d5 0x5444740e984c2 0x1d6a009c01b0026)) (q (w 0x286a130c0e1019a 0x447f40e981d2 0x9721a2c9971342 0x7400943598c42) (w 0x15742db88d28027 0x348c19687210cc2 0x22743a78c2b1a3a 0x1fcc52c8ab50852))))) (q (q (q (q (w 0xe4c004872f152a 0x450f432d85e2 0x3cc115436d922e 0x8ae1cd82a481e7) (w 0xa9620782ef0719 0xb6c14d88a50025 0xb6e37883368027 0x18f416d87dd1471)) (q (w 0x1464515826b12b6 0x3c4290851f1442 0x12c33985d2866f 0x37c16d8bbb04fe) (w 0x1bc431b84411c02 0x35ba16dc199047a 0x3c44ad4337866e 0xcde19b8993011a))) (q (q (w 0x2341b9c03d12b5 0xdde3a58138811b 0x4f60cf813d1201 0xabc155882b0371) (w 0x340cf813d1202 0xe7411683930712 0x6e61cd81cc827b 0xfca0e6c04b0145)) (q (w 0x13540af40bf817e 0x84c54380368557 0xab438d42af87d2 0xde61f480630362) (w 0x220a1bdc4cd0ced 0x33400ac0e1002a 0x38619c80cd81b2 0x73a0a6c22b0299)))) (q (q (q (w 0x14ec08c41cf8306 0x2e8c3948763045e 0xcde19b89188233 0x8fa19cc29d047d) (w 0x2b2451043818342 0x2408b823f01a6 0x264c01e895b135a 0x3a08bc337011a)) (q (w 0x353448c43878326 0x256c4d68009070e 0x45c0468993007a 0x45e2948288807b) (w 0xe94069c0d31441 0xa260468993047e 0x14bc1bcc42706f1 0x4a62228128870f))) (q (q (w 0x114c515851301a5 0x12438f87210c42 0x264c11f80090c7a 0x28e2024c289011a) (w 0x34e144804905b6 0x9fc058814f0281 0x5643a080950816 0xc4e282370576)) (q (w 0x207444e855900ea 0x1fcc52c879d14d6 0xd8c53081dd0bb6 0x144c515832711e6) (w 0x10cc11f81a1047a 0x143c0318371087a 0x34c51080090e42 0x276c01e80491472)))))) (q (q (q (q (w 0x28fc0268289021e 0xdcc04689930352 0xcd41b7403d866e 0xde426483328093) (w 0x18f42f7842708a6 0xf2026c52f00c6 0x8a438e408d82a6 0x122058c7a309c2)) (q (w 0x12617e84b70e32 0x23e2069c4a11289 0x34e06980011ace 0x34e069834b129d) (w 0x1920a0c7eb12a1 0x286a032c0d90652 0x4e44a2415996c2 0x6ce00481b28353))) (q (q (w 0x8a64bd80891321 0x7ee0fd81e70f5d 0x54a13fc77d0079 0x143c0014289874a) (w 0xca608789d885b7 0xcce4bf8de913b1 0xc2c06783a51111 0xc2c5f482ff061a)) (q (w 0x221410f8cf2866b 0x87e216850f0a26 0x87c17f8d6f1111 0x1b4c37381fb1126) (w 0xc2c18680cf066a 0x22440d68072843f 0x1ce239847f08fa 0x222a0d6c335021d)))) (q (q (w 0xf403981ad0676 0xcd40fd8893043e 0xc2c18680cf1112 0x1ce36986e705fe) (w 0x273a0d6c1af0079 0x129c0d7c9d11592 0x87e144803c83f7 0xa264a28001129d)) (w 0xbfe4ea82171435 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,8191345279406278180960),(2,517282369375199249126591926659286647021574),(3,19647332235249081842401302),(4,974901),(5,212945636025510547506212257796),(6,7121163857117447626796),(7,100616656592982),(9,4138082032883903588031648078766124),(10,7859128216003466641473),(11,106115154387046),(12,98961952612404),(13,128657491853459),(14,128657491853475),(15,2072629),(16,12953501750),(17,1387164214124494853),(18,1387146622408237061),(19,15827612679809471152133),(20,15906676780),(23,8117522257818525302825),(27,9408663729242681507942),(28,129757741752422),(29,819744746271850540),(30,2080894),(31,340317595600916221537103326625334477447223),(32,6912647209),(33,1126030764498788522),(34,15638241382),(35,6789226074625289551974),(36,64986884076261718925451382),(37,14362927207),(38,7932964735742563369013),(39,7969961830872614371430),(40,1026937271796375576),(41,106115154387097),(42,83571407069208),(44,68914896510000376268005400),(45,9408947483511224983702),(50,8449581680388623106150),(51,4612154448317998604333),(52,86321394720812),(53,70124486732194070666453036),(54,6510272567),(55,112710479093804),(56,954832945695694908),(57,102816350970009),(58,7708108024709140642088573473316870),(59,70126147114808786574688352),(60,57728051781671),(61,66499000725600768852484192),(62,756688308201644056),(63,8781713156152497414240),(64,8560257638483480068192),(65,1823983139865886726),(66,15369789542),(68,7084360440960562659373),(69,6752323574879898247233),(70,1032288),(71,17114718310),(73,8052879221496571355089760751337478),(74,11678236816),(77,9408668240540568199334),(80,8560320675132556468377),(81,108862993801312),(82,75566940623001157109194899),(83,756693258285949060),(84,9371927892375013998689),(85,8523538517),(86,8560320691625163276375),(87,1441212908016468015),(88,8539409486040542083463683443957842),(89,7822284248207340503081),(90,309504959495711182305943158790),(91,6778716201),(92,7969822190145161552008),(93,117110874611776),(94,6778429481),(95,125908242833573),(102,117110136389697),(105,103915996905512),(111,125908779966560),(112,64382199792007019057651756),(113,1071982617677865062),(114,68626385329631267472830494570722287701),(115,53198639584143957704482860),(116,1026937276159164516),(118,7748447500750270777895837724754022),(119,954868682642325545),(120,17045987353),(121,93696104843584061894443039),(122,125908376952985),(123,74356059205296692793827430),(125,9335151500017132019908),(126,8449464570855527096422),(128,824258248953741414),(130,963886874463207449),(132,70126147114825282269544600),(133,5704687641),(135,1581152),(136,75566940623002805772673187),(138,11363649248705267540013),(139,968391029215666278),(140,520014597561169296016584266218486792421420),(141,77078319114301793599070233),(142,309517654545023244365528997924),(143,1076460377708183655),(145,76170481051454408871673953),(146,8560081976655523119257),(147,98966247776308),(148,8449577152597860589670),(149,122060220833894),(151,968391024651796533),(152,1031445275242807449),(154,8523161625),(155,1071986469256953952),(156,1135012665723715625),(157,1134990677504917601),(158,58336463637041689238347800),(159,8449626716385634648128),(160,55315034725412823410139176),(162,824258248953856158),(163,959350287406301208),(164,229252201373749),(165,5152341171721279825606016710262881),(166,51177813302347449751400561375073927174),(168,1026937823901753444),(169,2089056),(170,963886880704438356),(172,1026937271192682593),(173,1783483732595408962),(174,631420753558776210592141303852),(175,76473782570673566584815718),(176,1841997538375368710),(177,963875885588160576),(178,6641589058989466239028),(179,139105066983520),(180,262472003748216236331858755650),(181,76775866325516148255015009),(182,1031441424803741792),(183,64986552030359843314581657),(184,14610393299268996825094),(185,16979509333),(186,604171565474004530246455754792),(187,11363757354887533731885),(188,9076626847213796245663),(190,125908376952995),(194,16979787800),(195,4237577169921632248848063414657918930960883718),(197,6267579042080855597768039576559669),(198,9076870068534930620518),(199,943374390088021095001650323500),(200,896315288739037236),(201,6510272565),(203,95668317429856),(204,14564368480),(205,125905424130092),(206,125351037239360),(208,88521223381088),(210,125357278593124),(211,7896161296493450895420),(212,1135012670488715328),(213,100615515463704),(214,12953043040),(215,963886881375699008),(216,118208842719334),(217,12215287927),(220,126035128849273409797201961),(221,2072672),(222,38386678585976561416445977),(224,9003042556541890764902),(225,14811038588914364519153670),(227,1134990673343651864),(229,1130520068394278996),(230,963863239258333280),(231,3434484912724625886114480814164748029873225734),(232,14610114065644726198278),(233,117657945686113),(236,92919806844972),(239,7707630123940087290879244191105069),(240,125905155678252),(242,99517145063468),(243,119311307055200),(244,124804368728166),(245,73753109117679898526916813),(248,118210654158944),(249,118209782243430),(250,70124486700667224745820204),(252,6641584561993418833965),(253,963886881376206912),(254,8412526036265064235053),(256,116558434058337),(257,96725687580922462503100422),(258,176475643224114),(259,1144030864859627545),(260,1053939631060721826),(262,8634071639125398847512),(264,121510330736736),(265,100616656707686),(266,69218936092636716785778784),(267,1026937271796539457),(268,945853595709102781731126804542),(269,130857052069990),(270,15053106174029839482925),(271,8456413237),(273,8449424034059894685849),(274,14810964797434470053576710),(275,105563317854232),(276,9298023804345707298861),(277,983017483092685556456836407302),(278,12953460780),(279,1720444885033271358),(280,954846692409876564),(281,122610244640864),(282,8449577176785236746293),(283,122609976205408),(284,810731501515186228),(285,995415928669397094),(286,1712224),(287,156),(288,69825498619959),(291,1044961022799421484),(293,9408947493956987871376),(294,116558433886263),(295,9408915957763809050708),(296,16980599013),(297,9002880406064719110308),(298,9298190458418883117140),(299,139101107290176),(300,14810964783923121415651334),(301,102815814148140),(302,824258248953348140),(303,71335183583371458252169318),(304,5152356035465264996117802850336930),(305,64080079026581600010444884),(307,7084238822330750910504),(308,98962019614745),(309,118211795009632),(310,842272646657376300),(312,70126147110273296613515325),(313,6510010393),(314,4612140932570844381229),(315,6509994009),(316,968391025792688224),(317,103915728494636),(318,128657491853511),(319,1581182),(320,1071984269831364710),(321,8523538457),(322,14563876960),(323,14564384864),(324,954868685393428505),(325,102815277228076),(326,9003002018100078198937),(327,8707709976289287110700),(328,8707655929794820931628),(329,8412611571668608532521),(330,8707709972990349377580),(331,1022416631484268646),(333,103916399468588),(334,106115556941868),(335,11806479192865353621549),(336,11879653420),(337,6789163015433339715680),(338,106115086327859),(339,97318121644076),(340,16980484140),(341,626473226818957860211589800038),(342,1108003716101988454),(343,9408668240539964088422),(344,106114751733804),(347,121510732996704),(349,122610245099616),(351,1031443075212386440),(353,1144036915529629793),(355,70126147114800540237480032),(356,99517144965164),(357,8449478081104519077972),(358,9224214310600945303596),(359,1071984267951915110),(360,1135012671696379957),(362,12953460894),(363,1031425481080111148),(364,71334187369106840199864364),(365,8191345275005009920089),(366,71333523232270393587933228),(367,128654337433645),(368,75566866754951270469378150),(369,86321931624492),(373,69218825439202670265180244),(374,8449433037409784758374),(378,169328817643539),(380,1144036915261628574),(381,127558718431396),(383,1026937276158959716),(388,1135012663307706413),(391,64878501732389),(394,139654889734241),(395,1135006066506440749),(396,139094730997785),(397,1108014713231712358),(399,14832853088),(400,71333560125761289786007596),(401,1908905),(402,9002857885317668872236),(404,138546787385408),(405,1396149973036613654),(406,76771401668428982986842153),(408,125908376404012),(409,9298154425228381814848),(412,12953559084),(414,70124191552760394246045740),(415,9335178530960543293484),(416,75565907353110007013204012),(418,954868686333870134),(420,14832803936),(421,1745077),(428,6752323575426029756460),(432,7822234707510518358077),(434,6913040472),(435,100067035111527),(436,74355727132377068313051238),(438,1135023664531472449),(440,972885282994061408),(442,8523620437),(443,864759854441955369),(445,118211795402854),(446,1396146124611698710),(447,9003069581441411489961),(448,10805780576),(449,855787295844155546),(451,968366838885941350),(454,12214337590),(466,6510256181),(470,1908838),(471,954852191713132628),(480,8449568151996481077272),(488,16577388646),(494,531481387388444697),(495,1135024762163830873),(500,15637749862),(502,106115691372688),(511,720951),(518,130307497607301),(520,1148542162075721830),(530,125908847091925),(531,16577650790),(533,108312768168068),(535,116009349562500),(538,130307496837164),(539,1144052309028421790),(540,8762575415826386485493308668231740),(547,17114783846),(549,116558433886297),(552,37783433354935644885319712),(553,14430036070),(567,117108189331480),(568,58337681405931214381228185),(572,14020097521898660306997),(574,120407396073604),(575,129203489095812),(592,12953559221),(595,14362771575),(596,1396207697866973237),(598,11806208973589176516653),(599,11806488200064876847136),(600,15235047526),(603,9408807857626910466201),(605,7010591510958192271462),(609,1062975417483559045),(613,15052948535398095282194),(616,852021),(625,186923151450197),(627,16040452198),(634,824251651548455014),(638,1040472),(639,7748464846418852977324119278141534),(645,972895731106103398),(646,125908511146086),(670,125908376911974),(673,69218825353623829635694676),(685,38388006945207401260097577),(696,70126146975193350909665413),(710,7121285486199331594393),(714,124524045456307010006327346),(717,1040488),(718,1648378493627318318),(736,968389380887748710),(737,1053962173800874068),(738,1071984266945257574),(739,7919673385),(743,1099008066819752038),(747,972895729294139494),(750,7121267469050499432550),(752,6912663593),(756,139103590449254),(759,15772344422),(760,8449577159745693040742),(767,3547451),(770,1062977070777794724),(773,40878466949022954550415721220490584117),(774,1026919682362122292),(776,1071974920156921958),(777,63475342877371967802991994564554702950),(789,8560113501852042043494),(790,963886876409471060),(801,6778445865),(804,70124486763724767159984230),(807,139103590588518),(827,968391031967105126),(830,1053962173263577112),(835,14093884496543895527471),(838,968391030155190374),(839,9335083943821416136806),(842,609136625364764877852272533606),(845,76473634848091742301085798),(847,1031433178601300070),(850,7010587006259187490918),(857,1144045712361414830),(864,73753182891128349166551142),(868,15938536383717355175986),(898,12618144956902162473030),(903,6752301057431114416230),(906,74355948493304303560368272),(921,75566940622974765004636292),(928,11879653534),(934,108314177724548),(940,9224227824150620053674),(947,1720444884026638398),(956,95668116070537),(965,9408663734191557648528),(971,15089733908562725355524),(978,3547417),(979,828755251108757640),(988,108312969625746),(989,238048294395957),(997,7010587004609315938406),(998,1139544861512597606),(1000,5704704025),(1002,3514711),(1023,843864),(1025,3449143),(1027,3547447),(1040,3547457),(1046,9076667381809868628134),(1048,8449410519962276364451),(1051,125352782102624),(1060,68725651234869),(1070,1031430429822328876),(1081,1026909785281298532),(1092,810737003167514676),(1093,864780198695960640),(1095,729666712316706840),(1096,1134996176338190460),(1097,954852191243370580),(1128,1134996177076559996),(1157,529902416081260367648156778536),(1172,1396149973036736550),(1218,8523653161),(1267,792721505616273548),(1314,73752924596187718491054169),(1315,1044952224827121797),(1316,117657945514073),(1321,3416373),(1324,3449141),(1328,169328817659957),(1333,3383607),(1336,852071),(1337,3416445),(1341,101166412513425),(1343,169333179768885),(1350,843877),(1351,11363649245956354228269),(1356,15237560108916392214578),(1360,3547445),(1369,1777791),(1370,3383679),(1371,9076770979996407218326),(1372,8375812720143709257879),(1375,609122116668419432823647404168),(1377,73752924596188818204934349),(1378,1777782),(1380,7919558741),(1384,97318120980524),(1392,1031427681110368419),(1408,1053962173935091798),(1414,1044961022799683748),(1427,109412682227752),(1430,852023),(1431,139103590695076),(1435,609137229680181815514833797252),(1440,1135009372758876221),(1442,8560118009301034098824),(1445,7919640663),(1450,8523669605),(1454,1950094376739184676),(1456,7919640661),(1466,1062977070777671843),(1470,1062977070778040533),(1479,139102448779348),(1482,945879886451055117350778314799),(1483,94905362591999278646181930),(1484,1819515279467397166),(1486,7822284280641524047925),(1489,1711437685778645052),(1491,1053962173263904832),(1492,1053962173263806516),(1494,9113493306615820222627),(1498,14093884498192558989367),(1501,1099007517265797316),(1503,6510256183),(1517,1026926276076109865),(1521,712789),(1524,89070979194964),(1526,1062975420302172324),(1527,1130533264211386532),(1529,1148548761561784510),(1538,134155788370125),(1541,64878099079256),(1547,14094388902452215595102),(1556,1711436585125814331),(1558,11437512780696078565398),(1559,169329153237045),(1574,74356833941526190629372056),(1578,11437553318590417379350),(1580,963875881293094976),(1584,792376530320781445275872280607),(1585,9408870918461617520724),(1587,1745049),(1593,4612100397975174750249),(1595,6980116565),(1599,105565330800704),(1600,1391648023146627120),(1612,209460992057380),(1616,55531847458857),(1618,130307497607292),(1620,1031423831544315944),(1622,1711437685778513980),(1625,7919542297),(1628,75566940623001156505100451),(1634,14093884494344268292155),(1637,4259615216634865379300079022350520556188090398),(1638,8523522073),(1642,11806208974139200626713),(1660,9003002018649968648388),(1665,11806479192865823391789),(1670,572008833682432038),(1675,1711436584387829820),(1681,843817),(1702,7919640601),(1706,6980116505),(1711,9298113881829370470453),(1713,9297992278594801811496),(1715,1482905),(1719,720949),(1722,55531847098393),(1723,14020097521898190544941),(1740,1112518865903722660),(1747,794711),(1752,9371972910221762240575),(1754,8523620377),(1760,6913007701),(1765,1058449279075770522),(1777,1026937274548166740),(1784,92369245077544),(1786,8523620439),(1787,105564391399488),(1790,117661972045908),(1792,1031443076219535558),(1804,138552827412577),(1814,70124486763723117422739619),(1823,968374536876777616),(1833,9297983254902872915992),(1841,1950127362490671140),(1848,74357940935341590908985522),(1856,968378385771700377),(1859,4686036000205011591213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480546 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x412186c12709f9 0xdb44ec41058a3e 0xcde1d1823e866b 0x84637882111585) (w 0x54a19dc0dd047d 0xe640de43638a42 0x67e0cf823e837b 0x1c41c7839b0075)) (q (w 0x1a544d58b0d0166 0x114c04285f10d1e 0x8844d189a7084e 0x189c312840f0c3e) (w 0x1034360403b807a 0x170421786d109a6 0xf4422981f3055a 0x1c400081c706df))) (q (q (w 0x71e312840f0166 0x133422985c10211 0x189430f8221038e 0xcec4394109807a) (w 0xbfc29381f30bae 0x1894313840f0212 0xcc23e4109807a 0x7cc0b585d701f6)) (q (w 0xbfc37681bb0a4e 0xaaa019c3d1007a 0x6d401a87b90e9a 0x94428685e90f9a) (w 0x103c08480330dd6 0xce31283d10c4e 0x1d344c480bf02bd 0x2cbc1288445003e)))) (q (q (q (w 0x289404283d10bd2 0xd631286270066 0x30142678bbb1601 0x8fa05fc4410da2) (w 0x37c27e8a450ade 0x1bc45dd86731602 0x69c2208b7d017e 0x21401a8a2904e2)) (q (w 0x189430f8033144a 0x156a019c03d0c4e 0x2df41988a290cae 0x28a201ac0850c9e) (w 0x2cc0d3827102e6 0x103c30f8a25006a 0xd637d86270c4a 0x15437d8b610429))) (q (q (w 0x103c11080b30002 0x1a5429e40bf8c4a 0x187c11080bf08a6 0xcc01d8035084e) (w 0x2fe01e8625010a 0x1bb4027869b0519 0x26fc455822f146e 0x8ec1958d0d1006)) (q (w 0x9ac0a580eb0b1e 0x133429386770256 0xd421380bf05fe 0xcc01d807907aa) (w 0xf43138625081e 0xd656480b28067 0x2b201dc3051ce1 0x1894019861f0442))))) (q (q (q (q (w 0xcc37d840f006a 0x319c02a4035807a 0x103c01e82ff01e2 0x2b6145815080f3) (w 0x1e2059ca7308f1 0x61201ac627006a 0x36d450d8a250d1a 0x1bec3128b611696)) (q (w 0x21ca03cc03d0c4e 0x291c39d81e91972 0x133437680a9055a 0x36d450d891300b2) (w 0xf437d861f16c2 0x189c51284270526 0x1e44d3806d0c4a 0x12c455c40798c4e))) (q (q (w 0x2a433b86130476 0x2a601e84cd0a4e 0x269c07588071859 0x1a340ff8ab71162) (w 0x244c02c850f0152 0x2d8407887211436 0x187c277842708a6 0x28dc39486fb0c4a)) (q (w 0x16601e862700f2 0x1bec02c8b4b1449 0x378a02cc03d0c4e 0x37d451280a916c2) (w 0x88437d86250c3e 0x1e601e87290c4e 0x1314382844f0161 0x177451284c100be)))) (q (q (q (w 0xffc4d382fd0092 0xd6c37d851b0ac2 0x12406c8a1a8093 0x1e445788ab0faa) (w 0x18344898625007a 0x189c4ea822100b2 0x189c4ea81a5006a 0x43c01e8db5006a)) (q (w 0x126313803513aa 0x8fa02cc3750079 0x1b402fc9a10596 0xdd4351821b142e) (w 0x17c450b4079810a 0x17c054c32700da 0x43c03c8b7500b2 0x12401e861f0442))) (q (q (w 0xb8c1f6405f8c4a 0x1e614e822d08e2 0xc142c682e90bb9 0x8c403c832d1372) (w 0x88405489a1047e 0x37d450b4079807a 0xfc11f40a983e6 0xf6c4dc82fb0396)) (q (w 0x14343058695037e 0x1b450b842708a6 0x1e400880a91342 0x1ca40428221130e) (w 0x1b40c84011807a 0x164008403f92f6 0x17c02486250c3e 0x1643c18a1e8023)))))) (q (q (q (q (q (w 0x31fa008c10f0022 0x144c17c843705c2 0x6844e8807b0006 0x1bcc11082c7050a) (w 0x8fc15b823d010a 0x164078890280b3 0x1bcc6028ba7139e 0x109c0b14059810a)) (q (w 0x222c26b80a505c2 0x2764338825116ea 0x7045d3805906ee 0x16604286f3180a) (w 0x1642f780ab13a1 0x316202cc9cf007a 0x6ba02fc9cf0bde 0xaec00140798df6))) (q (q (w 0x10f422280a7174e 0xa1c16381f108c6 0xccc02f807908a6 0x1bec11081bb047a) (w 0x273c02c8b6100bf 0x189401a861f0022 0x46024803d0df6 0x2eec5d381a901bd)) (q (w 0x4fc3a58441180a 0x19f202cc6f1010a 0x44203ccba901b2 0x25ec2a481f907a2) (w 0x1bc406c813101ae 0x23f203dc4cf0a7a 0x2eec03c807b0782 0x1bc40428331180a)))) (q (q (q (w 0x353403cc53d0882 0x2624213869480f7 0x1ec193806d007e 0xfe29e80850df6) (w 0xfc1ce8c990e9d 0x195c29e81c50e52 0xfe042833116fa 0x4401f8ab300c9)) (q (w 0x187c01e86250092 0xd402c810f0442 0x189402480110442 0xc7413040358c3e) (w 0xf7a01fc6f103c6 0x26440fc8d6f03e6 0x17a41e8853d007e 0xf4401d80310882))) (q (q (w 0x37c29e86f1010a 0x149c11d4031899e 0x26ac0368a2904aa 0x329406f85e90062) (w 0x2142208b7d086a 0x4401a822109b6 0x4630f86250092 0xc6086813d047d)) (q (w 0xd627382b3059d 0xb040dc881b1a05 0xfe3bb803c8077 0xf451284b7134d) (w 0x1bec37f8701131a 0x114c34f40498012 0x1664a78a171342 0x244f0827913c9))))) (q (q (q (q (w 0x1ee004830e80cb 0x44a052c0af0b39 0x2e17782f30016 0x2c0eb8025004d) (w 0x1064005c09d0132 0xf5c1ec817103a2 0x2423680a50ec6 0x5c2012c87d05ea)) (q (w 0x54c01e83d90016 0x1d3c45087210a42 0xbd43d280090d86 0x74420c84151542) (w 0x1652005c3991042 0x9e00487291532 0x9c01e83630e41 0x8c0e487970996))) (q (q (w 0x24000800b0626 0x2e1cc8aa105ea 0x1b1418985e70e3d 0x9ac46f40238012) (w 0x94013409991b6 0x1d841eb800b0a82 0x228454680090ec6 0x1e944108897156a)) (q (w 0x2a8401182f50126 0x961cc874f1146 0x2bc2ce846d0015 0x54c43e803d004a) (w 0x2a8417a80930046 0xe643a788a31042 0x2a346b785190132 0x1ca4046400b8002)))) (q (q (q (w 0x398a005c2770016 0xf2011c00b00f6 0x8f40a986b5182e 0x25441358288804b) (w 0xf6429d8cca804f 0x1ca421c8cad004a 0x9c0a982a1007a 0x188401188a31162)) (q (w 0x8f438f861f0c4e 0x195c32f865d0cb2 0x9dc6b785190016 0x2e1cc8009081e) (w 0x46b7851900c9 0x2e0048d4d0016 0x9f40f586e30421 0x8f431b8e011776))) (q (q (w 0x1bc406f81990882 0x261c136823e8047 0x195c0c78c28804b 0x18c16b4027881e) (w 0x3bc4d0894f06ae 0x22c4410880700ea 0x15402885e30232 0xf3c37d89e111b6)) (q (w 0x1cd41c7818f0ea2 0x91a032c40f1372 0xa644c386b50d66 0x187c0e18c2f047a) (w 0x1c7c07782b9013e 0x2a8466a8413082a 0x178c08c88b11042 0xf3c37d89e111b6))))))) (q (q (q (q (q (q (w 0x63c3a8875f062a 0x103c4dc8735071e 0x1c7a03dc74b00ca 0x253c05a89a106b2) (w 0x26e437d89e111b6 0x171c032800b130e 0x19637d807b1436 0x261a03dcb8f143d)) (q (w 0x15450f801f1ace 0x15203dc07b1b6a 0x1ab411140939b6a 0x7b4062889316ea) (w 0x2664c380d5130e 0x1234320853b02d1 0x11e43a88763045e 0x1c843dd88a31162))) (q (q (w 0x27639486fb07aa 0x22c46d381cd01d9 0x3c27783570df6 0x3e46fa82a2814b) (w 0xae40c085711126 0x3c0508413082a 0x2684052882106ae 0x278430f8099013a)) (q (w 0x1ca43af8011129e 0x37d405140a580f6 0x2941e380fd0096 0x2684007835709de) (w 0x26403d89e1013a 0x187c3af8011129e 0x261a008c0550b36 0x42052c39906c2)))) (q (q (q (w 0x29e03d80a50506 0xa1c2698e3f0a0d 0x8cc0538a170e32 0xbec04880870b86) (w 0xdfc0f68315028a 0x1ec3a5875f0c72 0x21e4c386f3081e 0x1a8c390821b0209)) (q (w 0x24637d80850b9e 0x86439082b705b5 0x225c0c08ab5047e 0x1ca437d874f08a2) (w 0x1ad2053c07b014a 0x115c3a08245023e 0xaec59b85030206 0x1c8411e850f020a))) (q (q (w 0x18146cc8bed1126 0x29c32b8b750986 0x24411e82fb0b86 0x1bec04389a107aa) (w 0x7b418a80a50022 0x1d2c3af863906fe 0x261c379840f00f6 0x1ec0128064810f)) (q (w 0x1d7c04382068123 0x21e03d80a50022 0xc14009829b05b1 0x5fa053c23f0027) (w 0x38fc0cb812d046e 0x1ad4054c2d30e82 0x195c29d87610d0a 0x8f423c875103be))))) (q (q (q (q (w 0x206c0828ab514e6 0xb1420c84fd1032 0x253c31c87290df6 0x25c4f08087026a) (w 0x1ec05280110312 0xa840094097847e 0x8fc04b80290336 0x4341e383cf1372)) (q (w 0x2940088135129e 0x56a009c9a100f6 0x14ec24681190456 0x1d8c11787510c82) (w 0x206c55a8a5314e6 0x4c20a84511032 0x1bec4f088db0312 0x29400885e30e52))) (q (q (w 0x56a009c08700f6 0x8bc11587510a76 0x206c55a8a5314e6 0x196c33087291032) (w 0x2be11e8438812f 0x60c0a682b91542 0x18e437d84150826 0x440438135129e)) (q (w 0x236c4f0807b014a 0x206c04b80b28163 0x2944f088db0162 0x2a2058c08700f6) (w 0x8fc34286b500fe 0x14ec0828761047a 0x1d443908657043a 0x296455a889d08f2)))) (q (q (q (w 0x26e40b0822b0fe6 0xf1c1e783d902e2 0x18e439486fb0162 0x440438135129e) (w 0x236c4f0807b014a 0x4341e380a68153 0xa840cd802900ca 0x2744d080130152)) (q (w 0x440438135129e 0x29e4f0807b014a 0x208420a81cf0825 0x29cc3a881191162) (w 0x2c639486fb14a6 0x105420981830385 0x2a405380b11036 0x178c04e89a10026))) (q (q (w 0x2940088087026a 0x4e46d89e100f6 0x66c16e8bef0599 0xaf411f865700ca) (w 0x29cc20984790572 0x1a1c45888a91042 0x6f428c89a100b2 0x1ca437d83d70e42)) (q (w 0x440438135129e 0x4a02cc07b014a 0x29400886fb1a9a 0x2ed2008c05900f6) (w 0x175c28189a10b1e 0x118c016889309aa 0x109c04084530362 0x1c8411e850f020a)))))) (q (q (q (q (q (w 0x225c30f8de3156a 0x1bec6bb871f16aa 0x440288a1b062a 0x103c03d874b0ebe) (w 0x24401389b88027 0x1440058013004a 0x4603d80111436 0x2a34392825d1bc5)) (q (w 0x353438089a11436 0xf40a98521130e 0x4e50d800b0022 0xf40098777143d) (w 0x13431640138022 0x103c1648153130e 0x963808011007a 0x84c01b82a70491))) (q (q (w 0xfa401289a106ae 0x96008803d00c6 0x2432013c2c9130d 0x9a012c013004a) (w 0x92a013c62109a2 0xb638880950b5a 0x4c48680270049 0x13444c340259436)) (q (w 0x378c009890d01a2 0x2432009c23f004a 0x146428b804b0146 0x6ec08d402589de) (w 0x4401e890d0896 0x941ab82ae804f 0x4401e8027001e 0x9e008808c804b)))) (q (q (q (w 0x261a01bcc0b1435 0x1b9404d834f1ade 0x1bfc01b84110426 0x4c0128011007a) (w 0x24343bb811a804b 0x4401e8025001e 0x4401f40258026 0x143c6fe8370806f)) (q (w 0x10cc390804d00c6 0x1c0420781d5023a 0x286c50f865f0736 0xf401b811b121a) (w 0x944d080130022 0xab414b821a804b 0x944c381531bfa 0x23c01b811b121a))) (q (q (w 0x4c008803d088e 0x54a012ca1b151a 0xf1c4c389a104c6 0x2dc01d8067165a) (w 0x378c01b8a1f0736 0x4401e8025129e 0xf2009c0131436 0x13bc6314025811e)) (q (w 0xde0098011007a 0xf401b8dfd02a5 0xe9c11f40378022 0x12e69180368077) (w 0x253a028c29b047d 0x77455f40598096 0x1741ab87130416 0x2fa411f405d8f16))))) (q (q (q (q (w 0x4401e801300ba 0xbf40c9898680bb 0x3e013800f00ba 0x9c22587ff006d) (w 0x19606d823e80bb 0x3e02c800f00b9 0xb4c17386a70059 0x2fcc02185c2805b)) (q (w 0x253c0f785428087 0x8fc00980c30096 0x261c0138277121a 0x10c02d824e80b3) (w 0x24a41be83c701d6 0x345c00240438e22 0x20045358a731032 0x20c402b8892800b))) (q (q (w 0x18e402181ff048a 0x16c132801c8087 0x90c02b81211126 0x26840218367048a) (w 0xb438886390e86 0x253c31c82fa805b 0xb2021c0130096 0x30c0028043158a)) (q (w 0x9cc6fe890d00e6 0x4401e89e111b6 0x357c01380370dfa 0x287c025894f081e) (w 0x7c02c800f1342 0xb60098987047e 0xa6c0ae83211125 0xb401482a10516)))) (q (q (q (w 0xf4025894f00b2 0x4611f80130022 0x9344a7835d05d5 0x3c4d080371a46) (w 0xec01380110026 0x26448640118022 0x4c5968d4d0c3e 0xdc2f0894f0dfa)) (q (w 0xc4400789a1004e 0x228c1378b5c8027 0x80c256807506d6 0x81439783c905ee) (w 0x7c50f80b5000a 0xbdc0098987173a 0x268400889b90bc2 0xdc37e8027001e))) (q (q (w 0x1620788db13c2 0x2400c400f96c2 0x3e002851b001e 0x3312008cbe31311) (w 0x32c44840138df6 0xa2c1cc836d01ba 0x8fc1cb840f05a2 0x103c168828b11a2)) (q (w 0x7c11f8399072e 0xb600781ba804f 0xde154833f047d 0x26fa01dc26b1451) (w 0x59c01b4043815a 0x30ba01bc001000a 0x187c11e84391542 0x9c00483cf0e3e)))))))) (q (q (q (q (q (q (q (w 0x25541508043007a 0x1401b8a37026a 0x36d401e823f0002 0x36d401e4037807a) (w 0x1464310803a8087 0x1400484fd0e3e 0x10c0dd800b0002 0x35340a9803d006e)) (q (w 0x8dc28340378012 0x20da01dc719020e 0x239c20c818902e2 0x195c3a084fe8087) (w 0x32b4394803b0a76 0x8f426681df1746 0x289401e8db112aa 0x14641b1861f0066))) (q (q (w 0x29cc019c7210e3e 0x2440c881b156a 0xdc0008005004e 0xee0dd8a3713da) (w 0x296455a889d0065 0xec021822b0fe6 0x400280270012 0x28dc4f688e7006e)) (q (w 0x25c5d140338376 0x29cc3908363007a 0x240198d031036 0x27b44738037004e) (w 0xf2019c1bb146e 0x1c7c1b1861f015e 0x24410803b8e42 0xae40dd8a37004e)))) (q (q (q (w 0x2a8401d40438066 0x10c20a8183029a 0x27b447380270012 0xb1415c81bb146e) (w 0xee01b8033057a 0x195c3b08685026d 0x77c5d18cad0a76 0x1fcc52c8ab5113a)) (q (w 0x1ca42cd822b0c3e 0x4013800902e2 0x6ec51b89ed11ce 0xdc01982c50572) (w 0x2456288370076 0x28a2019c0091a9a 0x6ec6b78519025e 0x14019800b04ee))) (q (q (w 0x1484011400b8002 0x2e0058001000a 0x1c82019c0cb047d 0x273a005c0090016) (w 0x1c40024037800a 0x10e0db82088077 0x1a92025c2170009 0xf4418d405785fa)) (q (w 0x16e31c80a080b3 0x1a02ec30b0681 0xd3c1b44007804e 0x1c6022807680cf) (w 0x852039c70d01e5 0xf845ca407586de 0x1ee3a1803c80ef 0xf2040c7130079))))) (q (q (q (q (w 0x100c01e408787e2 0xf6200803c811f 0x1d22048c75f0585 0x1d7c18a40978ebe) (w 0x26e096823e8133 0x8fa04ec133047d 0x1bc11f40a18afe 0x296064823e80df)) (q (w 0x8fa053c0c3047d 0x53c11f40a98346 0x2be067823e815b 0x8fa058c143047d) (w 0x65411f406980d2 0x2de0ab823e8167 0x2fe312805f0119 0x30e05780a71115))) (q (q (w 0x1424048c17b0121 0x17404e8384818b 0x1342028c05104b6 0xc440228039017e) (w 0x17a02ec00917b6 0x1c7c31389d50046 0xc44046805d0d52 0x17600f81390012)) (q (w 0x12ea02fc069016d 0x4aa04ec35305ca 0x252048c37b0122 0x84c12140b794f6) (w 0x400240bf87d2 0x6c215845c800b 0x1994206827d003a 0x274431085ee8037)))) (q (q (q (w 0x6c02582ff174e 0xdc289861f047a 0xc7c24d810f0a1e 0x6e046859b09fa) (w 0x6a02ec05d1289 0x1464514401b8692 0x32606c826b122e 0x9cc5148117122d)) (q (w 0x1bec39080c900da 0x36d472981008197 0x32c06489ab1b4e 0x189c4ac86fb0e42) (w 0x32651b804b0c42 0x166a065c1db1c59 0x36402540c98192 0x24611d8090819f))) (q (q (w 0x3240dd80cf0125 0x24c633804a8193 0x1c4d540938376 0xc35681810e1e) (w 0x2c48b858f09e6 0x892003c01b0a1e 0x31845478b97013e 0x2a842ff84af0826)) (q (w 0x1cd41e780271042 0x3204189401b85e2 0x1b2435a85e70572 0x1d8c27880070d0a) (w 0x8f400d88b10026 0x18c0268a290a2e 0x171c30f862112b2 0x1cd417884fd0e3e)))))) (q (q (q (q (q (w 0x23bc37d840f079e 0x26440058917004e 0xc141e887148027 0x1fc3a089ab07f2) (w 0x13cc00386b518aa 0x1bec3b187650d0a 0x26aa00dc00b122e 0x71438782450952)) (q (w 0x1b0c54783130542 0x206c5358a530036 0x2c48b80271032 0x20c5cc87668037) (w 0x1cc197807709e6 0x52440040778df6 0xbbc013873100ee 0x1a1400386b480ef))) (q (q (w 0x26ac03b87630eca 0x104c15c809f0e1e 0x64c11e801b082a 0x9c47786fb0e42) (w 0x18c30f80131386 0x2c48b804d1452 0x189c4ac8621081e 0xc143e540079322)) (q (w 0x6e1e383d51356 0x1cc494811504b1 0x27c38789ab05de 0x201c20a84130572) (w 0x1c45888211542 0x18c0268a290036 0x103c313862112b2 0x2c48b802711de)))) (q (q (q (w 0x1c7c00989c31322 0x1bec0648093146e 0x4e0948386800f 0x2c00dc2690031) (w 0xc0c180801480e7 0x103c000803700e6 0xd2c0744015821a 0x1a44f340779ace)) (q (w 0x1de207807680d3 0x7d413d8bad02f1 0xc94066820b0196 0x79437a82fd069e) (w 0xf601e834280ff 0x9fa041c0770339 0x275404180939b6a 0x3640ac408380ee))) (q (q (w 0x275404189130092 0x1dc4ea810f00ee 0x14618580508093 0x1de326864b0501) (w 0x67420782ff106d 0x674005891318ce 0x2632041c049131a 0x286c0418049074a)) (q (w 0x319c13b8912813f 0x1244c6809f0106 0x20e633800e8093 0x25204fc1ab0e3d) (w 0x190c47f408f811e 0x1bfc38082668193 0x204107803c8197 0x3361ff88fe807b))))) (q (q (q (q (w 0x62067c0b51201 0x1ec3ac40d1824e 0x3c0d4407b873e 0x36e650803681ab) (w 0x36c06ecbbf1281 0x36e024808d006e 0x12206fc1a90119 0x3a601b808d1942)) (q (w 0x1bf437f85c112a1 0xbf40ba86d116c2 0x5ba069c35101a6 0x254430f8e81006a) (w 0x1bf437f8b2718ee 0x3c1a8808b16c2 0xdc04680e911f2 0xda01ac0db01be))) (q (q (w 0x232045c08d01ba 0x50422840db801e 0xe6c5b086b70dfe 0x22c06d80d30cbe) (w 0x3a44a2895911f2 0x12401b80350302 0x6cc38f4035811a 0x1a34253408b8c4e)) (q (w 0x1243138d230e3e 0x34c05e88fc81a7 0x22e01a80490116 0x22e04580d90069) (w 0x27a05ec0490192 0x12405e808b0c4e 0x23e463380348117 0x35d402440358116)))) (q (q (q (w 0x24fa045c035011a 0xa2404fc00b0696 0xd601a808b128a 0xd2045c0250435) (w 0x31dc01b4035807e 0x3261d2897e817b 0x1884026c04d13a1 0x884065871f1b4e)) (q (w 0x240c164897f1206 0x35541ac8c7e8197 0xd413b897f0a42 0x124065808d0092) (w 0x592065c035011a 0x332069c2c9165a 0xd6428d800f0592 0x2f60078037017a))) (q (q (w 0x134423784d101a5 0x2d40a340cd817a 0x2d645989050442 0x84c069c61103a5) (w 0x9400480b511fe 0x23fa05acc670c42 0x88403f80e1019e 0x23f203fc8b3120a)) (q (w 0x187c633807f016a 0x12405e80cd0c42 0x1fe0658035011a 0x32c04682c9001d) (w 0x2d601a807f122e 0x2a3448b81171c31 0x234024807f016a 0x148400c407f806a))))))) (q (q (q (q (q (q (w 0xd2c00c40b58016 0xdc046800b0a42 0xfc065807f0002 0x1fe10f897e8033) (w 0x359c03f8c67006d 0x84c0bc80b680ff 0xbf41a7803d06ca 0x25fc1ff89970102)) (q (w 0x1fc481852104ee 0x1fe01a808d0092 0x23403f8d670105 0x157414f81868107) (w 0x9d440e889d0ac6 0xbbc48288b314b2 0x226044800b02ee 0x2d410981ab01a5))) (q (q (w 0x2c4bd40b5804a 0x2a3405a40b791fe 0xda044c089016e 0x1c045b080b58696) (w 0x15c030808e816f 0xf4310805780ce 0xbf41a781ab0e3a 0x112c1a280010102)) (q (w 0x22405b834b006e 0x2a34040805680c3 0x9cc4d58d63007a 0x245c00580151322) (w 0x12403f808300c2 0x6401a8221011a 0x5e43d34015807e 0x5200cc20b060e)))) (q (q (q (w 0x2a34024401584fe 0x294032847e806b 0x253c02989a0807b 0x146c633898680af) (w 0x19e53f814680c3 0x1fe06380d71111 0x2066b3834b1219 0x2562041c09b05a9)) (q (w 0x132044c0530f06 0x18ac0fe404d80da 0xfa427a80630032 0x265c00cc35707a2) (w 0x540038945009a 0x23e1208014809b 0xe340478c67143d 0x1c02680890f06))) (q (q (w 0xca2026c035002a 0x54003804d0376 0x2266da8226809b 0x1e0c09d408f802a) (w 0x1360268015011e 0x6ec00a80070651 0x52026c04d011f 0x13404dc049130a)) (q (w 0x1241ce8e86809b 0x25fa026c04d002a 0x5400389910f06 0x18439040b7809a) (w 0x18602680150df6 0x23f405ecdb50029 0x8a2030c04d00c2 0x18843068019021e))))) (q (q (q (q (w 0x1d2c00a859b0092 0x5405b804d061a 0x1366b3801980c2 0x62030c3750029) (w 0x18404040b5816a 0x89a00cc0bd0032 0x640878015009a 0x1346668014809b)) (q (w 0x6600c810f016a 0x2e2026c0c50a05 0x1ac5a28893033e 0x8b431e80630a5e) (w 0x285c01b835f0032 0xdc4a7805700da 0xa0c4e8405780c2 0x2d601a826a80d7))) (q (q (w 0x89a035c06b0029 0x2d4035834b00e6 0x1ae00a810f044e 0x2a3419e80c70855) (w 0x18f403183710886 0x124150806b03ce 0x27c4a2406b8032 0x319c03588f9021e)) (q (w 0x1ac4c2804880d7 0x3334113406b802a 0x1ac02589450592 0x1ce00a810f0032) (w 0xe0404fccb3044d 0x1bec00c8ad101ce 0x12c087897f128a 0x54047807300d6)))) (q (q (q (w 0x12600a8049130a 0x1ac025c10f006d 0x18603080498092 0x223a035c0a10419) (w 0x122019c33b0066 0x15e04d8c6700ae 0x51c033818b1091 0x243448b88ff11fa)) (q (w 0x64030808100ae 0x15e3c18049002a 0x8b420f806907d9 0x184486819f06aa) (w 0x19e02b80190672 0x223c1a380c100bd 0x1ac32483ed083a 0xfa404e802b03b2))) (q (q (w 0x84c02380bf00b2 0x26c47c82b106a6 0x6419c806718ce 0x6601a805707a2) (w 0x5400c8db50091 0xfb407b80948033 0xae1e880b30152 0x546338db51209)) (q (w 0x6403089e10092 0x5404c80488033 0xd2c4bf40358032 0xd43a58007003e) (w 0x18400c8037002a 0x9a427e827e800f 0x103c139838c802b 0x640b680068033)))))) (q (q (q (q (q (w 0x6c4bf4015802a 0x1a00ac0150696 0x319c47e40198662 0x9fa00ac34b002a) (w 0x11403c401b861a 0x1c0868017064e 0x25fa00bc0150036 0xdbc4c4401b81a2)) (q (w 0x8c00384fd0a2e 0x171403f4035800e 0xd40038045004a 0x5600a80170036) (w 0x1a00bc6f1000d 0x1bcc003401b8882 0xa60148006806b 0x1a022c247000d))) (q (q (w 0x18dc00340478ce6 0x15e0fb80068093 0x1a02cc85d000d 0x1094003405f95c2) (w 0x19e654800680c3 0x1a034c2bf000d 0x14f400340738a1a 0x1fe2e7800680f3)) (q (w 0x1a040c085000d 0xbb400340858ae2 0x1d603a8006811f 0x1a038c071000d) (w 0x8d4003409981c6 0xe601c80068137 0x1a04ec17d000d 0x784003405b80b6)))) (q (q (q (w 0x2a60cd80068143 0x1a059c0f5000d 0x8c00340b586de 0x1e00980068047) (w 0xe2009c34b0029 0x296444e8ba30cae 0x7141ce82a50626 0x5600c801300f2)) (q (w 0x6600a813b021d 0x14a401cc09100c1 0x26ac087806d1452 0x1e200ac019002a) (w 0x54113800b0176 0x56633800b8026 0x1c84287804f1491 0x23200cc0130012))) (q (q (w 0x89a00ac019002a 0x6ec0058db50f06 0xfc00a400b8016 0xe4524400b8016) (w 0x5601184fd0a1e 0x292200cc0250131 0x234004872108a6 0x20401283ad031a)) (q (w 0x4c00a800b07a2 0x1a5403f400998ce 0x109c04083ad08a6 0x2437d82008017) (w 0x1de403480948027 0x1cc28582b501fe 0x14bc1d6828108a6 0xdd40aa40158102))))) (q (q (q (q (w 0x942698014804b 0x13200ac0130012 0x14bc229800b0da2 0x540098427000e) (w 0x1dc02385c28017 0x245b0871f0c3e 0x9400a800b0df6 0x2d8401b400b8012)) (q (w 0x268a00ac6fb0012 0x2c13f402597c6 0xfe00782568073 0xe40048bbf006d) (w 0x2040458024808f 0xe401b800b008e 0x96087800b8012 0x28c150825f0489))) (q (q (w 0x2a40148063047a 0x25fc114800100aa 0xe6004803707d2 0x2401b810b044d) (w 0x9e013803a808f 0x9c023800703f5 0x2400580250072 0xea003c00b011a)) (q (w 0x8e44bf40399682 0x1d40558988808f 0x11e0048037008e 0x11c026c02700b9) (w 0x1c004800b004a 0x1c005808c800f 0x359c3e88226800f 0x11e004804a804b)))) (q (q (q (w 0x1c023810f0049 0xe6c01d40258016 0x11c1d68044808f 0x2040128021132e) (w 0xcd2010c0070012 0x24010810f1ace 0x2c04680070016 0x43a003c00b0376)) (q (w 0x27c01b400b8026 0x2437d800b0027 0x6a2010c27f0017 0x2c003800f0032) (w 0x2c04680090042 0x39442284e28017 0xf4404080b51312 0x261c2b08729075a))) (q (q (w 0x43c00580070012 0x2d40048dfc8033 0x31cc4854021800e 0x2401880b5001a) (w 0x842b0851b00a6 0x64005819f000e 0xdd450f400d821e 0x9fc006810f0012)) (q (w 0x540388010801b 0x23a008c009006e 0x134008401580c6 0x2c00a800d0012) (w 0x3540464011800e 0x2c00a8009001a 0xe0a005c011000e 0x20b420f82df0106))))))))) (q (q (q (q (q (w 0x11f4399809707ce 0x17c0528065007a 0xd3425080590056 0x3617e803507a2) (w 0x84c1a780731899 0x4a008c2fd07a2 0x2c0038009001a 0x360058d670df6)) (q (w 0x19c091807b005d 0x29401e81ad0086 0x94c02f841f00ae 0xd34250802b010e) (w 0x2d82009c0350012 0xdc0d480010356 0x4400680130012 0x3404680070016))) (q (q (w 0x1e0c000c00b1ace 0x25fc00f8000800f 0x24000802d000e 0x6140028318800f) (w 0x359c0dd80090002 0xca000c0070002 0x2002c09d0126 0x148401940078ffe)) (q (w 0x2c419b8dca8013 0x33e404d890100d6 0x14840938a490012 0x6c00b80070a1e) (w 0x256437e83dc8013 0x40028009122e 0x112c3ff40058696 0x2002c001000a)))) (q (q (q (w 0x2d141d740099b82 0xd7c03182e5010a 0x348c6f880490166 0x43c00280090002) (w 0x2604480058f06 0x8a005c521000d 0x1c0c39040098012 0x2401b82270a3e)) (q (w 0xca004c001000a 0x2c03e800b013a 0x2e01180010dfa 0x2c003844b0119) (w 0x2663380078012 0xda005ca710001 0x322006c009000a 0x340028009001e))) (q (q (w 0x4e01f81ba8023 0x564bf80411289 0x7200bc0af000d 0x1d1c3a2829500de) (w 0xec12d80510712 0x6600480a10072 0x23200dc0270119 0x16c061401d8076)) (q (w 0xa3c0568290803f 0x2a4150812506ce 0x8600380010052 0x13743b086091531) (w 0x2c27e8cad0b1e 0xa1404680030e52 0x2ad444e8381047a 0xc2453087f314b2))))) (q (q (q (w 0xccc37e83230042 0x265c177801113b2 0x1c006800112fe 0x52001c009000a) (w 0x7c0018001000a 0x146fb8005000e 0x6444440018002 0x4007808d002e)) (q (w 0x3c00d80090052 0x72001c0090002 0x3c00183170012 0x1400980090002) (w 0x29c00340018012 0x359c00340018002 0x2 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h74 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,Z4117,Z922,Z922⟩,Z1597,Z2591⟩,⟨⟨(R u7 Z316 7),Z3824,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1108,(R u101 Z1901 101),Z2799⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,(R u121 Z1270 121),Z2216,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z758,Z4021,Z758,Z758⟩,Z1496,Z2374,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z4139,Z970,Z970⟩,Z1659,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z580,(R Z3963 u14 14),Z580,Z580⟩,(R u74 Z1331 74),(R u60 Z2242 60),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z797,Z4041,Z797,Z797⟩,Z1528,Z2411,Z3336⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,(R u100 Z1752 100),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z3902,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1193,(R u120 (R u100 Z2056 100) 120),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z684 74),Z3982,(R u74 Z684 74),(R u74 Z684 74)⟩,Z1388,(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z856 65),Z4060,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1548,(R Z2458 u64 64),Z3432⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3759,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1060,(R u100 Z1868 100),Z2773⟩,⟨⟨(R u74 Z486 74),Z3924,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u120 Z1224 120),(R Z2138 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z714 7),Z4001,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1443 u124 124),Z2341,(R Z3232 u64 64)⟩,⟨⟨Z897,Z4085,Z897,Z897⟩,Z1571,(R u121 Z2532 121),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,Z4121,Z944,Z944⟩,Z1603,Z2595⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1114,(R u37 Z1910 37),(R Z2829 u56 56)⟩,⟨⟨Z540,Z3949,Z540,Z540⟩,(R u121 Z1277 121),Z2220,(R u57 Z3013 57)⟩,⟨⟨Z775,Z4026,Z775,Z775⟩,Z1500,Z2378,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z980,Z4145,Z980,Z980⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1988 71) 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z599,(R Z3967 u14 14),Z599,Z599⟩,Z1358,Z2253,(R u57 Z3106 57)⟩,⟨⟨Z802,Z4045,Z802,Z802⟩,Z1533,Z2420,Z3351⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,Z1021,Z1757,Z2722⟩,⟨⟨(R u74 Z472 74),Z3906,(R u74 Z472 74),(R u74 Z472 74)⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z688,Z3986,Z688,Z688⟩,Z1392,(R u101 Z2310 101),Z3155⟩,⟨⟨Z873,Z4066,Z873,Z873⟩,Z1554,Z2465,Z3439⟩⟩,⟨⟨⟨Z287,Z3776,Z287,Z287⟩,(R Z1073 u69 69),(R u37 Z1879 37),(R u120 Z2783 120)⟩,⟨⟨(R u74 Z491 74),Z3928,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u120 Z1228 120),(R u74 Z2159 74),(R u121 Z2945 121)⟩,⟨⟨(R u7 Z723 7),Z4006,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1455,Z2356,(R Z3236 u64 64)⟩,⟨⟨Z903,Z4089,Z903,Z903⟩,Z1581,Z2553,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4129,Z950,Z950⟩,Z1614,Z2639⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1125,(R u101 Z1932 101),(R u120 Z2834 120)⟩,⟨⟨Z555,Z3953,Z555,Z555⟩,Z1288,Z2224,(R u121 Z3037 121)⟩,⟨⟨(R Z780 u14 14),Z4032,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1505,Z2385,Z3321⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3661,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z992 u28 28),Z4151,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,(R u71 Z1169 71),(R (R Z2034 u36 36) u56 56),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z631,(R Z3972 u14 14),Z631,Z631⟩,(R Z1365 u28 28),(R u100 Z2260 100),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z827 1),Z4051,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1537,Z2432,Z3386⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3719,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1032,(R Z1787 u36 36),(R u101 Z2740 101)⟩,⟨⟨(R u74 Z478 74),Z3912,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1213,(R u121 Z2100 121),(R u121 Z2933 121)⟩,⟨⟨(R u74 Z696 74),Z3991,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1423,(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z879,Z4071,Z879,Z879⟩,Z1558,Z2483,Z3472⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3793,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1080,(R u101 Z1889 101),(R u120 Z2790 120)⟩,⟨⟨Z503,Z3936,Z503,Z503⟩,(R u57 Z1242 57),Z2171,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z740 71),Z4010,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1472,Z2365,(R u128 Z3247 128)⟩,⟨⟨Z907,Z4093,Z907,Z907⟩,Z1586,(R Z2565 u58 58),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z4133,Z961,Z961⟩,(R (R Z1632 u28 28) u64 64),Z2644⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1129,(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨⟨(R Z571 u28 28),Z3959,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1313 u10 10) u58 58),(R u60 Z2233 60),(R u121 Z3041 121)⟩,⟨⟨Z790,Z4036,Z790,Z790⟩,Z1513,Z2401,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4157,Z1000,Z1000⟩,(R Z1736 u36 36),(R u120 Z2686 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3898 u14 14),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1182,Z2052,(R u57 Z2920 57)⟩,⟨⟨(R Z651 u69 69),(R Z3978 u14 14),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1378,Z2276,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z845 65),Z4056,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1543,Z2442,Z3422⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3750,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1051,(R u100 Z1855 100),Z2758⟩,⟨⟨(R u74 Z482 74),Z3920,(R u74 Z482 74),(R u74 Z482 74)⟩,Z1220,Z2112,(R u121 Z2937 121)⟩,⟨⟨Z705,Z3997,Z705,Z705⟩,Z1431,Z2329,(R u128 Z3187 128)⟩,⟨⟨Z891,Z4077,Z891,Z891⟩,Z1563,(R u121 Z2519 121),Z3505⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3818,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1103,(R u101 Z1895 101),(R u120 Z2794 120)⟩,⟨⟨Z522,Z3940,Z522,Z522⟩,(R u57 Z1250 57),Z2196,Z2999⟩,⟨⟨(R u71 Z748 71),Z4016,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1490,Z2370,(R u128 Z3293 128)⟩,⟨⟨Z911,Z4102,Z911,Z911⟩,Z1591,Z2586,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4118,Z926,Z926⟩,Z1598,Z2592⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3825,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,(R u121 Z1271 121),Z2217,(R u57 Z3010 57)⟩,⟨⟨Z764,Z4023,Z764,Z764⟩,Z1497,Z2375,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z4140,Z971,Z971⟩,(R u37 (R u1 Z1666 1) 37),Z2651⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u74 Z583 74),(R Z3964 u14 14),(R u74 Z583 74),(R u74 Z583 74)⟩,(R u74 Z1334 74),(R Z2245 u36 36),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z798,Z4042,Z798,Z798⟩,Z1529,Z2412,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3706,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1018,(R u100 Z1753 100),(R u37 Z2706 37)⟩,⟨⟨(R u74 Z467 74),Z3903,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1194,Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u74 Z685 74),Z3983,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1389,(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨Z859,Z4063,Z859,Z859⟩,Z1550,(R Z2460 u64 64),Z3433⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3760,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1064,(R u100 Z1869 100),(R Z2776 u56 56)⟩,⟨⟨(R u74 Z487 74),Z3925,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1225,(R (R Z2140 u10 10) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z716 7),Z4002,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1445 u124 124),Z2343,(R Z3233 u64 64)⟩,⟨⟨Z899,Z4086,Z899,Z899⟩,Z1572,Z2541,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4122,Z945,Z945⟩,Z1604,Z2601⟩,⟨⟨(R u71 Z322 71),Z3837,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1121,(R u37 Z1911 37),(R Z2830 u56 56)⟩,⟨⟨Z541,Z3950,Z541,Z541⟩,(R u121 Z1279 121),Z2221,(R u57 Z3014 57)⟩,⟨⟨Z776,Z4027,Z776,Z776⟩,Z1501,Z2380,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z4146,Z986,Z986⟩,(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z367 71),Z3883,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z3969 u14 14),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1362 u28 28),(R u100 Z2254 100),(R u57 Z3110 57)⟩,⟨⟨Z803,Z4048,Z803,Z803⟩,Z1534,Z2424,Z3382⟩⟩,⟨⟨⟨Z155,Z3713,Z155,Z155⟩,Z1022,Z1758,(R u101 Z2729 101)⟩,⟨⟨(R u74 Z473 74),Z3907,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1209,Z2086,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z689 74),Z3988,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1393,(R u101 Z2311 101),Z3158⟩,⟨⟨Z875,Z4068,Z875,Z875⟩,Z1555,(R u128 Z2469 128),Z3443⟩⟩,⟨⟨⟨Z288,Z3780,Z288,Z288⟩,(R Z1075 u69 69),(R u37 Z1880 37),Z2784⟩,⟨⟨Z493,Z3929,Z493,Z493⟩,Z1229,Z2160,(R u121 Z2977 121)⟩,⟨⟨(R u7 Z725 7),Z4007,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1469,Z2359,(R u128 Z3240 128)⟩,⟨⟨Z904,Z4090,Z904,Z904⟩,Z1582,Z2554,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z4130,Z952,Z952⟩,(R (R Z1628 u28 28) u64 64),Z2641⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1126,(R u101 Z1933 101),(R u120 Z2836 120)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3954,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2226 60),(R u121 Z3038 121)⟩,⟨⟨Z785,Z4033,Z785,Z785⟩,Z1507,Z2388,Z3322⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3663,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z994 u28 28),Z4152,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1712,(R u120 Z2680 120)⟩,⟨⟨Z387,Z3895,Z387,Z387⟩,(R u71 Z1172 71),(R u120 (R u100 Z2049 100) 120),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z635,(R Z3973 u14 14),Z635,Z635⟩,(R Z1366 u28 28),Z2262,(R u57 Z3117 57)⟩,⟨⟨Z833,Z4052,Z833,Z833⟩,Z1538,Z2434,Z3388⟩⟩,⟨⟨⟨Z179,Z3722,Z179,Z179⟩,Z1041,(R u100 Z1799 100),(R u101 Z2742 101)⟩,⟨⟨(R u74 Z479 74),Z3913,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u121 Z2934 121)⟩,⟨⟨(R u74 Z697 74),Z3992,(R u74 Z697 74),(R u74 Z697 74)⟩,Z1425,(R u101 Z2320 101),(R Z3183 u58 58)⟩,⟨⟨Z881,Z4072,Z881,Z881⟩,Z1559,Z2488,Z3473⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3795,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1088,(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,(R u57 Z1244 57),Z2177,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z742 71),Z4011,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1475,Z2366,Z3251⟩,⟨⟨Z908,Z4094,Z908,Z908⟩,Z1588,(R Z2566 u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z4134,Z964,Z964⟩,(R u128 Z1641 128),Z2645⟩,⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R u101 Z1939 101),Z2843⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z3960 u14 14),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u60 Z2235 60),(R u60 Z3060 60)⟩,⟨⟨Z791,Z4037,Z791,Z791⟩,Z1515,Z2404,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4160,Z1001,Z1001⟩,(R u100 Z1749 100),(R u100 Z2689 100)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3899,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1183,(R u120 Z2053 120),(R u57 Z2921 57)⟩,⟨⟨(R u74 Z679 74),(R Z3979 u14 14),(R u74 Z679 74),(R u74 Z679 74)⟩,Z1381,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z847 65),Z4057,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1545,Z2448,Z3424⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3752,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1054,(R u100 Z1859 100),Z2762⟩,⟨⟨(R u74 Z483 74),Z3921,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u120 Z1221 120),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z707 7),Z3998,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1432,Z2330,(R u128 Z3199 128)⟩,⟨⟨Z892,Z4078,Z892,Z892⟩,Z1566,(R u121 Z2523 121),Z3506⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3820,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1104,(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨Z523,Z3941,Z523,Z523⟩,(R u57 Z1251 57),Z2211,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z749 71),Z4017,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1493,Z2371,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z914,Z4114,Z914,Z914⟩,Z1592,Z2588,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4119,Z932,Z932⟩,Z1601,Z2593⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1112,Z1905,Z2806⟩,⟨⟨Z535,Z3946,Z535,Z535⟩,(R u121 Z1274 121),Z2218,(R u57 Z3011 57)⟩,⟨⟨Z765,Z4024,Z765,Z765⟩,Z1498,Z2376,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z4141,Z974,Z974⟩,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z361 71),Z3880,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1973 7) 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u74 Z586 74),(R Z3965 u14 14),(R u74 Z586 74),(R u74 Z586 74)⟩,Z1336,Z2250,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z799,Z4043,Z799,Z799⟩,Z1531,Z2414,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,(R u100 Z1754 100),(R u37 Z2710 37)⟩,⟨⟨(R u74 Z469 74),Z3904,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1196,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z686,Z3984,Z686,Z686⟩,Z1390,(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨Z864,Z4064,Z864,Z864⟩,Z1552,(R Z2461 u64 64),Z3434⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,Z1067,(R u100 Z1870 100),(R u120 Z2780 120)⟩,⟨⟨(R u74 Z488 74),Z3926,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u120 Z1226 120),(R (R Z2141 u10 10) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z719 7),Z4003,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1446 u124 124),Z2346,(R Z3234 u64 64)⟩,⟨⟨Z901,Z4087,Z901,Z901⟩,Z1579,Z2542,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z947,Z4123,Z947,Z947⟩,Z1605,Z2618⟩,⟨⟨(R u71 Z327 71),Z3841,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1123,(R u37 Z1913 37),(R Z2831 u56 56)⟩,⟨⟨Z546,Z3951,Z546,Z546⟩,(R u121 Z1280 121),Z2222,(R u57 Z3015 57)⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1502,Z2381,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4147,Z989,Z989⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z368 71),Z3884,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z628,(R Z3970 u14 14),Z628,Z628⟩,(R Z1363 u28 28),Z2256,(R u57 Z3111 57)⟩,⟨⟨Z809,Z4049,Z809,Z809⟩,Z1535,Z2427,Z3384⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,Z1023,Z1763,(R u101 Z2732 101)⟩,⟨⟨(R u74 Z476 74),Z3908,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1210,(R u121 Z2093 121),(R u121 Z2931 121)⟩,⟨⟨(R u74 Z691 74),Z3989,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1421,(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z877,Z4069,Z877,Z877⟩,Z1556,(R u128 Z2471 128),Z3449⟩⟩,⟨⟨⟨Z290,Z3784,Z290,Z290⟩,Z1076,(R u37 Z1885 37),Z2786⟩,⟨⟨Z494,Z3930,Z494,Z494⟩,Z1235,Z2164,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z736 71),Z4008,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1470,Z2361,(R u128 Z3245 128)⟩,⟨⟨Z905,Z4091,Z905,Z905⟩,Z1584,Z2557,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4131,Z956,Z956⟩,(R (R Z1629 u28 28) u64 64),Z2642⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3868,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,(R u101 Z1934 101),(R u120 Z2837 120)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z3955,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2227,(R u121 Z3039 121)⟩,⟨⟨Z787,Z4034,Z787,Z787⟩,Z1509,Z2392,Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,Z4153,Z997,Z997⟩,Z1732,(R u100 Z2683 100)⟩,⟨⟨(R u1 Z398 1),Z3896,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1174 71),(R u100 Z2050 100),(R u120 Z2908 120)⟩,⟨⟨Z644,(R Z3974 u14 14),Z644,Z644⟩,Z1369,(R u100 Z2264 100),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z840 65),Z4054,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1540,Z2435,Z3390⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3725,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1046 u5 5),Z1817,Z2748⟩,⟨⟨(R u74 Z480 74),Z3914,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 Z1217 120),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨Z698,Z3993,Z698,Z698⟩,Z1426,(R u101 Z2322 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,Z1560,(R u57 Z2490 57),Z3485⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1089,(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z515,Z3938,Z515,Z515⟩,(R u57 Z1245 57),Z2191,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z745 71),Z4012,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1487,Z2367,Z3263⟩,⟨⟨Z909,Z4100,Z909,Z909⟩,Z1589,(R Z2567 u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z4135,Z966,Z966⟩,(R u128 Z1642 128),Z2646⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R u101 Z1940 101),Z2845⟩,⟨⟨(R u74 Z574 74),(R Z3961 u14 14),(R u74 Z574 74),(R u74 Z574 74)⟩,(R u74 Z1322 74),Z2236,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z795,Z4039,Z795,Z795⟩,Z1518,Z2408,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1005,Z4161,Z1005,Z1005⟩,(R u100 Z1750 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3900,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1184,(R u120 (R u100 Z2054 100) 120),(R u57 Z2922 57)⟩,⟨⟨Z680,Z3980,Z680,Z680⟩,Z1384,(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z849 65),Z4058,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1546,Z2453,Z3425⟩⟩,⟨⟨⟨Z184,Z3754,Z184,Z184⟩,Z1056,(R u100 Z1865 100),Z2770⟩,⟨⟨(R u74 Z484 74),Z3922,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1222,Z2118,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z710 7),Z3999,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1434,Z2332,Z3209⟩,⟨⟨Z894,Z4083,Z894,Z894⟩,Z1568,(R u121 Z2525 121),Z3508⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1105,(R u101 Z1898 101),Z2797⟩,⟨⟨Z525,Z3942,Z525,Z525⟩,(R u121 Z1265 121),Z2213,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z751 71),Z4018,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1494,Z2372,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z915,Z4115,Z915,Z915⟩,Z1594,Z2589,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z940,Z4120,Z940,Z940⟩,Z1602,Z2594⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1113,(R u37 Z1906 37),Z2824⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,(R u121 Z1276 121),Z2219,(R u57 Z3012 57)⟩,⟨⟨Z768,Z4025,Z768,Z768⟩,Z1499,Z2377,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3633,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z977,Z4142,Z977,Z977⟩,(R u37 (R u1 Z1677 1) 37),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1974 7) 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z597,(R Z3966 u14 14),Z597,Z597⟩,Z1341,(R u100 Z2251 100),Z3105⟩,⟨⟨Z801,Z4044,Z801,Z801⟩,Z1532,Z2415,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1020,Z1755,(R u37 Z2716 37)⟩,⟨⟨(R u74 Z470 74),Z3905,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1199,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z687,Z3985,Z687,Z687⟩,Z1391,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨Z869,Z4065,Z869,Z869⟩,Z1553,Z2463,Z3437⟩⟩,⟨⟨⟨Z285,Z3763,Z285,Z285⟩,(R Z1072 u69 69),(R u37 Z1873 37),(R u120 Z2781 120)⟩,⟨⟨(R u74 Z490 74),Z3927,(R u74 Z490 74),(R u74 Z490 74)⟩,(R u120 Z1227 120),(R (R Z2142 u10 10) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z722 7),Z4004,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1447,(R Z2351 u14 14),(R Z3235 u64 64)⟩,⟨⟨Z902,Z4088,Z902,Z902⟩,Z1580,Z2545,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4128,Z948,Z948⟩,Z1606,Z2620⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1124,Z1931,(R u120 Z2833 120)⟩,⟨⟨Z553,Z3952,Z553,Z553⟩,Z1282,Z2223,(R u121 Z3036 121)⟩,⟨⟨Z778,Z4029,Z778,Z778⟩,Z1504,Z2382,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z991 u28 28),Z4148,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 (R u65 Z1703 65) 101),Z2677⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2901 120)⟩,⟨⟨Z629,(R Z3971 u14 14),Z629,Z629⟩,(R Z1364 u28 28),(R u100 Z2258 100),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z823 1),Z4050,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1536,Z2430,Z3385⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1025,Z1765,(R u101 Z2736 101)⟩,⟨⟨(R u74 Z477 74),Z3910,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u120 Z1212 120),(R u121 Z2096 121),(R u121 Z2932 121)⟩,⟨⟨(R u74 Z695 74),Z3990,(R u74 Z695 74),(R u74 Z695 74)⟩,Z1422,(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z878,Z4070,Z878,Z878⟩,Z1557,(R u128 Z2475 128),Z3469⟩⟩,⟨⟨⟨Z293,Z3789,Z293,Z293⟩,Z1077,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨Z496,Z3935,Z496,Z496⟩,(R u57 Z1239 57),Z2170,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z739 71),Z4009,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1471,Z2362,(R u128 Z3246 128)⟩,⟨⟨Z906,Z4092,Z906,Z906⟩,Z1585,(R Z2563 u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z4132,Z958,Z958⟩,(R (R Z1631 u28 28) u64 64),Z2643⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,Z1128,(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z3958,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u60 Z2229 60),(R u121 Z3040 121)⟩,⟨⟨Z788,Z4035,Z788,Z788⟩,Z1511,Z2394,Z3327⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z998,Z4156,Z998,Z998⟩,(R Z1735 u36 36),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z410 u10 10),(R Z3897 u14 14),(R Z410 u10 10),(R Z410 u10 10)⟩,(R u71 Z1175 71),(R u120 Z2051 120),(R u57 Z2919 57)⟩,⟨⟨(R Z647 u69 69),(R Z3975 u14 14),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1375,(R u100 Z2267 100),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z843 65),Z4055,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1542,Z2436,Z3403⟩⟩,⟨⟨⟨Z181,Z3746,Z181,Z181⟩,Z1050,(R u100 Z1848 100),Z2753⟩,⟨⟨(R u74 Z481 74),Z3919,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1219,(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z702,Z3994,Z702,Z702⟩,Z1428,Z2325,(R u128 Z3186 128)⟩,⟨⟨Z884,Z4074,Z884,Z884⟩,Z1562,(R u121 Z2516 121),Z3501⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3810,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1098,(R u101 Z1892 101),(R u120 Z2793 120)⟩,⟨⟨Z519,(R Z3939 u14 14),Z519,Z519⟩,(R u57 Z1248 57),Z2193,(R Z2998 u124 124)⟩,⟨⟨(R u71 Z746 71),Z4015,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1489,Z2368,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z910,Z4101,Z910,Z910⟩,Z1590,Z2574,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,Z4138,Z969,Z969⟩,Z1653,Z2647⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),Z1957,Z2850⟩,⟨⟨Z578,(R Z3962 u14 14),Z578,Z578⟩,(R u74 Z1330 74),(R u60 Z2239 60),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z796,Z4040,Z796,Z796⟩,Z1527,Z2409,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1007,Z4167,Z1007,Z1007⟩,(R u100 Z1751 100),Z2700⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3901,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1187,(R u100 Z2055 100),(R u57 Z2923 57)⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,Z1385,(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z851 65),Z4059,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1547,(R Z2456 u64 64),Z3427⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3756,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1058,(R u100 Z1867 100),Z2771⟩,⟨⟨(R u74 Z485 74),Z3923,(R u74 Z485 74),(R u74 Z485 74)⟩,(R u120 Z1223 120),Z2128,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z713 7),Z4000,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1437,Z2335,Z3211⟩,⟨⟨Z895,Z4084,Z895,Z895⟩,Z1569,(R u121 Z2529 121),Z3509⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3823,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1107,(R u101 Z1899 101),Z2798⟩,⟨⟨Z526,Z3943,Z526,Z526⟩,(R u121 Z1268 121),Z2214,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z754,Z4019,Z754,Z754⟩,Z1495,Z2373,(R u128 Z3300 128)⟩,⟨⟨Z917,Z4116,Z917,Z917⟩,Z1595,Z2590,Z3572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
