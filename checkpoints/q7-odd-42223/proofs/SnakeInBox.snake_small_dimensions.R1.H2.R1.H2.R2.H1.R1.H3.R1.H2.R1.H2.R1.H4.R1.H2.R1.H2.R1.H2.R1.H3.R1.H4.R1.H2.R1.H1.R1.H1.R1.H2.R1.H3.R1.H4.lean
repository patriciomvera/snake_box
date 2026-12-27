import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2446916 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 9003002018649834406036) (lf 1148553160883421374)) (node (node (lf 1543675923) (lf 17047519332) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 123709890977949) (lf 3277119)) (node (lf 118208171548823) (lf 104466222612640) (lf 9003074085041038983332) (lf 3408249)) (node (lf 12819112095) (lf 1794253) (lf 974931) (lf 10469310492))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (lf 12483649698) (lf 9076770979996205891734) (lf 3178761)) (node (lf 46730922074131) (lf 12416622745) (lf 140202833862871) (lf 3342667)) (node (lf 119309428007061) (lf 55531042021381) (lf 1908841) (lf 10201653272)) (node (lf 15100813471) (lf 15906480325) (lf 2023635) (lf 360488))) (node (node (node (lf 1122439) (lf 13422420040) (lf 1122439) (lf 1122439)) (lf 3959873587) (lf 119311441764505) (lf 3522841)) (node (lf 86321931657363) (lf 33539064438813) (lf 1013431976446263456) (lf 3244383)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 1925227) (lf 647175)) (node (lf 24741763391523) (lf 14027432137) (lf 7986798679) (lf 12214255660))) (node (node (node (lf 109960357789828) (lf 15436734566) (lf 109960357789828) (lf 109960357789828)) (lf 1387137825643986964) (lf 14967087323) (lf 3391797)) (node (lf 7822122132367603810436) (lf 1432179320012783646) (lf 1876069) (lf 3539303)) (node (lf 8117288054694580748428) (lf 114912455598217) (lf 15906676941) (lf 10200875032)) (node (lf 88255274378863047984037892) (lf 8043744303020015894674) (lf 17114816747) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 57727112241161) (lf 1761367) (lf 3252619)) (node (lf 5570224147) (lf 11437512784544503578646) (lf 123709890863261) (lf 3342661)) (node (lf 118209782210711) (lf 811075) (lf 56631493189671) (lf 3506553)) (node (lf 14966579355) (lf 1925339) (lf 1007667) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 59927477723173) (lf 48934106603593) (lf 3244303)) (node (lf 15944596496389) (lf 94905178115550791936065562) (lf 140202699612319) (lf 3473749)) (node (lf 7969822186296669536392) (lf 117111747322053) (lf 7047274569) (lf 1105960)) (node (lf 1335331) (lf 15906480269) (lf 2056371) (lf 548904))) (node (node (node (lf 1122313) (lf 15034024008) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 123709622493385) (lf 3359011)) (node (lf 117110136283283) (lf 4094074925) (lf 7181475939) (lf 3309923)) (node (lf 981871590655615122) (lf 7896134315035445444742) (lf 109412288176133265261609002) (lf 14228185172)) (node (lf 55528357404707) (lf 1728595) (lf 17114783959) (lf 13422362668))) (node (node (node (lf 13691363460) (lf 15034122324) (lf 13691363460) (lf 13691363460)) (lf 103916265447589) (lf 14967070931) (lf 3522869)) (node (lf 30238247673875) (lf 12819292319) (lf 59930430971973) (lf 3244397)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 16040943847) (lf 102264782405656)) (node (lf 98967120789636) (lf 51133264076869) (lf 16846119099) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 12482895930) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 103367511405016791359471638) (lf 3326211)) (node (lf 12013707411) (lf 9076653869361651925158) (lf 1008927827197264028) (lf 3342663)) (node (lf 7896026205551422750854) (lf 1859779) (lf 108203214782563847118569510) (lf 3375485)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 13651140118577370775602) (lf 10469629980))) (node (node (node (lf 11074183301) (lf 1835075) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 48934106505241) (lf 3358995)) (node (lf 46730922074117) (lf 9224227824150620029082) (lf 123710025212121) (lf 3408215)) (node (lf 32437673631771) (lf 125907571875973) (lf 7047258153) (lf 12080701492)) (node (lf 87650737709102135901454371) (lf 778319) (lf 9224480056518695862450) (lf 1695784))) (node (node (node (lf 22541666230281) (lf 14227767375) (lf 22541666230281) (lf 22541666230281)) (lf 12550856883) (lf 1008925627905638600) (lf 3375401)) (node (lf 99516071190661) (lf 12685107381) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 51129237069845) (lf 40136939708425) (lf 7315742821) (lf 1835143)) (node (lf 55528357437477) (lf 6107619411) (lf 16577650871) (lf 14362001452))) (node (node (node (lf 9961593105864873607174) (lf 15034138710) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6936804533563976614036) (lf 6241869909) (lf 3506487)) (node (lf 47832446984211) (lf 140200551866527) (lf 13134550210374361710628) (lf 3342703)) (node (lf 6375612447) (lf 745549) (lf 16040960233) (lf 10201194520)) (node (lf 56627600613411) (lf 12544182333624451366932) (lf 892989) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 15033909306) (lf 1409359877) (lf 1409359877)) (lf 32438747504683) (lf 122609976533143) (lf 3449251)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 1576312102422429726) (lf 3195211)) (node (lf 10330573015638421454868) (lf 55531042054213) (lf 8781695141208057757862) (lf 3473789)) (node (lf 1297054836638056464) (lf 14832771277) (lf 2007251) (lf 15033663516))) (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 3691421747) (lf 5973385241) (lf 3375385)) (node (lf 46732801187861) (lf 1548349) (lf 123709890961569) (lf 3359067)) (node (lf 102815008792731) (lf 8412634141899923931268) (lf 128108608659657) (lf 1105987)) (node (lf 15235063971) (lf 1827023) (lf 2023543) (lf 15301640232))) (node (node (node (lf 79790579942186610048679940) (lf 1835087) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12550824083) (lf 6376104027) (lf 3309867)) (node (lf 117108525670533) (lf 103916332548252) (lf 15772475619) (lf 3408231)) (node (lf 85837127663780156267462668) (lf 99135754527527676485861384) (lf 7315693613) (lf 15436144742)) (node (lf 29140078338053) (lf 14295916691) (lf 1007707) (lf 2080812))) (node (node (node (lf 2214731785) (lf 15302656100) (lf 2214731785) (lf 2214731785)) (lf 9002857884217955877012) (lf 6241820701) (lf 3440955)) (node (lf 87421443301523) (lf 1564833) (lf 9003074085041039229092) (lf 3506547)) (node (lf 4228112407) (lf 876611) (lf 1958097) (lf 15033630744)) (node (lf 56628540137507) (lf 119311307415701) (lf 1148555360443678942) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 100066766635142) (lf 9002984002601856041108) (lf 3162371)) (node (node (lf 1812111379) (lf 17047535718) (lf 1812111379) (lf 1812111379)) (lf 34638307581975) (lf 121510733455517) (lf 3547567)) (node (lf 118209782161559) (lf 565315) (lf 1892455) (lf 3424633)) (node (lf 14966595743) (lf 1925325) (lf 974899) (lf 10469343260))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 15704875170) (lf 9076798002144061472918) (lf 3211529)) (node (lf 29139004465171) (lf 101717040857240) (lf 123710025162911) (lf 3375445)) (node (lf 6789122479188201341064) (lf 97926090784102505085681668) (lf 7047274597) (lf 10469212167)) (node (lf 10805813401) (lf 13758931085) (lf 2023603) (lf 12080021544))) (node (node (node (lf 1237127) (lf 13893173320) (lf 1237127) (lf 1237127)) (lf 3691405347) (lf 123709622509769) (lf 3244315)) (node (lf 99516071190675) (lf 4094124077) (lf 1013430876934635680) (lf 3277151)) (node (lf 102815008776339) (lf 98531217785703672605851654) (lf 7449976939) (lf 1105999)) (node (lf 29139809902627) (lf 15101206733) (lf 7986798647) (lf 12482723884))) (node (node (node (lf 24740957921293) (lf 2080847) (lf 24740957921293) (lf 24740957921293)) (lf 11363464594523139899412) (lf 14832853203) (lf 3424565)) (node (lf 7822230218758660702340) (lf 12819325111) (lf 59930430972003) (lf 3441003)) (node (lf 8117414157133615939732) (lf 8560262142083443769540) (lf 130307833233612) (lf 10200907800)) (node (lf 88255274414894044026257412) (lf 1744981) (lf 17114816731) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 17047142454) (lf 1204359) (lf 1204359)) (lf 57727112224777) (lf 48934106587159) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 11437512780695877238806) (lf 121510330736797) (lf 3211591)) (node (lf 6715326495144419672198) (lf 1614019) (lf 108203214782563847118798918) (lf 3539321)) (node (lf 12819095703) (lf 1053962173398220994) (lf 811091) (lf 10469531676))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 59926403915789) (lf 5973401685) (lf 3260687)) (node (lf 29139004497941) (lf 105016045559979) (lf 140202699579551) (lf 3490133)) (node (lf 7969822190145161576584) (lf 125907840344261) (lf 7047274537) (lf 360455)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 1859795) (lf 1597480))) (node (node (node (lf 22541666164741) (lf 125357748158536) (lf 22541666164741) (lf 22541666164741)) (lf 12550840499) (lf 123709622493337) (lf 3178789)) (node (lf 86321931657349) (lf 4094074909) (lf 6778806307) (lf 3375461)) (node (lf 981886983952629915) (lf 8486430125394151096454) (lf 16040943787) (lf 14362001415)) (node (lf 55528894275619) (lf 5839167571) (lf 17114783927) (lf 647212))) (node (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 101716973625493) (lf 14967070875) (lf 3359031)) (node (lf 47830433718291) (lf 17114325175) (lf 59930162274341) (lf 3211631)) (node (lf 1302559) (lf 8560262142083443769480) (lf 17114718443) (lf 10201096216)) (node (lf 125355399856260) (lf 51132995510293) (lf 1007725) (lf 117659824472116)))) (node (node (node (node (lf 1597603) (lf 13893058618) (lf 1597603) (lf 1597603)) (lf 1333122667058085896) (lf 103367511432038939215052822) (lf 3350935)) (node (lf 10403111059) (lf 9076653869361651925142) (lf 995415378645057692) (lf 3457353)) (node (lf 1253401) (lf 1613893) (lf 131407277777063) (lf 3391869)) (node (lf 1318945) (lf 6241755205) (lf 2023669) (lf 13892812828))) (node (node (node (lf 13221666949) (lf 1835203) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 5973401625) (lf 3178773)) (node (lf 46732801155093) (lf 9224227824150619963546) (lf 123710025212113) (lf 3473751)) (node (lf 32437539397651) (lf 125908377247941) (lf 57731139051561) (lf 12214255623)) (node (lf 11208532131) (lf 909391) (lf 16443547861) (lf 14227767336))) (node (node (node (lf 40133852274697) (lf 14228774996) (lf 40133852274697) (lf 40133852274697)) (lf 12282388643) (lf 977398781112287384) (lf 3408169)) (node (lf 117108257235077) (lf 12685107357) (lf 15504023779) (lf 3506533)) (node (lf 33537319477269) (lf 99135754527527676485877828) (lf 59930565189677) (lf 15301640199)) (node (lf 29139809902597) (lf 5839151123) (lf 206716105719896) (lf 1835052))) (node (node (node (lf 1302663) (lf 125358687682646) (lf 1302663) (lf 1302663)) (lf 9002857885867424759972) (lf 51133398294557) (lf 3522871)) (node (lf 47832447049751) (lf 140200551833759) (lf 13134568226422339960868) (lf 3482023)) (node (lf 2080595991) (lf 876621) (lf 16040960209) (lf 13892780056)) (node (lf 30239724216359) (lf 12544200349672429617172) (lf 1711434935858593852) (lf 17047126068)))) (node (node (node (node (lf 2483101701) (lf 125356808634426) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 9076798002144061571270) (lf 3482023)) (node (lf 1220629) (lf 12416639157) (lf 123710025195735) (lf 3244363)) (node (lf 10330573011789929414664) (lf 46734143692805) (lf 9076843046387410583718) (lf 3539325)) (node (lf 10805829789) (lf 15906513101) (lf 2007219) (lf 125354795368476))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 3959857203) (lf 5973286937) (lf 3408153)) (node (lf 46732801122309) (lf 33539064504365) (lf 1013431976714764496) (lf 3277149)) (node (lf 120407194837147) (lf 8412670172895966150788) (lf 15638257865) (lf 1597575)) (node (lf 11476983971) (lf 1958095) (lf 974951) (lf 15435874344))) (node (node (node (lf 79791760605864921497911300) (lf 1835215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1482805) (lf 6376087635) (lf 3440941)) (node (lf 117110136348821) (lf 1564735) (lf 15504007331) (lf 3424615)) (node (lf 121506572230805) (lf 114912455614661) (lf 7315497005) (lf 2080775)) (node (lf 55528894341157) (lf 14698602707) (lf 1007675) (lf 100067638165556))) (node (node (node (lf 5435957257) (lf 15436873830) (lf 5435957257) (lf 5435957257)) (lf 9002857885867424645268) (lf 6241755165) (lf 3244349)) (node (lf 100615582834835) (lf 1548473) (lf 8707908163813707907236) (lf 3539315)) (node (lf 6375858207) (lf 876635) (lf 1941737) (lf 125354526933016)) (node (lf 56628540203047) (lf 121510330671253) (lf 1148555360443678910) (lf 109963377180726))))) (node (node (node (node (node (lf 1204357) (lf 15033876534) (lf 1204357) (lf 1204357)) (lf 126455045701766) (lf 9003002017000365523092) (lf 3195139)) (node (lf 5570207763) (lf 11437260579116744491030) (lf 123709890928845) (lf 3178821)) (node (lf 118208171532435) (lf 581699) (lf 57731273482311) (lf 3449251)) (node (lf 10671579287) (lf 1925327) (lf 1007715) (lf 98966515908636))) (node (node (node (lf 78582687194285503361908741) (lf 647235) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15704998059) (lf 9076798001593970114710) (lf 3162383)) (node (lf 46731190509587) (lf 94905178124558541550665770) (lf 140202833862815) (lf 3391829)) (node (lf 7969714099905612644488) (lf 97926681079912863791333380) (lf 57731273498697) (lf 10470088732)) (node (lf 15100813469) (lf 15906611405) (lf 2056419) (lf 12214255656))) (node (node (node (lf 1368199) (lf 116561655005256) (lf 1368199) (lf 1368199)) (lf 3691405331) (lf 123709622509721) (lf 3522845)) (node (lf 117108257235091) (lf 4094124061) (lf 1859683) (lf 3318163)) (node (lf 120409073868947) (lf 98531217821735768159698950) (lf 7315742819) (lf 1695879)) (node (lf 55528088969251) (lf 15101206729) (lf 7986667575) (lf 548908))) (node (node (node (lf 24740957888517) (lf 2080975) (lf 24740957888517) (lf 24740957888517)) (lf 1387141674136010772) (lf 16846135515) (lf 3473717)) (node (lf 7822230220957683957892) (lf 12819325087) (lf 59930162520133) (lf 3178861)) (node (lf 8117414157133615939724) (lf 7969930299079227113608) (lf 1957999) (lf 98966247473176)) (node (lf 125906229436579) (lf 51132995624981) (lf 17114816699) (lf 12080242740)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 103367511432038939215151174) (lf 3285391)) (node (lf 10134659219) (lf 11437512784544503480342) (lf 1008927827197329612) (lf 3227975)) (node (lf 7895918115861830975622) (lf 1630403) (lf 108203214782563847118798886) (lf 3187075)) (node (lf 14966579351) (lf 1679437) (lf 811059) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 11068532865973856059428) (lf 48934106603545) (lf 3293455)) (node (lf 46731190542357) (lf 7010609527555859234970) (lf 8265145767599913156766) (lf 3539285)) (node (lf 7969822190145161560200) (lf 125908377215173) (lf 57731273269289) (lf 1105964)) (node (lf 6644080675) (lf 663631) (lf 1859763) (lf 13422362664))) (node (node (node (lf 40133852209157) (lf 126457259802696) (lf 40133852209157) (lf 40133852209157)) (lf 12148170915) (lf 119311307448473) (lf 3211559)) (node (lf 99516339658901) (lf 4094009373) (lf 7181492323) (lf 3391845)) (node (lf 981886983952621714) (lf 8486466157489704943750) (lf 9224444023324234498218) (lf 14362402902)) (node (lf 29140078370853) (lf 6107603027) (lf 16577781975) (lf 1695788))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 134702591025301) (lf 9224371956933029675162) (lf 3408183)) (node (lf 30238650343447) (lf 17114325151) (lf 13134568226422340206660) (lf 3244399)) (node (lf 2214846487) (lf 8560262142083443753096) (lf 17114718439) (lf 13087473688)) (node (lf 1368103) (lf 12544200349672429731908) (lf 8255283293) (lf 15033860148)))) (node (node (node (node (lf 873787397950718084) (lf 116560715481146) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333122667058069512) (lf 122610110881991) (lf 3391749)) (node (lf 12013756563) (lf 9076626847213796245654) (lf 1008927826794610844) (lf 3490121)) (node (lf 13745439023113) (lf 46734412161093) (lf 9076870068535266394310) (lf 3416479)) (node (lf 18144022470681) (lf 7315497029) (lf 2056437) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 5973385289) (lf 3211543)) (node (lf 29139004465157) (lf 9224218816401005428890) (lf 123710025179345) (lf 3490135)) (node (lf 50031738724379) (lf 125908377182341) (lf 7047028777) (lf 12214919222)) (node (lf 11476967587) (lf 1712335) (lf 16443547829) (lf 14362001448))) (node (node (node (lf 40134926016521) (lf 14362001487) (lf 40134926016521) (lf 40134926016521)) (lf 12282388627) (lf 1008925627905540248) (lf 3457321)) (node (lf 117110136316053) (lf 103916399665309) (lf 15772459235) (lf 3539301)) (node (lf 85837127663781805736280084) (lf 99135754527523827993837576) (lf 7315742765) (lf 15301927012)) (node (lf 55528894308389) (lf 14430150867) (lf 2056315) (lf 15301640236))) (node (node (node (lf 13825720454) (lf 126458199326806) (lf 13825720454) (lf 13825720454)) (lf 9002857885867424759956) (lf 6241869853) (lf 3359035)) (node (lf 84023517438318590189256710) (lf 1564861) (lf 130307497435301) (lf 3359091)) (node (lf 4228112411) (lf 745551) (lf 1958125) (lf 116558433779736)) (node (lf 56628003282983) (lf 119311307530437) (lf 140204578693311) (lf 102266795671606)))) (node (node (node (node (lf 4630585349) (lf 126456320278586) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 8191327264458147414166) (lf 3514795)) (node (lf 15944596496403) (lf 101717107974297) (lf 140202833862875) (lf 3260747)) (node (lf 10330573015638421454856) (lf 55530236715013) (lf 9076870068535266164902) (lf 3383707)) (node (lf 123705863954589) (lf 14027432077) (lf 2056439) (lf 126454307012636))) (node (node (node (lf 319495) (lf 2080835) (lf 319495) (lf 319495)) (lf 3557187619) (lf 123709622509781) (lf 3473689)) (node (lf 83417800140907063963435012) (lf 33539064504349) (lf 1013431976714764448) (lf 3162463)) (node (lf 102814874558611) (lf 1630279) (lf 15638241481) (lf 13422362631)) (node (lf 15235080355) (lf 1712209) (lf 974935) (lf 2080808))) (node (node (node (lf 110511187370117) (lf 15301640271) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136125476) (lf 6376087579) (lf 3522861)) (node (lf 117110136283269) (lf 34638576148527) (lf 15772442787) (lf 3457383)) (node (lf 121508719730837) (lf 119311039013063) (lf 13429720636300764741676) (lf 2080903)) (node (lf 55528357404677) (lf 14430134419) (lf 8255266875) (lf 102266661453876))) (node (node (node (lf 5436088337) (lf 2080992) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 12839352759550854397980) (lf 3211583)) (node (lf 118207768879251) (lf 1548449) (lf 9003056068993060733092) (lf 3252619)) (node (lf 10805829787) (lf 12175328519692063703106) (lf 130857723298000) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 9003002018649834406084) (lf 1148555360443547838) (lf 12214460470))))) (node (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 9003002018649834291348) (lf 3227907)) (node (lf 1812127763) (lf 11437512784544503578662) (lf 123709890928797) (lf 3227973)) (node (lf 118209782145171) (lf 680003) (lf 57731273252903) (lf 3473785)) (node (lf 12819095707) (lf 1794243) (lf 1007699) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 1597519) (lf 10000343173) (lf 10000343173)) (lf 59926403964965) (lf 1777753) (lf 3211535)) (node (lf 46732801122323) (lf 94905178124558541550665754) (lf 140202699612375) (lf 3424597)) (node (lf 7969822190145161576596) (lf 97926681115943859833552900) (lf 57731273498665) (lf 327687)) (node (lf 15100813465) (lf 14832738445) (lf 2056403) (lf 12482723880))) (node (node (node (lf 1630343) (lf 117661166649416) (lf 1630343) (lf 1630343)) (lf 3959840803) (lf 119311441666201) (lf 3178785)) (node (lf 99516339626131) (lf 33538661785629) (lf 6913040483) (lf 3514795)) (node (lf 837756402579759250) (lf 127008023060679) (lf 7181459499) (lf 14227767303)) (node (lf 29140078338083) (lf 1008921229322191048) (lf 17114783975) (lf 1597484))) (node (node (node (lf 10470137988) (lf 117661971955796) (lf 10470137988) (lf 10470137988)) (lf 103915996995749) (lf 14832853147) (lf 3506485)) (node (lf 1237015) (lf 17114325179) (lf 55531981545509) (lf 3195245)) (node (lf 8117414155484147122316) (lf 8560226109437932765320) (lf 1648378493627121710) (lf 100065759117336)) (node (lf 125906229436549) (lf 46734814781461) (lf 16846250171) (lf 13893009460)))) (node (node (node (node (lf 1335443) (lf 109963645616186) (lf 1335443) (lf 1335443)) (lf 1333122667058085924) (lf 103367511432038939215151126) (lf 3293443)) (node (lf 10403094675) (lf 7010591510958326464662) (lf 1008927827197329564) (lf 3260743)) (node (lf 7896026205551489900678) (lf 1728707) (lf 108203214755541699262988326) (lf 3219847)) (node (lf 14966841503) (lf 5436448837) (lf 679987) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 11068532865973856010252) (lf 5973401673) (lf 3326223)) (node (lf 29138736029701) (lf 9224227824150620029098) (lf 9371950412022486253726) (lf 3359063)) (node (lf 1269787) (lf 117111478853765) (lf 7047258185) (lf 12080021511)) (node (lf 6644129827) (lf 647239) (lf 1728691) (lf 647208))) (node (node (node (lf 40134925950981) (lf 17047289928) (lf 40134925950981) (lf 40134925950981)) (lf 12148170899) (lf 123709622395033) (lf 3309863)) (node (lf 117108525703317) (lf 11658617006051033448476) (lf 6913024035) (lf 3424613)) (node (lf 1286173) (lf 1646665) (lf 1941613) (lf 1835015)) (node (lf 24741763391493) (lf 5704933395) (lf 16577781943) (lf 14227767340))) (node (node (node (lf 647215) (lf 17047388244) (lf 647215) (lf 647215)) (lf 103915996881045) (lf 1810525) (lf 3473719)) (node (lf 47832447000599) (lf 140200551866551) (lf 13134568226422340206628) (lf 3285391)) (node (lf 4228128799) (lf 647245) (lf 140203773485287) (lf 109961363914776)) (node (lf 30239321546787) (lf 12544200349672429731860) (lf 893021) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 117660227125306) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 122610110881943) (lf 3416479)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 1826911) (lf 3162443)) (node (lf 48929945346057) (lf 55530505183301) (lf 9076870068535266394278) (lf 3441021)) (node (lf 18143888220177) (lf 14027432133) (lf 2007267) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 48933972287513) (lf 3277079)) (node (lf 46731190509573) (lf 9224227823600260169882) (lf 123709890961617) (lf 3539287)) (node (lf 10404368998033204142098) (lf 7822338331541218279556) (lf 15638257893) (lf 12483354682)) (node (lf 12013838499) (lf 1695943) (lf 16443416757) (lf 1835048))) (node (node (node (lf 40134926082057) (lf 14362992726) (lf 40134926082057) (lf 40134926082057)) (lf 12550824099) (lf 1794139) (lf 3522857)) (node (lf 99516339626117) (lf 12685058205) (lf 15369789603) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 99135754527527676485877768) (lf 7315693645) (lf 15435874311)) (node (lf 55528088969221) (lf 14698586323) (lf 1007723) (lf 15435874348))) (node (node (node (lf 2214731789) (lf 17047404630) (lf 2214731789) (lf 2214731789)) (lf 9002839869819446395028) (lf 6241820749) (lf 3391803)) (node (lf 84023517546408279781031942) (lf 1564857) (lf 9003074085041039229124) (lf 3391859)) (node (lf 6375596059) (lf 876623) (lf 1958121) (lf 117657945423896)) (node (lf 56628540153895) (lf 121510599237781) (lf 140203773386943) (lf 12214362166)))) (node (node (node (node (lf 2483200005) (lf 17047175226) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 9076798002144061571222) (lf 3547567)) (node (lf 29138736029715) (lf 12416639129) (lf 123710025195679) (lf 3293515)) (node (lf 10330573015638421438472) (lf 55531042086981) (lf 9076870067985174806694) (lf 10200743943)) (node (lf 10805829785) (lf 14832738501) (lf 2023651) (lf 17046929436))) (node (node (node (lf 581639) (lf 2080963) (lf 581639) (lf 581639)) (lf 3557187603) (lf 119311441764553) (lf 3490073)) (node (lf 83418980732527781374738436) (lf 4094124085) (lf 1013431976714698912) (lf 3211615)) (node (lf 120407060603027) (lf 56630687899719) (lf 128108541542600) (lf 13422878792)) (node (lf 1351717) (lf 44535388905489) (lf 974903) (lf 12080021548))) (node (node (node (lf 83572078723204) (lf 15435874383) (lf 83572078723204) (lf 83572078723204)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 8634112179769926238370) (lf 3506535)) (node (lf 6936696433977169445004) (lf 128107668906183) (lf 15906726117) (lf 85772107743256)) (node (lf 55528894275589) (lf 14698569875) (lf 8255135803) (lf 12080144436))) (node (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 34638307680279) (lf 123709890978005) (lf 3244351)) (node (lf 100615985504407) (lf 1515681) (lf 9003074083391570215076) (lf 3375481)) (node (lf 10805829783) (lf 1695949) (lf 974947) (lf 17046896664)) (node (lf 88859811084653856798556166) (lf 8117540287063797563540) (lf 1148555359906676926) (lf 13893025846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2122442c32d07f9 0xa22443c871085e 0xa1a444c40f0b1e 0x222e0fb850d0b1a) (w 0xe2a0cec19d00e9 0x1982446c5e10bc6 0x2246380888f8e2a 0x1842449c7150e01)) (q (w 0x198a308c0010c26 0xe2424948958c32 0x226638085d2912f 0x1a6a44dc2ed00e9) (w 0x41be86070dfa 0x227e38a86a4913b 0x1092450c23904bd 0x1bcc36848a387b6))) (q (q (w 0x181a453c665114b 0x182600086078c12 0x1c4302870f0c4d 0x3c0f548a98002) (w 0x1c7433548ab800a 0x1b5e38e86d6915b 0x13bc28686cb8d96 0x170c26381d103ee)) (q (w 0x22c645686fe915f 0x97a389c7150e25 0x187435548b38476 0x22d644a87168c3b) (w 0x1c2a45bc09b04e9 0x22e633485d30c3e 0x1d245dc54f0be5 0x76c12e48bd8342)))) (q (q (q (w 0x1b92460c2c9117f 0x42ae86030e1a 0x23160e6825c9187 0x184e03886130c5d) (w 0x170c286858d0515 0x231e06d82788c5f 0x16c312870d0c41 0x11e41f7405b80e2)) (q (w 0x13e2310c42b0796 0x15dc2ba820f037e 0x1bd637a85909193 0x1002465c52b1099) (w 0x199a466c0c507b2 0x1c5431d48cf8c3a 0x106a469c66111a3 0x187c33448d587aa))) (q (q (w 0x2366219884691af 0x236e24484810715 0x145a46ec1f70a19 0x1b5c37f48df89a6) (w 0x238e382870291c3 0x1b6a339c61f0ce5 0x32413a46db8e0a 0xf5421048e5849e)) (q (w 0x16ac1fa84fc91cf 0x23a61c4849087eb 0xdf4313870f0d31 0x1c7431c48eb80e2) (w 0x6240a446398cd6 0x23be1cf84f691db 0x21e2478c1a70f6d 0x1cdc00a48f3834e))))) (q (q (q (q (w 0x1c1436748f5901a 0x23de06280148d9f 0x13c247cc3c50985 0x5247dc4c70a46) (w 0x227c380482b9056 0x174a47fc3f111fb 0x30c13a490191fa 0xfc2482c24f1207)) (q (w 0x242621589078796 0x16ac26b88f70805 0xf5c20048f78b66 0x243612682729217) (w 0x1b32487c2e70561 0x224c36649118e2a 0x191630f86449127 0x1d2489c61b0cc9))) (q (q (w 0x168c14b49158302 0x1b4437986a8922f 0xb9617280748d53 0x24662df8239050d) (w 0x246e17585cb0bf5 0x174a48ec23904c1 0xcb427e491f884e 0x1bcc38c49218b66)) (q (w 0xa4c2ce82b08e33 0x24961ec84029247 0x1c1a15bc5e5056d 0x1bbc34749278c36) (w 0x172c17982928d1f 0x24ae26984f69253 0xfc2496c4a10845 0xb8c149492f919e)))) (q (q (q (w 0xf1422784c29263 0x24d617782929267 0x17f249bc5a7083d 0x1d249cc4a10b92) (w 0x172c14942f185e2 0x1a6634c837c9277 0x13da49ec4d709f1 0x11bc202493f865a)) (q (w 0x250e25180749283 0x1a9a4a2c2390f49 0x251e38b86a78e0a 0x13c4453c8a704b9) (w 0xd5403d83529293 0x252e1e5840e80f7 0x18120a3c187028d 0x131c277494d8e1e))) (q (q (w 0x1d7c21c8794929f 0x130425d81a7090a 0x17f24a8c4270786 0x25444a9c88d1136) (w 0x12843c9878d0e4a 0x1d24a8c7990b92 0x1e6425287930e4a 0xf140d384c092ab)) (q (w 0x1e643af878f12aa 0x25443cb8433085e 0x25463cf85d3084e 0x12842b682eb0c01) (w 0x16ec3ce879f0b72 0x16fc3c385bd0f2e 0x17ea4a8c79912a2 0x16942fd495585d6)))))) (q (q (q (q (q (w 0x174197836892af 0x256e069840292b3 0x25762af84d509ed 0x1d24afc49d0bf1) (w 0x12cc1b1496181fe 0x23542d9832d07fa 0xf6c20d496387aa 0x129430049658936)) (q (w 0x15b42e3807505da 0x1e74295878092cf 0x1e4c392879f12ce 0x1e7a4a8c79912a2) (w 0x1e643c9872512ce 0x40420f49698f3a 0x12842fc496b8946 0xcb429c84fc92db))) (q (q (w 0xccc1fe496f89a6 0x180c386863292e3 0x1a0205fc001017e 0x9ca340c62b0dde) (w 0x5224b9c2d10496 0xb2412e497588ce 0x94417182b092ef 0x25ee38e86ae92f3)) (q (w 0x9724bec0b304c9 0x129403a497f9122 0x172c2f285fd1303 0x1e7c3cc898385c6) (w 0x8424c2c7930e4a 0x83a4c3c1f70a5a 0x262e293898983ee 0x9c6138859b04f5)))) (q (q (q (w 0x9ee2e181f7050d 0x17341a385390a35 0x40c14a498d89a6 0xaec11d88c4931f) (w 0x264e222887c9323 0x26562f9858509dd 0x186430d87170da2 0x18fa30cc6630cca)) (q (w 0x6140a6463f8d8e 0x7cc16e8286932f 0xdf4306869c9333 0x73c10a460d8d76) (w 0x1aee29485d28d3b 0xfc24cdc5bb086a 0x16ec441499d8166 0x268602b811e933f))) (q (q (w 0x40c14949a3886e 0x269e18c8906934b 0x26a6278858b07e1 0x10824cbc093132d) (w 0x244432949ab8206 0x234646886a4935b 0x1b3635286cd1351 0x202a34dc69b06f9)) (q (w 0x41c14a49af8b7e 0x13c435483f09363 0x1c042e9857f0b02 0x13e230bc6cd0c2e) (w 0x23f41f746cd8a6e 0x23f62de83cb0ba6 0x2624d9c8b10ba5 0x186c32a49b581fa))))) (q (q (q (q (w 0x249e49386548c37 0xff24dbc1890299 0x169c2ca84c3072e 0x26ee18983549373) (w 0x174a4dec0db04e9 0x35413a497f92fe 0x2706469811e937f 0x1902313c62700e1)) (q (w 0x1c64368461f8c3e 0x1b4619f850e8c83 0x1c6607785c50511 0x251e2f9894707dd) (w 0xfba32ac9130ca9 0x1a9413089138b1e 0xafc45949c38cc2 0x24760ea891c9167))) (q (q (w 0x271607680e91151 0xfba4e3c23912ed 0x133c44e49c98b0e 0x190427749cb899a) (w 0x27362c4858d0be6 0xffe1ff8599080d 0x9c2203c0b3023d 0x16bc20149cf85ae)) (q (w 0x9e24e8c5b704ee 0x274e2db84030b5e 0xff24eac9150525 0x8e414549d78b42) (w 0x47c469825e93b3 0x262c4d684ee93b7 0xdf24d6c4c70a4e 0xf5422a46a18d42)))) (q (q (q (w 0xfba4eec40507fe 0x278612f89df919e 0x278e2e384db0b61 0x27962e3856d0a29) (w 0x22342e582f30bf5 0x27a6074811a93cf 0x2343c6fd0d0d 0x98a301c70d0c06)) (q (w 0x58a131c23b057e 0x152c11149eb827a 0x124189836c93db 0x18ec355840707e6) (w 0x198433387150d8e 0x101e26081930166 0x1e9c3de89830f49 0x18ee2be83bb0e52))) (q (q (w 0x260e2f2880d1119 0x164c2e584f9100d 0x1cdc03a49ef8b3e 0xb9c4f9c2ed13e3) (w 0x1ef44c189ef0bfa 0x18ec1da83c30966 0x1c5438085d30a42 0x251c1f7854f0d4a)) (q (w 0x8e40df81db039a 0x22cc2c185890b1e 0xb24237825f04ca 0x12943a680748c77) (w 0x1ed24f7c3b90942 0x1d344b388750a56 0x134c4f249f590ae 0x22342b685f893ef))))))) (q (q (q (q (q (q (w 0x106c021830d0696 0xf141e184b7083e 0x21fa25bc5c9076a 0x13dc3dc884b0a5a) (w 0x110c2fe85a50b2a 0x22f403a84c105da 0x10924fcc5c90a42 0x15b44fc8043008e)) (q (w 0x172425b857d0776 0x101a25bc52113ea 0x16042e985210886 0x199c36386ab07de) (w 0x1c5438084390166 0x27bc25b44078cc2 0xf1420344b78626 0x27be29a87bc880f))) (q (q (w 0x16042e98407109e 0x21dc33087150e02 0x1b1c35583ef0796 0x10e423780b30cce) (w 0x21943ae88771286 0x17cc2a78559096e 0x16042c383cb0ba6 0x1aac1f983ef0792)) (q (w 0x1c1436387010e2e 0x198433186670e2a 0x10e4164846f0c76 0x16044f044078166) (w 0x12ac03a44b78b06 0x1edc295887a93eb 0x27e6290857d0ada 0x254a4fdc99b1091)))) (q (q (q (w 0x27d44fc89538732 0x17cc438854f0b92 0x174c1f785870796 0x1b1c38087170d56) (w 0x198c33387150e0a 0x216c3a888330cc2 0x1eda4fac46f10fa 0x27d413289fd839a)) (q (w 0x101c23782c9096e 0x12b2203c4390166 0x40c07f85fd08c2 0x172c14882970b52) (w 0x12541c0848e852f 0x125629b88de891f 0x171c43c88df8ada 0x17cc0f6887b0ab2))) (q (q (w 0x19ac38b828704f6 0x197c331871d0e0a 0x9042ed89910b7e 0xb9c1758819100a) (w 0x237a4fac2c905b6 0x13da46fc87b0b8e 0x11441cf89ff8a7a 0x16942ca888d024e)) (q (w 0x18042fd818d0956 0x27e44c4887a9403 0x174a501c5790ada 0x21ec438852b0856) (w 0x280c50085c70b92 0x1d441983e30b7e 0x832500c85b0ea2 0x3fc0f681230092))))) (q (q (q (q (w 0x1d45008805052e 0x17cc2a7855910f2 0x1c1432987010e2e 0x264433086630e2a) (w 0xb4c0ae88190bb6 0x216c3a882c90602 0x7341f1848f0346 0x57623787b713ea)) (q (w 0xd742e384d30a29 0x4941cc83c710f6 0x39c29089f90a56 0x834145820f0092) (w 0xa5e50185bf10b6 0x7dc43d85c70929 0xa5e501829703da 0xd760f681f711bd))) (q (q (w 0xe6421589f912fd 0x1184255848d10e2 0x56c14b43c787c6 0x123c0d183c70322) (w 0xd7414580e707c6 0x153c03a85bf0472 0x27d442d87510592 0x198438a865308de)) (q (w 0x271c32f871d0cd6 0x57414f8805039a 0x85c15942978f6e 0xb4c03a822d0272) (w 0x17cc2ea85db1032 0x21e2116c85b0ea2 0xb241168559052e 0x11bc4fa83e3091e)))) (q (q (q (w 0x198c382865b0e2e 0x57414f8805138e 0x101c3bc87b7039a 0x8b61e5841082bb) (w 0xa5e280859709f5 0xb621aec383112d 0xf1e2f2888d0912 0x1256300859d0bfd)) (q (w 0x1d402180410255 0x13ee26083b9094a 0x1d2280c97b0dfd 0x1c844c042f385e6) (w 0x15dc27b45ff8ee6 0x1c5c2f985590ef6 0xe944c886630e0a 0x17944468769073e))) (q (q (w 0x17f42d285950baa 0x1dcc17585ff092a 0xb24237876d0ec2 0x17fe2e5815d080e) (w 0x17f425984b109f5 0xbac14f81a70b96 0xf1c39d807489f7 0xee424a460184b6)) (q (w 0xa4c07f86010776 0xbac18084fb0b52 0x17fc2e581a7053e 0x11c1b545ff82ba) (w 0x130425280750082 0x1cfa300c1a7089e 0x125232dc7290a6a 0x225e44d888d894a)))))) (q (q (q (q (q (w 0x180432d88df80ea 0x113c42149f58a42 0xee43d884c10a6a 0x12524fac1a713ea) (w 0x12cc32d89f99136 0x196e4fa83b5078a 0x1eea465c8cb0f59 0xf1430049f59336)) (q (w 0x14ac4b3877c9403 0x280e3b087210ee6 0x1eea502c3bb1401 0x232e46585350a52) (w 0x280c32d856d140a 0x236c3c0465b8a42 0x12241c54a038f56 0x179416982b10282))) (q (q (w 0x8dc3fc878705ce 0x264446289c70fea 0x28161648a03039a 0x99412f81cd1289) (w 0x25161648a050172 0x20224fac9f50f59 0x10d44cd85d30b7e 0x211c2e4892c940b)) (q (w 0xa2c213842b01ce 0x8e40fb834b0ba6 0x1fec42688230b7e 0x1c044fa8a050e7e) (w 0x198438e87150cd6 0xeec2b589450cbe 0x106c2d385f8925b 0x10ac42385c90942)))) (q (q (q (w 0x16fc1a585d3084e 0x210c39f87fb1046 0x8e44624843940a 0x28163d687fb13eb) (w 0x157c2be84b313f1 0x1ec43948a030f72 0x230616488c51182 0xb9c2be84b30929)) (q (w 0x8ec2f987f50a9e 0x11bc46085890472 0x4e403a48c18592 0x8dc17382d30562) (w 0x264446285e10fea 0x1cd43d28787128a 0xa924a2c2c90ffe 0xb6c17387a70bb6))) (q (q (w 0x153410b8981092a 0x280c2f0855f09aa 0xb2446287b10e52 0x85c11c8944842f) (w 0x18ec05c88c10a7e 0x1c5c3348a05086a 0x1c7438286830cea 0x210c37f87030e16)) (q (w 0x85e164865b125a 0x279402283b712cd 0x171c29b84d30a2e 0x11c28e453f8ada) (w 0x158c2be463b808a 0x259c1bf83b5070a 0x1c0e2b685c70c76 0x210e0ed81cd0f71))))) (q (q (q (q (w 0x212c460c5590c31 0x8e44e3897f086a 0x972496c2c90b7e 0x15644a2c9cd0c32) (w 0x210c496880713f3 0x196c23782170a7e 0xedc4f242178592 0x18ec381896709a6)) (q (w 0x18ee2e3856d0a76 0x218424a82db04f5 0xeec1dc87ff0f62 0x1d9c4c4877c8e07) (w 0x1c0c1e286010ec2 0x174c2158872925b 0x113c26085bb0942 0x23043bd88f310fe))) (q (q (w 0x194c380892d0a7a 0x198438e87150cd6 0x196c237825d0cbe 0x85c31d83c50592) (w 0x18ee0ae84070bfe 0x1ec43b0853d0c01 0x18061e281cd1086 0x130232dc2d30f0d)) (q (w 0x1cd40d3844f1302 0x18ec11c87670ffe 0x101c10b83c50c02 0xd8a0aec15d0bfe) (w 0x10d44bf42178626 0x254c26045ff8a6a 0x1d2300c5c90942 0xe641b1463b85d2)))) (q (q (q (w 0x118420d466b873e 0x19ac24688c188c6 0x23ce22385cd068e 0x48a496c18b00e9) (w 0xc4072495381ce 0x68c0d3848e81cb 0x281607d81229407 0xd1c08189430845)) (q (w 0x202c29d844711e6 0x21943ae877f10ee 0x16e42de85bf133e 0x26c4ef826491e7) (w 0x21dc09383cb0856 0x1ef4251818d039a 0x69c3ae886500ea 0x220442189f89287))) (q (q (w 0x277e16485210a7a 0x10341f6833d042d 0x1c7436386af0d56 0x10ac4e3865f0cce) (w 0x73443b880b0796 0x250c3de84a3053e 0x130424b89df00ea 0x1dfc0d3844f078a)) (q (w 0x23cc43e88650eba 0x85e164846f07c6 0x264c14f8103024d 0x12dc43b880b0136) (w 0x21f40d385bd0b7e 0x2e4169879e8d5f 0xa7c17189c30602 0x1c04405881f0e2a)))))))) (q (q (q (q (q (q (q (w 0x17fc2e982390476 0xb240e685350d5e 0x1ef421a887d034e 0x85c237877f109e) (w 0x17fe1e58946842f 0x85a357c3cb07dd 0x107a0aec40702ba 0xf9c278421781fa)) (q (w 0x195410744078b16 0x250e073828a91e7 0x110c49bc9370bf9 0x25fa4c9c5c90942) (w 0x8e42df853103aa 0x161c27485f29387 0x1aac2e983ef07e6 0x1c1436387010e2e))) (q (q (w 0x198433186670e2a 0x13a611c85bf04be 0x13a2300c4430c01 0x2782274c2cb0172) (w 0x124a331c2cb0172 0x15ac46f46ab829e 0x1cb43e388db0e0b 0x198c3c149df8f9a)) (q (w 0x1f441e5842b13be 0x1f343e988bd0c02 0x8e43ec87c70e5a 0x5743e0815d08de) (w 0x203446d87888cc7 0xcee185833a93bf 0x27e62de85bf1005 0x281e23284670561)))) (q (q (q (w 0x9ea504c42b10e1 0x7543ea4a0b8472 0x283e21c8778941b 0xab615985a90559) (w 0xace2b6895713c9 0x1c2315c6ef0c55 0x108a340c2e10d02 0x205a20ec41d0b42)) (q (w 0x108e39b880d0c02 0x18061dc83b50981 0x191a406c56f0bf5 0x2122312c6250e1a) (w 0x18940384a11886a 0x95c4f685fa8c4b 0x4e415682b10b46 0x179417382d300ea))) (q (q (w 0x28560ae87d29427 0x266a50bc2e70929 0x284c3ec4a198e02 0x174a50dc7cd0e5a) (w 0x1c143ec4a1d8a5e 0x1f343e388db0e5a 0x1f5a382ca1502ba 0x198429f87151432)) (q (w 0x13a412f87d50fb2 0x1c143c182cb0172 0x1f043e48239086a 0x5742378663142a) (w 0x14fe175887c89d3 0x1072330c81313e1 0x172c14c46638206 0x1c1602180450eba))))) (q (q (q (q (w 0x1a94489c91304bd 0x1c0434187150cd2 0x11842fe46698e16 0x16a42fe46a588ca) (w 0x1744084829293e3 0x10ac21c8776942b 0x287e17587d89433 0xf1e3ec83c709f5)) (q (w 0x236c03a856b13cd 0x1f1c3e987d90912 0xc0227dc7cd0e5a 0x96c501829f078e) (w 0xf8c24787cd0f8e 0x57427484fb143e 0x1e8429587d6878f 0x19a42e987d912ce))) (q (q (w 0x1cb42378439096e 0xb2c1f1848f0f9a 0x13a427d87830172 0xf1c3b144b782ba) (w 0x190a0aec15d096e 0x4de09b80010c0e 0x12521e3c71d0de9 0x129425f84b78af2)) (q (w 0x13ee29a85d289d3 0x1a5c38686e50ab9 0x41c149460786fa 0x1a5e2c684ee8c87) (w 0x13ca33ac71d0ce9 0x1082372c707114a 0x64237ac28b01ce 0x7dc10848db893e)))) (q (q (q (w 0x280e18c835493cf 0x13fa302c6050001 0xa2a510c59f0b26 0x253431a4a2381de) (w 0x18ac038494d8002 0xf2c077840e8c57 0x17341a38514944b 0x28a625084bc944f)) (q (w 0x28ae40e8529101d 0xd2a516c4c70a19 0xc341a4434b861a 0xd36186834c8693) (w 0x12ba256c3b90959 0xc4426f44af8772 0xce6185833889bf 0x21a21f0c30f07c1))) (q (q (w 0x1141014a099412 0x81602282048407 0x42a087c043021d 0x10c088410b8086) (w 0x436021810c8223 0x18202fc04100bd 0xc2c19b40618082 0x23962db88e4866f)) (q (w 0x1d24b7c5b312dd 0xec07a4a2f8776 0x3de01d80f681eb 0xd0a1a0c03f0681) (w 0xfc1a24343807e 0x16601c8058868b 0xc9a191c3030645 0xec424c43278606)))))) (q (q (q (q (q (w 0xc9618183248933 0x13422b3c3b30acd 0xf40ff44d18612 0x7f601e81fc83ff) (w 0x25624a7c523129d 0x204c4ef4959889a 0x28c60d3893293bf 0x26e2491c2511245)) (q (w 0x10b451249b9890a 0x16e01c805a944b 0x23da457c527115d 0x110c4b148f78622) (w 0x23f621588fc92c7 0x27124e5c3091395 0xee44c049c58076 0x182e30580009467))) (q (q (w 0x92000c60f0001 0x18a403840258c2a 0x1c631680708c1f 0x6c2045c6310115) (w 0x1a7c1be41b18c92 0x117e35c845e86fb 0x1522268c6c909a1 0x1bdc2c845498dc6)) (q (w 0x18a637d85908c2b 0x22a2c8c6f90b21 0x1c740d8408b8e3a 0x117e38e845e8363) (w 0x1b72316c6f30d25 0x1b1c34a46318de6 0x1a4e36386b48c93 0x9233bc7150ced)))) (q (q (q (w 0x1c5430a40258e2a 0x1976341865c8c2b 0x1af232bc6830cad 0x1c3c37346838e1a) (w 0x181638786048d2b 0x1a3234cc70f0d31 0x1bbc305468d8dfa 0x636280008c17)) (q (w 0xdf2038c6c500e1 0xc4400a437d8d8a 0xc2e18580148623 0x52187c30f0029) (w 0xe1c00a430d861a 0x1a7e4138014870f 0x5235ac8230029 0x1eac00a46b98f8e))) (q (q (w 0x1b1641f80148d7b 0x52363c8370029 0x20ec00a46c98f1a 0x1b8e41780148dbb) (w 0x52373c7e10029 0x1db400a46ef8ff2 0x5641980148de7 0xe2a008c0110715)) (q (w 0x4c1c540098012 0xe2e39d838a8027 0xd0a1a0c3050681 0xc141a24343860a) (w 0xd061d78340868b 0xd121a1c3af0685 0xedc1a54345875e 0xd261db83488697))))) (q (q (q (q (w 0xc321a6c3b70699 0x1d0c34f430d808e 0xe2e3a2838a8d3f 0x1ae235ac73f0d69) (w 0x1ca435e46b98e5a 0x1b163ae86c48d7b 0x1b22363c7550d8d 0x1d6436e46c98e4a)) (q (w 0x1b8e3a686e28dbb 0x1b9a37bc7491055 0x1cd437746e78e62 0x1bce39086f28ddf) (w 0x289200ac7510029 0x204c21146f98b8a 0x1bee00886f68847 0x14720a2c145070d))) (q (q (w 0xa2228cc5190b3e 0x16bc20246fd8472 0x169c201470d8b36 0x95c15a470f8b2a) (w 0x1c762d984fe8e2b 0xaba392c5e5121d 0x804362473b8bca 0xe8c2024745933e)) (q (w 0x8f411f86088e93 0x1e3606289b48edb 0xe1a3d5c5b31109 0xada3e3c25904ae) (w 0x16c215bc25105de 0xd2a3f0c5b309aa 0x1fe620e841f0b9a 0x208e3bc843b1091)))) (q (q (q (w 0x209e217843b0eed 0x209e41388d90edd 0x20ae3bf843b109d 0x20be3fd843b0ecd) (w 0x1de2419c88f0cd9 0x1b8a41bc8710866 0x100241dc6f30866 0x1eda41fc5950b4e)) (q (w 0x852442c8790a62 0xe8419b48d983a2 0x8421d0c4fd09f2 0x84a487c1ef0382) (w 0xfca4dac9c503e6 0x7bc4e24a258636 0xb6c24b85fc946b 0x22b44bd87190df2))) (q (q (w 0x28d60f98a34946f 0xc6c02781cf0049 0x1bea012c0b700ca 0x44364404f8026) (w 0x4447a40658026 0x4c35c431b8026 0x196410f46fb8022 0x14cc50140018002)) (q (w 0x93c0638274843f 0x18f6316863c8cb3 0x1b9a501c0b304bd 0x28e600980110012) (w 0x1bea51dc3cf07dd 0x18c11746fb8012 0xf3c074808a80c7 0x8be02582108117))))))) (q (q (q (q (q (q (w 0x6c610d84cf0361 0x47c08c80511389 0x20ce4198260947b 0x16c218dc0090635) (w 0x131c2874a3f8372 0x29062e181f70a4e 0x1a36307868d0685 0x66424c86830c8d)) (q (w 0x1be422c805102e2 0x1a4c1f7811b0232 0x19b4338889f0c7e 0x191e07783cb085a) (w 0x4c00480110ddd 0x23408646838ffe 0x2916073811a9487 0x9dc14a8a478136))) (q (q (w 0x85410981bf03da 0x7442774a498492 0x1f9e3f38a389497 0x28e632b861f1491) (w 0x2926263852709dd 0x2832526c6310cc9 0x240324a0d839a 0x9842c7899c80cb)) (q (w 0x1b5436988d70c3a 0x2402746d389e2 0x13140f68516809f 0x13da527c4ef041e) (w 0x27fa528c32b0a72 0x4435e49ff8656 0x294e3d880090026 0x3da0ccc6250331)))) (q (q (q (w 0x18961e583cf129a 0x117c1e6845907dd 0x11ce1e6813508e6 0x1a641f7839307e1) (w 0x12c0118214929b 0x295e1ca83f294ab 0x296618783110b61 0x296e124829b04e9)) (q (w 0x1bca52ec0570421 0x84a52fc0c701ae 0x9ca530c20f0036 0x13ba139c2490536) (w 0x8ec5014a63838a 0x299e1e284be94cb 0x47a534c5bd1295 0x12fa535c051032e))) (q (q (w 0xc4c27f4a6d8786 0x13e429804e94df 0xa6c429c2eb0521 0x29ce2e58a718492) (w 0x84a53ac2df0511 0x13fa53bc2150356 0xd042874a7989ae 0x29f625084be94f7)) (q (w 0x29fe0e081ef041d 0x1a72274c4e900e9 0x29fc304869d8096 0xa6c31d83009503) (w 0x2a161ed85b09507 0x23aa543c4430979 0x2a2642e88350ea6 0xfb2531c4cb14c5))))) (q (q (q (q (w 0x1bba545c3070606 0x35c00a4a8d849e 0x1e0a547c799018e 0xbac49d4a9185ae) (w 0x11f6306847c9277 0x23aa306c43b1089 0xfb2549c74f1062 0x90413d4a95879a)) (q (w 0xc840eb89a8952f 0x145a4d4c911113e 0x2a662e784db0402 0x23aa543c4a1150d) (w 0x182254dc7230f16 0x17e2265c69b0996 0x143a54ec56b0bc2 0x3b453a4a9f8b16))) (q (q (w 0x9044cc4a758482 0x5b60b6811a9333 0x1bda550c233041d 0x292a551c0d7018e) (w 0xd1c4fb4aa58992 0x2a9e438884910f6 0x2aa6424834710e1 0x21dc1e284430985)) (q (w 0x2a4a555c87d109e 0xb6c24a4a9390b2 0xd6c2be4aad892e 0x2abe1d1816886b7) (w 0xc6a558c59909ed 0x552559c5610abe 0x1aba55ac131032a 0x10b448346af885a)))) (q (q (q (w 0x2ade0f386b8920f 0x9d4138824f049a 0x2ae6349867084eb 0x2aee276858b07d9) (w 0x292a55ec4150929 0x7dc1094abf8ab2 0x2b0e02b852d1583 0x2af64fb856d1579)) (q (w 0x15f426285650a15 0xd5c18983bd09ee 0x14b419f85c106aa 0x165c2d58402958b) (w 0x2b2625088d4958f 0x16cc1968ac709f9 0x10cc4d9828c9597 0x91430249b381de))) (q (q (w 0xf4c44e4acd8486 0x154c5524acf87a2 0x18ec4b082928aa7 0xaf412f4961853e) (w 0x2a408f42bd8156 0x127425e4aa58096 0xf0c2614ad188fe 0xce256ac48515a7)) (q (w 0xff456bc4010066 0x2b6e318866e95b3 0x25ae2d785a312d5 0x982369c1d50da5) (w 0x1b4c2c6858b125e 0x94449846d383aa 0x1c6455c86f8925f 0x96409e82b09263)))))) (q (q (q (q (q (w 0x2b761e083aa9573 0x2b7e302868b0681 0x182c0bc863701e9 0x1fd2305c28b050e) (w 0xcd41854ae18bb6 0x2b962d7840095c7 0x2744127824d15c5 0x1a4c36f4ae384ee)) (q (w 0xcd4018829695cf 0x2bae01884fc95d3 0xfb2369c0b30da5 0x288a354c4ed0d52) (w 0x18e408d4aed83ee 0x184434446398516 0x2bc619f850a95df 0x2922579c035066d))) (q (q (w 0x1b5c2854a4983aa 0x2bde26c85b095eb 0xff257cc58b0a15 0xf2c2064afb87aa) (w 0x2bce57984f695fb 0x106c0c6808d0215 0x255c28f4aff8842 0xa624abc5c70ada)) (q (w 0x2c0612985cf0402 0x1b4a581c9f10525 0x60c58146d38632 0x634494418382fe) (w 0x15dc4aa84950b52 0x9724aac2eb00ea 0x270413246978d2e 0x2c0e55085669383)))) (q (q (q (w 0x7dc4c383510a1d 0x16842014b058b86 0x2840588604960f 0x2272585c11b1613) (w 0x1042586c551038a 0x136c1014b0f8b1e 0x14762b689e50a3a 0x17f2588cacd0c4d)) (q (w 0x169c1ee810b0316 0x2c4e250841b083a 0x18c4145858d0a1d 0x170c35b86b30ce6) (w 0xa2c56d850e8d6f 0x1adc208858f0b16 0x170c0778431067e 0x2b6e18983fc8d6f))) (q (q (w 0x22a258ac2070235 0x17ca454c1f303de 0x1c4c44f83ed0b0e 0x1d42bb8896962f) (w 0x23f40568768912f 0x2c6e48888989633 0x20644098737112d 0x23842884b1d903e)) (q (w 0x2c8637f899a963f 0x108a591c0ad11f9 0x1d40d08a011632 0x108e23788130e6e) (w 0x1c4c28585850be5 0x266c37f87010dae 0x11bc2dd8565067e 0x15ac4ef8423101e))))) (q (q (q (q (w 0x1e9c2b6881d0a56 0x226c24a8579097e 0x1cdc03a81a1094a 0x206440f8b1d1026) (w 0x1c6c30f811a9403 0x17cc02b80ad01ce 0x169c2ea8769084a 0x205c2e48939088a)) (q (w 0x108c407834b1402 0x14ac23789df084e 0x15e440e84bf0982 0x129424a856b0ada) (w 0x1d444d87a70342 0x20644098737163a 0x22f42604a01903e 0x10f446a834b078a))) (q (q (w 0x130258cc5c90942 0x204c40f88bd1466 0x280440a84490e6e 0x253a58ec819078a) (w 0x2c9e0e88b259636 0x28ac2638abf0f85 0x2ca638089110a06 0x127423f88bd097d)) (q (w 0x2ace4098ab29657 0x2cac55988970af9 0x275a559c8130e6e 0x12542fd84b3096a) (w 0xd4c44d89830626 0x16cc55983bd0786 0x10bc5158b291036 0x2c6440b880f067e)))) (q (q (q (w 0x204c40c881f0a06 0x275e38486490e6e 0x172c17589f10531 0x10443fa849701ce) (w 0x162c0f681f7081a 0x275c2b2850b0a22 0xcfc2178a2b0b76 0x140c58c8817101e)) (q (w 0x1cdc4098819103e 0x1e9c37f86d712f6 0x10bc51585bb0ba6 0x2c6440b8b1d101e) (w 0x207c50088150a06 0x275e39b88131032 0x204c39b89810929 0x275c40e889b0ada))) (q (q (w 0x207c40c88130e6e 0x121423f831a9303 0x204c4f949d79026 0x27ce09d846c93e3) (w 0x1fd42e981f7163d 0x205c2e5833f085e 0x203c4c189390bfa 0x159440983c50786)) (q (w 0x15b440e852b0b76 0xa844a94a01892a 0x114c208809b0092 0xf2c47e833f158a) (w 0x14ac2dd84270812 0x23bc4c149538b6a 0x254c40b89390b4a 0x25ec36b86490b6a))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc38487dd101e 0x20542e9815d0846 0x275c21385bb0a56 0x12fc260881d13be) (w 0x280440d856b0ada 0x6842528559092a 0x1e9c03a88970f86 0x17bc2a788130e6e)) (q (w 0x206440f898113e2 0x17e40c785fa8847 0x24fa39bc56d0b8e 0x14dc4fb493f8b66) (w 0xc040c18a2e92a7 0x17ea0c1c2eb0b96 0x80c4c649818b26 0x57c1d380689307))) (q (q (w 0x66c03a43a782c6 0x3e607c81228337 0x275e2b484d90a2d 0x277e2b484d9144d) (w 0x13c20e5c1cb0c11 0x97a4f8c25d0b1a 0x224c27749f78146 0x180c34283229403)) (q (w 0x28ae2b5891a8d0b 0x174a4b0c5cf12c1 0x2ace1078a2f924e 0x40c2e8844111cd) (w 0x132626484ca958b 0x160c2c68a010ba5 0xfc42c584ec8997 0x2c5658a828a9633)))) (q (q (q (w 0x23f247cc44911f1 0x16fc4bf4b1d8172 0x7343d24b298472 0x4400480de9657) (w 0xf7c047846c965b 0x10c2e488a287bf 0xe1e1c386e3061a 0x240a451c2c1054d)) (q (w 0x2432481c24f0542 0x2a12486c5b503ca 0x1e7a542c5e30b92 0xa3a597c81f058a) (w 0x1e4c032428f922e 0x1e4e12a89b080cb 0x245e05c80ab0ee9 0x1b4e21b85330da5))) (q (q (w 0x1aba4d8c2530619 0xac19d4b3188f2 0x49c013812a8677 0x2cd6030812a9667) (w 0x2cde12982010529 0x2ce624e85e30bf9 0x2cee067844d07fd 0x17e20c2c1850219)) (q (w 0xc2a59ec3bb0772 0x2cfe20083fd0192 0x6125a0c2d714b5 0xb0c3df40938126) (w 0x2a7c2084185857e 0x143c5738410953f 0x2b9e2e085850b0e 0xa5602180450529))))) (q (q (q (q (w 0x100c200839f0671 0x17e40c784ac9687 0x1b3c55d4b458bf6 0x1b3e2f987170d4e) (w 0xf2c23c80ad128d 0x152610e8548928f 0xc5e18b831d1139 0xc7629284c70da1)) (q (w 0x106a368c31309f9 0x285403a4abb8b5e 0x11c1a44b478c76 0x10941af841e8693) (w 0xb8c128829086bf 0xfc618c83f09693 0x2d2e2cf859309f1 0x25ec36b8af90821))) (q (q (w 0x131c29284ee95f3 0x4c00886c4969b 0x14b435b4b4f90ca 0x11fc242801296a3) (w 0x2d460fb8b5096a7 0x83a320c6410be5 0x4725aac6d50cae 0x97231ec3570c7a)) (q (w 0x19cc31446558caa 0x20cc14546298e32 0x2c42419c2390166 0x812588c0510096) (w 0x245a74b578376 0x11c1a54b4f90ca 0xd36023834c8697 0x1bea18dc8130635)))) (q (q (q (w 0x33452f46fb8f9a 0x297e06d8aa28f9b 0x25aa551ca910f7d 0x14ec4ef496b888a) (w 0x1e4e2e8879293bf 0x1e323a2c745135d 0x10ac534478d87ba 0x27fe2b089fe94d3)) (q (w 0x9d2528c4d314a1 0x134c36642758b6a 0x26ae2e889aa8d9b 0x22a4b6c5c912d9) (w 0x91c0d8408b848a 0x91e11d82bc8363 0x2752159c5c70565 0x1e4454d42bd852a))) (q (q (w 0x189601d862493ab 0x2b3a54dc5b315c5 0x14dc55e4acf860e 0x14762e3851c957b) (w 0x2cfa342c3030d09 0x170457c4ae38b6e 0x11ce2ef847295f3 0x222a2efc5c51365)) (q (w 0xf4454488b8b86 0x22262e288889153 0x2c4218bc303062d 0x14b458240398072) (w 0x11402385189367 0x17842f1831a960b 0x284045431b8bca 0xc1e18386248117)))))) (q (q (q (q (q (w 0x13da312c5cb12a9 0x2ac24aac5b3158e 0x6240af4ab18b56 0x2c460a08166958f) (w 0x7dc48e8a4d0a1d 0x293629384c70b86 0x186c31889b309e1 0xa2c336866f1222)) (q (w 0x131c11c85c303ee 0x14cc46c49b383aa 0x128422284bc91b3 0x2d6614f8292967f) (w 0x169426d891b0405 0x14562e385190a2a 0x74e0e981c30c11 0x3de315863701ed))) (q (q (w 0xc0210bc3dd042d 0xac2496c041125a 0x20025adc5e90282 0x12044024b5d82ba) (w 0x98c45a85f296bf 0x157c27c42638bb6 0x1c562f38714916b 0x7a25b0c4871009)) (q (w 0x2d845ae41b98372 0x202a5b0c7db16bb 0x17fc4014b638bc2 0x15ac2a6896d0a9e) (w 0xb0c5b184391016 0x1c5424687f515c2 0x26c237838909ba 0x201226ec6831002)))) (q (q (q (w 0x1bbc5af84dd0912 0x36c06680c70ece 0x1f040ad8b6101ae 0x152c46f848c82b7) (w 0x284c11283830712 0x1cd43ff80db1016 0x1224341415b82b6 0x56c5b042258902)) (q (w 0x12360d2880482b7 0x13762ac83190d9d 0x1a22ffc5a50bf9 0x9c40af86cf805a) (w 0xc0238ac2f7030e 0x14408e48df9136 0x2a361268a8c95c3 0x202c446c56b1119))) (q (q (w 0x69411280750e2a 0x2d743ed88050912 0x56e39a87ff02b6 0x202a112c56b0929) (w 0xa8a38ac80509d2 0x1ffc38a4b5d819e 0x202a0adc15b0e6a 0x1ffc39a815b1136)) (q (w 0xc6421a8b1882b7 0x2c66452894e8e2b 0x2ac25afc8e30ba5 0x16cc20289dd0a7a) (w 0x2d8e1a5842496c3 0x1cea0adc48d02b5 0x28451d448d85ce 0x26a605889a88e77))))) (q (q (q (q (w 0x23a205ac0b50ed9 0x1a40b348e98706 0xcbc06c84029477 0xca424583fc81b3) (w 0x2d9e11c871896cb 0x2a2e54580a70c09 0x2da62c6857f050d 0xa12469c8d30231)) (q (w 0x1fc2142c28d0b06 0x185a146c87f03aa 0x5e408c4b6b8632 0x7544538a4896db) (w 0x914074828a914f 0xee41dd8a169493 0x2c6658c8664942f 0x16ec432895310c1))) (q (q (w 0x2041454b6f876e 0x2194175849496e3 0x18025b9c3b90776 0x247c3004b75834e) (w 0x1c0c456885b0dfe 0xbe417587ff0482 0x218424a88130a56 0xeec4328953142e)) (q (w 0x1ec45b783b70772 0xe141bf856285f3 0x90440942f985f2 0x21943ff8a170e06) (w 0x147a1bfc6ff115a 0x90414385a503da 0x171c40982db167a 0xdfc4328a17092a)))) (q (q (q (w 0xee41dd86ff115a 0x2dcc3ff85bf076e 0xe162e48b1286ff 0x2dd43b9843310ae) (w 0x174c213886510b6 0x2dcc3ff85bf06fe 0x174a1bfc521076e 0xede21a83190dca)) (q (w 0xee606d85b71681 0x2aca2b1c1f70509 0x17444d24601837e 0x1c0e0e682648dcb) (w 0x1dce124829d04ed 0xed417c837f0af9 0x169c21242f98776 0xed62db89bc86ff))) (q (q (w 0x273a1ddc1bb0405 0xf6418747b1819a 0x9923ffc1e503ce 0xa844df40b5816a) (w 0x215e2db88c69027 0x103242dc8a90515 0x2bc3084861867e 0x18443484865813e)) (q (w 0x160c32a8214918f 0x14ec1e283628cab 0x7b40df820c923f 0x14dc2af89d7052e) (w 0x26963698848841b 0x239a4dec43f0f55 0x46c1aa80e7067a 0xff40198400937f))))))) (q (q (q (q (q (q (w 0xce60158338942f 0x57c0b484670299 0x2cf616487d89627 0x2dbe2f2825713c5) (w 0x1d20cec2f90339 0xbe4172407585f2 0x259e17c896685cb 0xaf245ec2f91179)) (q (w 0xbe450942bd85f2 0x226e17c889a9427 0xbca178c2f905e1 0xbe448a42f385f2) (w 0x18ee17c863a922b 0x42009c2f90025 0xbe4004401185f2 0x2a0e17c8a828013))) (q (q (w 0x2582274c2f909d1 0xbe40cd496185f2 0x225e17c88968337 0x2d1a312c2f90c49) (w 0xbe45964b4785f2 0x2d4e17c8b52965b 0x24b246fc2f911bd 0xf544de42f985f2)) (q (w 0x1e824dec487125b 0x239a506c843141a 0x178c5294b7381ce 0x145e2b6851696eb) (w 0x21ba5bbc1b30405 0x1b4e3de88810da6 0x2de60218045051d 0x213a0c1c1831235)))) (q (q (q (w 0x12ac03a46d38da6 0x2df61798b7b8bfa 0x2dfe02180470841 0x277c48f8329169d) (w 0x1ad25c0c443068e 0x14ec2be46b58026 0xef41ab4b838ada 0x14dc4a9857d067a)) (q (w 0x254c43a4b858ada 0x94449a4b878692 0x2e262b6896c926b 0xd1c2b6853b0a29) (w 0x2e3605587829717 0x1b725c7c56f1235 0x2e4600880130012 0xc2a48dc56d1235))) (q (q (w 0xe2c5c9c0110026 0x20125cac3350666 0x16fc2dd887b1236 0x246c4fc4b9790fa) (w 0x2e6e00481e89733 0x153c04d846f04c5 0x13dc3878afb037e 0xafc29b8abd09fa)) (q (w 0x21c4402881905d6 0x16542d285bf0b7a 0x17842f18b950bca 0x16ec43d887d172e) (w 0x14d4298884a973b 0x229455f87d2973f 0x75415f825d0cca 0x160c43c88851032))))) (q (q (q (q (w 0x21f45cb85e50afe 0x15c32a4b9d973a 0x2e765ce88689743 0x2e8e43d8b8b10e1) (w 0x2e9643e85bd0b76 0x2a642b08b9b09f9 0x15b429b8b850626 0x199c324861d133a)) (q (w 0x206429a80571166 0x178c43d88051092 0x16942ca85e50bc2 0x96c2c08ba5172e) (w 0x10e405985bf0b76 0x21e254ccb9d10fa 0x2e7454c8ba5134a 0x240098014934b))) (q (q (w 0xb2c4f04a998022 0x4c3714b8588f2 0xa625cbc0090022 0x1d449581090a26) (w 0x13021cdc39b072e 0x10f44dc45138886 0xcd457584029373 0x95412985370d8a)) (q (w 0x16cc1ea843d0b62 0x267c26989af0b72 0x1d2575c5bd10ee 0x21dc3ae84bd0946) (w 0xc4c1064b9d8b7a 0x199430e861b133a 0x16e459e8a030cce 0x10e44cf85810b06)))) (q (q (q (w 0x4ec03a4ba580ae 0x126c1ed813b88da 0x110c4278ba5169e 0x16f443b875d173a) (w 0x694575886f02ba 0x5745694ba7934a 0x24aa569c1a510de 0x14dc2b0899d0626)) (q (w 0x2cf450186670c3a 0x267c2c08583174e 0x2694575886f0872 0x16042c18b84974f) (w 0x2ea63ae863a970b 0x2e945a7849b0275 0x1d745ce8443109e 0x2e143cf85bd10ee))) (q (q (w 0x2bac43780b30872 0xa5c01681e88277 0x15841e18b010756 0x15c08d80e70a6e) (w 0x4ec5698443109e 0x18fc30e899d0626 0x2e9c50185990cce 0x1e7c0d28ba9167a)) (q (w 0x2cc21c815d170a 0x16042c18aeb10de 0x267c4d789a504b6 0x2e7209dc5bd10ee) (w 0x21dc21e81a5090e 0xd1c4b1499d8b7a 0x11fc5a749638a72 0x64c56a8afb041a)))))) (q (q (q (q (q (w 0x186c4df89db0626 0x199c332863f0c92 0x160c05582cb04be 0x14d4089882b087a) (w 0x21dc4b1884f00ae 0x8362dc899f0b7a 0x1654106899d0f3d 0x21dc2218b9c841b)) (q (w 0x73432a49638b7a 0x14d402b8b3d0fb2 0x1e7c0d28963109e 0x2cc21c815d170a) (w 0x269409d820d10de 0x584169814c8277 0x28cc25e420d82d2 0x258e52284248cab))) (q (q (w 0x2e6443a499d80ae 0x4ec2de85bb1272 0x1cd403a49bf934a 0x291617589db85da) (w 0x26fe2df813b137e 0x2e1a569c48510cd 0x2bae5ca83fd0892 0x69432a89ff08a5)) (q (w 0x2cc21c8b850f2e 0x26940898aeb10ce 0x16ec2d385950b4a 0x26fc2f185e1172e) (w 0x2b4a32ac5bd0276 0x2e5c382865502ba 0x16a42de89a513f2 0x4ec4df85e30bc2)))) (q (q (q (w 0x10f45ca8afa8cab 0xe6c45e84be95a7 0x21b4400804f0e0a 0xe6e56984a1092a) (w 0xd2c426863f1339 0x6944598a870cce 0x2676250879d103a 0x2cc21c8b850ada)) (q (w 0x16fc2dd85b90736 0x17942d385950b52 0x12544df85e30bc2 0x269409d86550942) (w 0x2a1e59684028737 0x1214243843d172a 0x12842b6849495a7 0x574569886d15d7))) (q (q (w 0x44c12d86550736 0x169c2ca85bb134a 0x4ec4df85e30bc2 0x4ee09d85bf148a) (w 0xffc1898b3d1291 0xe6e2bf85830136 0x186c42780570429 0xe6c130866513be)) (q (w 0x14c40ea899f0b06 0x26821cdc5bd10ee 0x18fc0c9884f1056 0x9843338ad51702) (w 0x7544cf81130b06 0x15fe2de8877087a 0x1e7c1cb81a50985 0x15fc04d80ab07fe))))) (q (q (q (q (w 0x16f443b843d169e 0x64c1de863c8aff 0x20ac02b84bd0976 0xcf41a380e7109e) (w 0x15fc24d8965083e 0x16e41ea843d0736 0x21dc298899f0226 0xc4c48f439b8b7a)) (q (w 0x10e422183470c2e 0x269443786d30166 0x220429881d5133e 0x15fe2de88770276) (w 0xb2c5c08ba1109d 0xe6c243847f0f3e 0x75429888770afe 0x26944cf88810b7a))) (q (q (w 0x17845c7413b8276 0x15fe45e89b88737 0x2e642d4870512cd 0x16f42dd887513f2) (w 0x6942bf8b2c8c7b 0x17845148b7f107e 0x18f449c83d5087a 0x16e459c811304b6)) (q (w 0x4ec575863c8aff 0x2e144ce4655934a 0x16e432a886d0872 0x18f449c85e50b4e) (w 0x269409d85bb0afe 0x2cc32a886c8da7 0x4ec2dd857f0da6 0x16fc4ed457f934a)))) (q (q (q (w 0x15fe09d857f05d6 0x24008830d11a9 0x1956242843d16a6 0x178432a856d10d9) (w 0x18f42508939092a 0x5742dd85b91672 0x17842b785f88c7b 0x128423f86d38caa)) (q (w 0xbac4fc88091002 0x16ec2df815d0c7a 0x16e44d2813b0afe 0xbac57587b70277) (w 0x16fc3dd87b50f4a 0x4ec3de85bb0b7a 0x15fe12a89b08277 0x2d9231ec3dd0b61))) (q (q (w 0x2daa382c3d5087e 0x2e5427e491f8a5e 0xbbc12882989293 0xe4e1c9835292cb) (w 0x21d24b3c5e10fc1 0x147a4cec5bb0b7a 0x195226cc56f09b2 0x10e4306465588fe)) (q (w 0x6942438a288c1b 0x27fc00449a5887a 0x159424b84949363 0x1f845ca49b985b6) (w 0x26fe2f18b948fc3 0x128420f85a716f9 0x107a4edc103088a 0x16a42d382930bea)))))))) (q (q (q (q (q (q (q (w 0x4400986c68beb 0x129c2fc4a458012 0xac5a14ad38bc6 0x2ce61de8358965b) (w 0x203255cc5e51571 0x3fc494480d8bc2 0x246c03a85a91253 0x256e19a895a96cb)) (q (w 0xa7c174896b1429 0x25ac3ae807492d7 0x1dfc2de887710fa 0x256a4b5c9af0276) (w 0x178c009495b8b66 0xc4c03d4b6b8bc2 0x2e0601984fc96ff 0x2dea0adc15b0f0d))) (q (q (w 0x2de40818b590b52 0x25ac2dc82eb053e 0x16f4438813b0ef2 0x1b4a5c2c5bf100a) (w 0x28a40ae880115a2 0x1d9c2508445034e 0x16fc09d85b913f2 0x1dda369c96b170a)) (q (w 0x2de45b24aeb95d6 0x1b4c1758aeb053e 0x25ac2de813b170a 0x107402389da8da7) (w 0x16fc40481030942 0x4ec3be899d088a 0x16ec43d899f0b72 0x32c37b413b8da6)))) (q (q (q (w 0xa403046d38182 0x26760c0812312d7 0x1b4a4edc5cf166d 0x2d412e46d3819e) (w 0xfc116874a816b 0xebc3464aeb8076 0x2d60e980b48d1b 0xa62065c0cb0dcd)) (q (w 0x61c0af46e7840a 0x6ec157415f9626 0x244a0ddc6e70532 0x5214cc88f113e) (w 0x104a373c1e703ca 0x20420849138a02 0x15fc4d54b3787a6 0x9440dd457f8b5e))) (q (q (w 0x1a161ca86848377 0x174408182bd024d 0xcb429e8362857b 0x131c2938abe9357) (w 0x2d411f89f696f3 0x15602a8358816b 0x21124fbc4d50a99 0x252e4a58413067e)) (q (w 0xd54316c62d0e0d 0x2d0c01a84028e0f 0x2e160f386ee9687 0x2e1e0f381e50d79) (w 0x2e3e3ea83190f91 0x146a190c32109e1 0x231c1a14b9796ee 0x2e160f28b84918f))))) (q (q (q (q (w 0x1b7255dc5a31575 0xc825ccc1e503ce 0x7dc516432183ae 0x2e76080841c945b) (w 0x2e861e583cf01e9 0x7fa5d2c3a300d1 0x2b5c57d41ff8356 0x93c061827695af)) (q (w 0x2ea62d68276974f 0x2eae116868b0685 0x1b12069c0d311ed 0x100a5d6c0c301a2) (w 0xcb44e987ff8ffe 0xcb43ff896e93a7 0x3440f382708fff 0x2ec648686c5175f))) (q (q (w 0x47a5d9c3cf078d 0x92c1574bb58096 0x2ee612786b8976f 0x2eee02b85350429) (w 0x2ef61ee8107083d 0x3da5dac0b11769 0x79449e40f78076 0xf2c21583ee927b)) (q (w 0x131c2938a4a977f 0xf2c21488609783 0xc14184850a9787 0x30606080ca978b) (w 0x9e2065c0570425 0x2435a4bc781c2 0x8e450146b58022 0x228446789a69793)))) (q (q (q (w 0x17444c748cf8852 0x269e1cc8492931f 0x426021810900e9 0x29c5e5c23f04bd) (w 0x2a361248a8c979b 0x13623d8c2a10f61 0x171c40644d98b8e 0x24d62e58934901b)) (q (w 0x2b4a4b2c5cb12c9 0x16d449e4ad38b92 0x2ef62e88bbc927b 0x1bf2060c0cd0181) (w 0x16cc1fa46fd8276 0xc762e0831c87eb 0x2f0a346c03f0d19 0xafc1314bc38b82))) (q (q (w 0x20ce09d883284c7 0x17d24d9c52d1365 0x149c51645f58b96 0x25fe09d897e945b) (w 0x2df25b2c29f16c9 0x62c4ce4b7d8b96 0x132618484c8933b 0x1ffa4a5c5c11295)) (q (w 0x149c59347ff8b66 0x18a62e28628964f 0x2c9a2e1c5c31459 0x14bc1db4a2d8b76) (w 0x2a2e05d8a8a876f 0x2c9e13c8b810741 0x2966004801314b1 0x21e0b9808701ed)))))) (q (q (q (q (q (w 0x212a07bc55709d9 0x9da0b9c5290a46 0x9725c0c0d103ce 0x157c49f4bcf83a6) (w 0xd41854bd189aa 0x24840698aca97a7 0x22d626a88b481a7 0x116622c83d10819)) (q (w 0x1c6250bca1715c5 0x3bc456897b161e 0x17a62f48b94961f 0x21c44028b5110f5) (w 0x32400a4bd59092 0x158427b4bd781ba 0x2f6e5ca8a9917b3 0x1a825eec2d510ad))) (q (q (w 0x1012350c55b0aaa 0x92c5ee4bdf8916 0x2f8630886a097bb 0x1e5c3c38b510f39) (w 0x2f96120871897c7 0x1e0a5f3c02f02d1 0x285a5f4c7bf05aa 0x2b2a26dc5ab09b6)) (q (w 0xda402f8029004e 0x2bd437f4a17865a 0x2c00186f295eb 0x2a562388a948de7) (w 0x18243b681c712ed 0x2bce57984f88edb 0x13242788b0d09d9 0x13242784b0d952a)))) (q (q (q (w 0x184e30986a097d7 0x1b8a5f6c5e51271 0x1b8e04d80d7177e 0x17f2476c46b11d9) (w 0x264c5b14bef9466 0x264e250859d0b4e 0x2d520cec19d097d 0x149e2938b7903a2)) (q (w 0x6761e184890339 0x6742b680431325 0x1be20cec4a1092a 0x5bc5b64b5592f6) (w 0x62423584ac82df 0x7c40d842b7856e 0x4452c41b18382 0x2d8e1e683ee94b3))) (q (q (w 0x6f42d8846907c1 0xe2c52c41bd801e 0x11a6265897e87c3 0x14bc2e988930e29) (w 0x224e11d89e08e2b 0x25324f0c48914d9 0x6bc24c86bf1612 0x5de22e81770a8e)) (q (w 0x15f20d7c4d714dd 0x5da2a3c5610a7a 0x1a4c15282a715d6 0xec41848677113e) (w 0x24c4314866d0ce2 0x102407782410512 0x176c0bbc42d0796 0x18a617782908613))))) (q (q (q (q (w 0x144a184c5c50611 0x1f9a289c3c50942 0x12a42fe46bf8bc2 0x25362e28b0e9263) (w 0x296611c823b0fe9 0xd7e212835f0695 0xbce2e582f317dd 0x174a536c0ad1661)) (q (w 0x16d43f848e191c2 0x129c20f4a6f90fe 0x12041c5441f87b6 0x22c438c4b0f8912) (w 0x12a44f94b318ba6 0x35c06386c493e7 0x35e0ef81ca818f 0x1044209845b0931))) (q (q (w 0x77e21e8ac88397 0x86e10e821b062d 0x2a6215ac2230569 0x2f6222dc48b0906) (w 0x125c2094ac9972a 0x234c4504b6d81ce 0x190e12a864291a7 0xf1a588c4831621)) (q (w 0x238418e4085810a 0xa425ecc42f0b76 0x143a5f7c2490536 0x2fc62de833f0a52) (w 0x2fce0d981b70521 0x2fd606a844b0259 0x1ae45fbc5591459 0x1af636e86c70d7a)))) (q (q (q (w 0xc3257bc5e115ed 0x2fe64b781e503ce 0x1b1a51fcb6b147d 0x7aa363c6dd0a46) (w 0x7941874bfb947e 0x259c4df85b097fb 0x1b3c0b449bf880a 0x2ffe32b88d88d9f)) (q (w 0x2e5a5fec1e717f9 0x15b428f4b978b8e 0xad2601c5c71803 0x25fa15ac5e5027a) (w 0x301e2978c058876 0x231a55fc533157d 0xf2c534840d01e2 0x10bc2e948c78856))) (q (q (w 0x302621e8afa94d3 0x287228bc5c70a2d 0xaac1104a1d8876 0x302e02b89c08557) (w 0x8ec0ed82bb04b9 0x257e2f1895e981b 0x303e16b80db02d1 0x8e40fb88f312ed)) (q (w 0x172c31448f3839a 0xf64197883a8c53 0x109c20083ff07aa 0x30465a8886692ef) (w 0xac22f4c5e70bd1 0x734605408f811e 0x261c1a884f09817 0x14cc0ea84c7149a))))))) (q (q (q (q (q (q (w 0x247433288a50c36 0x2be44dc841289e3 0x2936077897b129a 0xac2609c0790331) (w 0xbc403a85fd0312 0x32e29680ca8313 0x17cc30a855b1395 0x2c451242f18e26)) (q (w 0x90453a885a8c2b 0x14c445c891c90b7 0x2c2c345491d8b7e 0x5ec346834300a2) (w 0x1c640f781f703e6 0x1c2c30f88ad0516 0x1bfc4bd84110df2 0x2a720f9c0ef0796))) (q (q (w 0x10541a44a258942 0x2c2e2ed83c6882b 0x2e4a0ffc20703fd 0x17a5c9c32f0652) (w 0xf141b1836b065e 0xa1c0bc80f4982b 0x1b2c5a640f58516 0xc5c07b431d863a)) (q (w 0x1b2e1e983d1159e 0x2afc320c5590c81 0x2b3e5998b34957f 0x1c72320c64116f1) (w 0x16dc19a81e71752 0xf7407e8420966b 0xcfc32781fe81fb 0x6c03c805b00e2)))) (q (q (q (w 0x4640b78231162a 0xa2c11682610236 0x25ec46b861f16ce 0x4ec35186ad115a) (w 0x6e07780b30472 0x227202dc46b136d 0x2f2a038c1c1039e 0x8a45dd4079813e)) (q (w 0x24443898994813f 0x14a419f8a4c83ff 0x11fc54342298b76 0x289432a4231890a) (w 0x243c4da42618942 0x157c2b080088843 0x178c2f08b908c9f 0x265616487d68cab))) (q (q (w 0x26d629089211195 0x1004201847f1729 0x28124b3c967136f 0xbd41494a058186) (w 0x22f41804a258ba2 0x1d64441887b05d6 0x2fcc1028bee949b 0xa6c44185cb05d6)) (q (w 0x2c560078204950f 0x130425f83f701c1 0x12542ca857904ee 0x1d425280ff05e6) (w 0x2c5410288bd000e 0x172c1758bef0526 0x2934441887b05ae 0x2a1c14d82490eb2))))) (q (q (q (q (w 0x2a1e2e485fa949b 0x1d6444188bd11bd 0x86c2764b1590f6 0x11d40a884c90552) (w 0x244438985f308f6 0x287437f87010cea 0x2742ac85db0a5e 0x22f447c41518152)) (q (w 0x174c2908c148437 0x11bc2f9871711c6 0x54442684490436 0x90442f87590eae) (w 0x21b41a685bf0226 0x21d42ac8433128e 0x14841b5421b8bb6 0x238c08d85d30092))) (q (q (w 0x1c6e38d87170c3e 0x17cc23782fd11f1 0xae422483c50e36 0x46c02b87ba8e37) (w 0x213450e870b0c3e 0x251c436821b0e36 0xd3443a80ef0866 0x176c16b879d0572)) (q (w 0x20242df82d1103a 0x2c543eb8559149a 0x77c38a886c8437 0x1c04441889f0b92) (w 0xd2c426843b143a 0x22f428947158ab2 0x21340a887148a27 0x1d5c10d88830a26)))) (q (q (q (w 0x1e7415c885f0eb2 0x207412087d705ae 0x20242df8b1505a2 0x10f41c24151949a) (w 0x28cc15584948437 0x16742af856b0a9a 0xf644b389b70b3e 0x2a6c1338b9903ca)) (q (w 0x892133cb150eb2 0x11fc2588b9105ea 0x1d6444d42ab890a 0x22f42bc84be8a9b) (w 0x15362a68a33092a 0x21b413382ab8556 0x1e743ac809b015a 0x29bc43f8b1505ae))) (q (q (w 0xaaa38ac25b02a2 0xbf425e42ab8eb2 0x13fa17ec7591466 0xbf41fd8b530abe) (w 0x37406486dd09ae 0x2c54155826704de 0x130444d84b684cf 0x22f417eca330557)) (q (w 0x167c2ff46dd8eb2 0xa2c104811a8bff 0x187c07388fd0e37 0x119c46d8875115a) (w 0x2e4422186a30d5a 0xc4c1cf833707e6 0x17fc27c84f703ce 0x1d42ba88970f76)))))) (q (q (q (q (q (w 0x20242df82410eb2 0x12c41ae8479149a 0x21b421c86dd0972 0x1c5412d8a6f04ce) (w 0xb4440e815110fe 0xbd458a82d70f3a 0x12520a8cb1510f6 0x1b74258815105ea)) (q (w 0x1d642a68b1510f6 0x124a0a8c88310f6 0x113c17e426788c2 0x69c17e4337834e) (w 0x1d640a8877d10f6 0xd764778af285fb 0x12c424a85ff0aea 0x232c26e887f09d2))) (q (q (w 0x21b423c82f5112e 0x213421782fd0896 0xae43ac8883066e 0x176c3eb82d70f3a) (w 0x69c58a82d1103a 0xbf643d81510efa 0xcdc426852f09b9 0x21b423c842b1106)) (q (w 0x1d6417e85b714de 0xb5c3ce82b904b6 0xb4440e85db0fae 0x21ec0a8877d162a) (w 0x220c25082aa85fb 0x69c17e8875088a 0x1d640a8877d10f6 0xaae1738bec82a3)))) (q (q (q (w 0xbf607681950231 0x222219bc19715c1 0x22b408c816f02e2 0x1c2c30f86ff12f6) (w 0x5ec207416f81da 0x12844c985fc82e3 0x144c44144a18b92 0x21d421d884d0eb2)) (q (w 0x544150877d0866 0x39c44d84a08963 0x13ec37f88ad0512 0x1d644418513109a) (w 0x90425885bf0f76 0xa265268809103a 0x1e7430f80ad0235 0x13ec0ce886d0e16))) (q (q (w 0x39c32a821b00ae 0x128449c834b109a 0xa2416d88830a26 0x1eec150877d0eb2) (w 0x54452688090b7e 0xaac441419d8962 0x11244d5419d833a 0xb0c0bb886d0513)) (q (w 0x232c43f83c50fae 0x22b437f85d30a62 0x9042df87bb0e32 0xf1414441778bb6) (w 0x12244468b908513 0x69427480750902 0x12e60a882f70eb2 0x1ab4456861f0e35))))) (q (q (q (q (w 0x1e7453680ad0d46 0x21fc144886d0972 0x16fc3dd85311196 0x21d4077834d0962) (w 0x544150877d033a 0x72a2a6ca4d1012 0x72e315868d0d86 0x1eec19b84b90f39)) (q (w 0x12c40ce887501de 0x20240a882a10efa 0x2a442d44b9949a 0x47408d8199013a) (w 0x187c25c81cb00ae 0x1bfc38588ad12f6 0xb7416f854d0ba6 0x20e43ab824102ee))) (q (q (w 0x12c42df87bb10be 0x67443a80ef069a 0x20240a882a10efa 0x2f1a0bbc883149a) (w 0x88c2428007036a 0x22340a18b910b26 0x13a403a8a070312 0xa8417b8759117a)) (q (w 0x1c9424685e502a2 0x207412582d11106 0x1e720a8c14f02ee 0x5dc40e81511426) (w 0x22a0a8c7591106 0x27442d408b8266 0x298c0318a3d138a 0x244432e853103a2)))) (q (q (q (w 0x1bfc45689990e02 0x1c2c30f8aa50b7e 0x92c24640638582 0xb9c2a584948267) (w 0x54443d4177891a 0x62629e893e82a3 0x28ea0cec1ff0e01 0xe045888141005a)) (q (w 0xcb422680d28283 0x72e11d82a881a7 0xb7e1ea84410801 0x12c629784cb180d) (w 0x12e62e4889b16f5 0x152e4e686191189 0xb4c0cd82e50601 0x8ec15f825c8a9b))) (q (q (w 0x54416487f08cab 0x220c28988748cbb 0x28742e9884d0866 0x1df443d813b0eb2) (w 0x1e72346c1510fe2 0x1954055881d0a9a 0x1a3438588d704ca 0x1d6443f828d0a62)) (q (w 0x1fc44ca87bb0efa 0x26443eb428d82a2 0x1fc43ac854d103a 0x1f5a346c7bb02a2) (w 0x1e740558265039a 0x26543dd877d0d1a 0x1c2c46b81510fe2 0x21d4289884c8d1b)))))))))) (q (q (q (q (w 0x174c219843b1106 0x1df443d813b0eb2 0x2e4236ec1510fe2 0x3024242847f17a2) (w 0x232c144832d069a 0x21ec34686dd0a42 0xa3614685b3051a 0x1b7616584790531)) (q (w 0x1e740d28a33097d 0x199c43a861d0c42 0xb24441897d0a26 0xf14059875902ba) (w 0x232c43d87d7039a 0x10e409d868d0ba6 0x1fc43be828d10da 0x13a2146c7bb02a2))) (q (q (w 0x57444182f705fe 0x5443f8887b0eb2 0x1d64274468d851a 0x28cc11244e990f6) (w 0x121423f8b910e2b 0x21ec346886d0eb2 0x1a3417f84e88d1b 0x220c14682f7051a)) (q (w 0x95c47682b0851b 0x9644764257801e 0x95c4f682af055a 0x95e2f285fb0bfa) (w 0x1fc2156c5590a95 0x25fa17fc151132a 0x213446581cd086a 0x5443f889330f76)))) (w 0x13a643d828d034e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,123156175143044),(13,6916519578589406715916121169666054),(18,126033652970105136648265733),(28,1582191373794627758048966672064521),(39,1053962173800874068),(42,812120101089506725772176728081),(44,9740061028098951421956),(45,122608030015634),(47,10201669764),(48,13422895236),(49,34437836707338819990028115117170572054847704768537),(50,1053962173263609884),(56,17614096554156082120578501895277133830),(58,1294470),(60,1387141674135920659),(61,99135754527523827993837585),(66,124826092412243082874101779),(67,25994783057009696403808272),(69,124824727087445609443172371),(71,75564874335441879278198931),(73,117658147291287),(79,89464532370486938533437465),(90,983017480915942727563469889542),(95,1703885825068828578298268649308164),(96,729669461565677620),(99,1144013822027341973),(101,10920936402532599906329),(105,70126147105811483663212678),(107,119989614136321549866778630),(108,73752444949314405024374917),(114,7822230225905956069522),(122,6288235307460345269194200354848786),(123,13134550210374361784388),(124,55616491376532992417751176),(126,9076770979995400216723),(132,14429905047),(133,819742003801809042),(134,963857191877664914),(135,963870386419859607),(136,963870386419851410),(153,1148521271623327914),(155,1825580282690812405835944039596036),(157,974901),(160,544759813833350976848555909268),(162,8080516166485946712196),(163,860289793879400594),(168,15436521574),(173,103366307266588),(174,14831755317),(175,472949921383446610264605212812),(182,84628054148616846921859080),(183,113944505517479178828718100),(184,846786653429897554816321970198),(185,125357748199527),(187,9408897945562712072370),(193,9408965480865156489350),(194,12080095291),(196,1062975421309165769),(204,23575750731575332442341382),(205,10805813382),(206,113945243463828613737447460),(215,9003074083387409195077),(216,15237474508084322050083),(220,124806650699908),(221,619044377066954498346044547222),(222,5071211541164949221318197744296099),(229,94905178115550792137392154),(233,119988322805682997972582406),(239,9408947486809692741830),(249,4203851097823481878875399682963338270123171846),(254,10846928735012546469922),(255,126034501659974905484509220),(257,12215181474),(258,15436406946),(262,544759509646406076895413289100),(267,9076798002144061104275),(269,77077323003656810347806872),(271,812119194395164532798566768648),(274,140203504943294),(276,1022615545271150183461595570201),(278,103367511405016791560798230),(279,89464347758918368374235141),(280,332154474597802044738379554708617598042264),(291,1387141124380139545),(299,9408947467566427103388),(304,9408947486810095411413),(305,3984911083526131318804),(307,1004424227167240348),(312,846777897163456660),(313,1098981675453816996),(314,8449455563656137965612),(317,11437445230550093021225),(322,1396149973036613654),(324,1031448024021803206),(326,15436284006),(327,855785096552431766),(330,1107986675685277831),(331,1062977070777794724),(332,126033911292098154500366356),(341,140202833797307),(342,257522056942775521245957267492),(345,1148545463832068286),(346,631420149132809438717791150227),(347,77077286146198008965292202),(350,65289927187904619238072468),(367,9003002018100078125204),(370,12819325062),(376,312047590842565923119336593055264938762440680434352132),(377,1148555359033942150),(380,846777895754064009),(382,84628054247696038992486420),(383,15435874365),(387,25692736069540179337207812),(388,26297272802366881379311641),(389,887298196832829572),(390,109412279795844),(391,950348591616016516),(392,1022406185653944452),(395,2150185509078721673959301611405318),(397,140204578537530),(398,32644797613785567904186404),(400,107598235323386772274356229),(401,11953868503918762827780),(402,11953940561512800755716),(403,11953940565911115702276),(411,84628054184644544429211665),(412,1026932878649893001),(413,1026937276964839561),(416,179226167279687),(417,179227241021511),(418,179227241136199),(420,14362935495),(421,15436677319),(422,15436792007),(429,8781713156154645340357),(430,604186074354943536047626813640),(431,74357535124988017411506326),(446,14942340130748496445506),(447,9261373532570748764310),(450,77077323008161509486805144),(451,77077212341178725563400278),(453,128657491853447),(457,812120101274010199155186147398),(461,140203505017015),(464,604184865318429938479321612420),(467,6936696433977169444996),(474,7859159753297432559773),(475,4353918045686252249124),(476,117110270763165),(477,12215214247),(483,15237560108916392214578),(495,9224371956933029175443),(496,75566940623005555088785586),(504,102762421305909871135760404),(506,8560320693827207323812),(511,990910679573102740),(515,107598235323379625314517013),(522,122610110759111),(526,999917878962077846),(527,9408947483511224983702),(528,3300651859808483069471864088856859972223434756),(529,12482740282),(556,103367511427536988922372166),(557,1053965472939810973),(559,124826092304153396034289690),(564,32644834507274264206811172),(569,1022641234502095135462077472788),(574,262471399174598936929398964252),(582,1148521271623303338),(583,123160135106716),(586,140203706269886),(588,192420910940190),(592,9408875429215654625430),(598,1008928926708973726),(599,1144036915530088606),(600,267425577109543161499457191961),(603,140202632421566),(604,140204511518854),(612,250093812170447533423001124868),(613,3984965149813752881188),(616,14905446649199623692322),(620,1148547113099509926),(621,604184563013161039129321316486),(622,2474711493702446693361194245783597),(623,1053968771944571042),(628,69521351654647505011228717),(632,31133566426172603503026196),(637,1693418336983523369),(640,3088727),(649,1148541614467653766),(650,1148548762434330822),(651,1148545463832297638),(652,1071984270166769830),(654,1148545463832068278),(659,463926289976598566),(671,15033950391),(675,1071982619355881673),(676,1039906509295987820911399493677),(678,102816686514310),(681,13134563722822712401961),(689,11437445230550092947478),(691,201218077835310),(703,7969961814379738636420),(712,15790962431127678763058),(737,13208364209366676987945),(751,3837314614587719729177),(756,1130529414847176891),(762,77078282238853341443973270),(767,140202968072382),(768,6087957026260692312102),(769,14351864145614343290884),(770,14499438098204019703812),(771,269902968788186869195566759980),(772,14647012050793696116740),(773,3456776133339972999802994985281808532812906500),(774,116561655046169),(775,14610172612439680614406),(776,15089733908562725355524),(777,2211005499581592104553054684184582),(778,102762089264516543759458309),(779,31435797948646748888268820),(780,93393504530379917767442468),(781,3481897),(782,3514709),(783,3547417),(784,1531271707766267924),(786,1148546010433642630),(787,14462598659850004201478),(788,9408681751889541742758),(789,14794640053176776130566),(790,3088713),(791,886458763938104537794700689430),(792,3481959),(796,2393542227302386202213211216969736),(797,12819292294),(798,75566940623001156840734867),(799,3514649),(800,36876037982439517922369577),(801,9076766462650938220691),(802,3547421),(803,770025001708277362223801901076),(804,3514697),(807,130307497607301),(810,169328750534692),(811,3547433),(812,9002857885867424587923),(813,851283146124476444),(814,126450682798125),(816,12483543098),(817,8191327264457341984921),(820,113944653095951862753304596),(821,8560284664479895593158),(825,3547447),(826,3383611),(827,3416379),(832,23576378033472625478598662),(833,1053962173263822902),(834,269896318663066720822047588356),(835,3252549),(839,3285319),(841,3514711),(842,3219821),(843,881506399244266231986502672420),(844,14499618272979467206722),(845,14610298737421724516418),(846,10920940890739064381445),(847,89070240825423),(848,15053034105989635784749),(850,1148553159742546110),(851,3449173),(852,2190757759251544686370865824809028),(853,995415378645057565),(855,12544200349122673451028),(858,1053962173263970376),(859,31435871731112846156939289),(860,89070240825388),(861,1693418337990279241),(862,8486529183691675041880),(863,9408970000958800429108),(866,139648849559684),(867,8486529183691675041897),(868,729668911339962396),(869,3969676942344038108338286388849259079765377028),(870,1099008066954502308),(871,66498447197154128499548308),(872,9003056068993060470853),(873,729669461565677652),(875,3383655),(877,3449191),(878,15384980920973775839252),(881,6896549158288252876688639224676437),(882,7932955736791659724953),(883,1031447472118210706),(887,819744202422255670),(889,89070643503128),(890,51512574844283072868559668243350306854),(891,954852191243370580),(892,12617996332616766644249),(893,128657491853356),(894,1396149973036736534),(897,11363464594522804396052),(898,9002979499001893167261),(899,113945095817803035383988232),(902,990909029164671124),(903,1130522268021588116),(905,3416445),(906,1148547112696791174),(908,11437373172956055093273),(910,8707894651364685938852),(914,1148521271623303322),(923,140204511649951),(925,12544200349672429264915),(930,1144006124372000887),(932,73752592523266994969149581),(950,983017480915911197966488092676),(953,9002835366218879410324),(966,7933059316282608001171),(969,968375087236694163),(981,8449599696438547857609),(984,99516809453721),(995,986391134744920196),(998,815240603533221912),(1008,619044377030187124733630783666),(1011,1053962173263806516),(1020,67103352950441143751065734),(1023,571997517122971441599870042246),(1030,140203505017022),(1033,9002970478057132277913),(1041,123158725328985),(1043,117661167190105),(1045,139651399745625),(1047,900819991233503286),(1049,25691703047370651400871958),(1051,123159664853081),(1053,7895936130260004798553),(1055,1130524467246309524),(1057,125347882704933),(1065,9408947464267556602022),(1067,7859159751647963676829),(1072,846786653983331405525146026057),(1074,123615100264523036400721926),(1090,15302656105),(1091,123159665246297),(1093,886458763938104537795170590761),(1095,3416373),(1096,3088693),(1097,227807566732857313112659238932),(1098,3449141),(1100,228706338275416),(1101,17114325126),(1102,2150158270771006118228631549427716),(1103,3416405),(1104,1387141674270367764),(1105,777463219196379063835288641562),(1106,3481957),(1107,32644797613770723155132457),(1108,1582191373794258791636246970105860),(1109,15302172819),(1110,3383607),(1111,33249445000048514215288873),(1112,3088695),(1113,169328750534676),(1114,1099007517265797284),(1115,9002857885867424759829),(1116,169882466189400),(1117,1711498158716715068),(1119,11363649245956354228269),(1120,9076793500193768792262),(1121,18112881625598445728196437345271070724),(1122,11363464594523139973161),(1123,3813588059175486948345042339932361803157258244),(1124,732934256550516730919565729830),(1125,15436677225),(1126,9003002018649833939091),(1127,250090185208498722006635028500),(1128,2793753),(1129,217895582830901704302031716372),(1130,9076798002144061595846),(1131,3547445),(1132,10920927395333613625352),(1134,886400735498763035597200613417),(1135,1148521271421829254),(1136,197370256883800),(1137,3449209),(1138,959370087072440467),(1139,9076770979996407218326),(1140,129207650459804),(1141,2150158270771006118235229424582662),(1144,10805780520),(1145,3837386668333332799529),(1146,837758600931737658),(1147,567045152502920110435027959940),(1149,1603338098971279396),(1150,468424944620576788),(1151,13909241395078958186516),(1152,187474652233816),(1153,1098981675319369875),(1154,9002857885867424555155),(1155,12544177830023884120084),(1156,1531271707766587412),(1157,9003002020299303198868),(1158,1031427681110368419),(1159,89464347821972611783745544),(1160,3416421),(1161,113945612353666944493731862),(1162,12819112070),(1163,954846687443263509),(1164,1396149973036736550),(1165,140204511649975),(1166,3726638649896664899604),(1167,3726638666390681452564),(1168,8560320698775009566884),(1169,57430913249740898260172950),(1170,9002984002600916123795),(1171,3088681),(1172,9408668240540568117401),(1173,9003074085041173471428),(1174,1031445275377049801),(1175,1107988325019869334),(1176,9408965512753342562463),(1177,1013430875927609497),(1178,1148520721666203798),(1179,77078097798434753948926102),(1181,1148519072331612310),(1182,1062977070777671843),(1183,8707908163813708046537),(1184,9002970490152766570589),(1185,11437661434118532382758),(1186,32644834507276463230066724),(1187,302090013829781198936836644889),(1188,604185469892033728732838142116),(1189,846815067318801235305653002262),(1190,124824837894019089818902553),(1191,1603340847884836900),(1192,25234210844),(1193,140203236565190),(1194,71335183677956398759051412),(1195,1148544911861596326),(1196,8560248627436069265541),(1197,8449581680390569140357),(1198,1099007517265797316),(1199,1148553160883445979),(1200,1040432131183157382),(1201,46527969874944918816594938571400577032),(1202,1148520721598955670),(1204,10469818396),(1205,13423124617),(1206,1148555359906701527),(1207,1040457422299799716),(1208,73752924596188818204934349),(1209,1098981125765111972),(1210,995382389537726610),(1211,604181237950562666751395528793),(1212,1126003273486491802),(1213,3383639),(1214,11363577188362316185625),(1215,3837319117087701352484),(1216,1148555360376570046),(1217,8523427204579471048866),(1218,102816619397148),(1219,89464311009554755215458312),(1220,10920940922625841242148),(1221,10920936417926702243876),(1222,1040457422434017446),(1223,7932928714643804045465),(1224,1387141124380270633),(1227,119859250946199),(1228,11437512782895236112425),(1229,206715098931273),(1230,60453338465720667601051796),(1231,17047535735),(1232,84628054328766330044620820),(1233,84627943648301887787311124),(1234,1148541614467752093),(1235,995415378645098652),(1236,1032473428561955796012945842181),(1237,8449581680390435315910),(1238,3984960646211910836260),(1239,17047142519),(1240,73753109104167449840394373),(1241,31133566426172603503026198),(1242,8486533722480171057257),(1244,140195182403647),(1245,99139185693987378546917384),(1246,8449622213886928822429),(1247,42374132442590650273090883088098410644),(1248,217895582757038166813528195080),(1249,3726638652645578285097),(1250,1582191373794443236556237485244420),(1251,1387138925357015076),(1252,12544339963460102823956),(1253,255045572327589054522597621764),(1255,828761848245624980),(1256,65289853454972069885542548),(1257,4949474985118853765101300158201990),(1258,386269332112014665571836854288),(1259,1108014716520554662),(1260,11437512780696078565398),(1261,1040432681274597526),(1262,604182447134690762501706154132),(1263,129208120172745),(1264,1013431975707672733),(1265,77078245471474781429055651),(1266,1148545463832297670),(1267,89464348038150891455676424),(1268,84628054247692739853574152),(1269,66497856896837421186056339),(1270,16040419490),(1271,17046511689),(1272,881506399096678750456002289700),(1273,77078245363381793302241437),(1274,11363464595622852927529),(1275,9224444023324234522794),(1276,14362787959),(1277,1693476618616234069),(1278,123148859449381),(1279,1099004218328064201),(1280,13909331477518141374500),(1281,11363577188362316300313),(1282,55617340025843423485517960),(1283,8154447273364238590130),(1284,123159665344601),(1285,11437445230550093045801),(1286,15301255205),(1287,123155503587413),(1288,123158724812885),(1289,140200283185286),(1290,7932955736791659724959),(1291,70126147119328882098487448),(1292,117657945448533),(1293,12550643756),(1294,1693418337855938585),(1295,12819292204),(1296,1112518865702125732),(1297,93696104843578564000661529),(1298,7932951233192032354454),(1299,8781695141208057897161),(1300,9408852908468806017184),(1301,140204511682743),(1302,3984960646214125461545),(1303,163285396422744),(1304,123709823721625),(1306,1582191373794258791633498526580740),(1307,8377266591295115344888902369820697),(1308,589409938217299365422155652669928464654344),(1309,66498447197149730050310276),(1311,631423777976407215946939539619),(1312,13208332683067693391913),(1313,963857191877664917),(1314,1053967671761666148),(1315,10330856806740603904008),(1316,11437512780695071825939),(1317,107598382910851810972770345),(1319,484611276921322505942374067002431190147108),(1320,9003074084491283243209),(1321,128657491853352),(1322,10920940903933203914757),(1323,102762716471831098466869268),(1324,102266795630643),(1325,1098981675453816980),(1326,89464347903035205851840537),(1327,815240603533221972),(1328,1333122667058085893),(1330,11363577188362718978073),(1331,1013431976714641568),(1332,1693418338057379913),(1333,84628054184644544429195281),(1334,1531271707766267929),(1336,1148553157192097958),(1337,140200014946470),(1338,11437512782895235981337),(1339,1333122667058061320),(1340,9003074083389556687011),(1341,7261909810680061145035885890830374),(1342,9408852908468738850976),(1343,10920940896236891086883),(1344,65968943141580608564024184946141839366),(1345,846777347407609990),(1346,9408938480160462266546),(1347,1148555359906619582),(1348,564532698138107373520033136656),(1349,7971828801270361396126752725704710),(1350,99517815881782),(1351,1008905833206161436),(1352,103915995889692),(1353,67703757013528611200942096),(1354,1531273906991308868),(1355,11437445230550361497641),(1356,128657894621388),(1357,567041827846105093127747567750),(1358,140204243247326),(1359,59489889687644719326815724927050891286),(1360,10920972448372451778596),(1361,103907338846236),(1362,84628054184646193965113349),(1363,77077581321130277935431752),(1364,1040454672580264008),(1365,1144035262369284168),(1366,140203705229375),(1367,66498484131187316948705428),(1368,1062977070777917636),(1369,4353900024137964109860),(1370,703177749821822150881258446868),(1371,8449424028012110823468),(1372,9408695264887715373203),(1373,999917878962077875),(1374,9408879935014439674046),(1375,302087898578554266211039158313),(1376,10920940922625841242120),(1377,10920936402533539455001),(1378,968391031162069145),(1379,67404551139950653372268684),(1380,604185469892033728732838142157),(1381,70126147119328882098208916),(1382,14499438109751106387972),(1383,7969894260933808824470),(1384,9408852907919050186912),(1385,140203706245335),(1386,1013428677710028960),(1387,4949472510447811757483962417119432),(1388,604183656060523895077528502472),(1389,9003002018649834405957),(1390,8707854107422362206348),(1391,212947450041573385342862540804),(1393,544758907139085341769740632196),(1394,9003002018649834152084),(1395,304564685535939171768556896278),(1396,8707908163812835106949),(1397,12618536781614682906631),(1398,767558491469035524589785260057),(1399,11990680904179520684036),(1400,886400735498763035597200875593),(1401,604186074354943536047022768328),(1402,113945612425733335698653254),(1403,77078097897524392185446578),(1404,1022571721747150195846537592854),(1405,9003002018649968648388),(1406,103367511432038939215175750),(1407,609131789255712101706524459157),(1408,1040435979809480854),(1409,110627633467188045274226724),(1410,130857454854279),(1411,9113790569483148492948),(1412,118780098020886115820675078),(1413,15237542083521692524594),(1414,266421884509147857416894484222657335166379216836018180),(1415,1053966022695166087),(1417,465521675725584822268471689356),(1419,126034501605924562660786236),(1420,1391671665398423588),(1421,196270745256024),(1422,3837337146331765317661),(1423,113945612425733335698423846),(1424,226506308231241),(1425,3837337146331765121049),(1426,35667296643782474791059492),(1427,40546159957512831434937174097583816868),(1428,3837319117087835594788),(1429,819684822552518693),(1430,4949472509238775234879745149796489),(1431,139650460254269),(1432,292185284589678529463749853209),(1433,7969822190145161576581),(1434,71335072925416768129892485),(1435,103367511405016790553763859),(1436,99139628415845147576139784),(1437,8117526769666905841817),(1438,17046151221),(1439,9408852908468738457753),(1440,1098978926540333204),(1441,604183655912936430039031128212),(1442,77078245480485829914345686),(1443,968375087236792454),(1444,1107988325019869350),(1445,1112518865903722660),(1447,139653681987788),(1448,3800421132487614603289),(1450,15237433991083522973721),(1451,15436439719),(1452,9076653868811560362134),(1453,8080529691580627828893),(1454,7859146241398971539605),(1455,231455117344856),(1456,584376917811004681323682136212),(1457,12544200351321898524692),(1458,1148544910854660230),(1460,1396170314471628838),(1461,140204578537635),(1462,103371385505016089722675270),(1463,9408938482908637126819),(1464,93696104699460626340290579),(1465,9076770979996407218199),(1466,1148555909393907752),(1467,12215181477),(1468,1603338098971090985),(1470,1148555358362853510),(1471,99139185693987378546917393),(1472,73752924434039987816833157),(1473,1148547662855405769),(1474,8449428540408032542774),(1475,1031423831544315944),(1476,1148555359436939479),(1477,140203236450505),(1478,702590681880928277),(1479,1026930671908069420),(1480,1053968771273293926),(1481,8634058128326315778182),(1482,1053968221517553861),(1483,77077581330138583145037989),(1485,8634058123377103904930),(1486,8191327264457341788313),(1487,125357748199465),(1488,10256772556582583205911),(1489,1148541063771504726),(1490,13221601412),(1491,9002839869818506780819),(1493,7951551351285401217082552576704534),(1494,1144013822027309205),(1495,8449455563656138006661),(1496,76775239001092608731848850),(1497,124826092412243085223149587),(1498,84628054382809525573066757),(1499,9224227824150620053674),(1500,815249949717463084),(1501,1333105624627839001),(1502,999917878961954963),(1503,1531274456680013844),(1504,13134568225872583958569),(1505,12618036868861838139465),(1506,13208400242012188368963),(1508,11363577188362450542617),(1510,1387155418501259283),(1511,8052879203663402824204893942857734),(1513,887299847174111366),(1514,69521499733066483058941977),(1515,1008923426667380885),(1516,3837386693624382169126),(1517,604185469892033728733240836309),(1518,959369537115160733),(1519,73752334255336414770339988),(1520,2211005499581592100043406937473028),(1521,569517102317941753621516615705),(1522,11437373172956323569689),(1523,66498188942734347585355909),(1524,851283137400242204),(1525,484579372508107798630940965591815636959236),(1527,1107989974220185766),(1528,13208332681419566948390),(1529,9076653869361651818659),(1530,68009936495060139323367560),(1531,463926292862312489),(1532,69823915650907828718575762),(1533,5172623589183392022859874540232836),(1534,8449559144797226287238),(1535,15975335271530030768136),(1536,9408947490108965699750),(1537,1148544913740710054),(1538,31434764804860238193000473),(1541,1785032802502925514603269586100244),(1542,1387164214527172653),(1543,8117526758669373644940),(1544,529902413682989954691817087001),(1545,23575750731575332442284038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446916,get4 s2446916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9922a5c1cd12fd 0x13ec38588d705fe 0x1fc409d87bb039a 0x28c217fc42902a2) (w 0x199c30e8bbf08de 0x992214c28d10f6 0x1eec0e684290cba 0x5443f882ff109a)) (q (w 0x2e4444d871485ff 0x1d644418ad115aa 0xa3443d844b034e 0xbfe17f886d0853) (w 0x220c2e482611451 0xa3443d8445034e 0x57459f888284c3 0xa340d381510fe2))) (q (q (w 0x10d427d428d90f6 0x984146886c8cbb 0x13a2130c2ff10ea 0x220c509881d0476) (w 0x21b405c879d0eb2 0x1fc416482610852 0x10a4436815d02a2 0x5463eb81510fe2)) (q (w 0x58c52f83090f99 0x1d344d2875c84c3 0x1d72146c8ad0e32 0x114039866112ca) (w 0x128217fc7350086 0x1d4436282eb12ae 0x3400180430016 0xc2639a8047008a)))) (q (q (q (w 0xa7c14782eb0eb9 0x2a3414d82948853 0x1ca214ac7350006 0x10c21444e98a56) (w 0x73435c4429808a 0x544394852b12fe 0x20ec36282eb12ae 0x1cc411d82bf0852)) (q (w 0xc0058309052a 0x1cd40238045001a 0x172c3ae429585fe 0xb3a14ac735052a) (w 0x15c4f342cf8cf6 0xc262e4842485ff 0x1cc406082a10245 0x68c020800d0086))) (q (q (w 0xf2c184874c8183 0xc2602380430792 0x11c02083c506cd 0xb3e30482ce8853) (w 0x9ec0fb89b90a21 0x254c0a8833f1786 0x1ca2330c295008e 0x3415086f315da)) (q (w 0xa845fa467b852a 0x11c45b1468d834e 0x464609811a8e2b 0x1af238dc743006e) (w 0x17ec4ab857709ee 0xb9c2d6859b0b46 0xc00585e5091a 0xb4c0238045001a))))) (q (q (q (q (w 0xe8c26184270eba 0x5a403483a9073a 0x34111800305a6 0x7342958b28873b) (w 0x1af60a887290747 0x1cd614a804712a6 0x1cd43aa89c30e51 0x58c21382d70e62)) (q (w 0xe041e1814d0986 0x23d4161829500e6 0x34001800b0d8a 0x171c2b6895e8e6b) (w 0x109c39886bd0eaf 0x127458984bd05ae 0x1b1439a838b00d2 0x1cb414a80730586))) (q (q (w 0xc005839d11ea 0x1a4106439d801a 0xe0c03980030016 0x1d62106c39d0712) (w 0x233c4cd875512a6 0x2cfc499874d0e7e 0x26c023800d0da6 0xe7614a81a5041a)) (q (w 0x20ec16e80ef0e35 0x29d410d828d0e9a 0x1c041ce86f301c6 0x199c44788ad0c7e) (w 0xb5c39888a10cbe 0x2c47a82410d8a 0x9f4023800d0006 0x26c0a782950b7e)))) (q (q (q (w 0xb4c15c81a5041a 0x1504122807081c7 0x2acc33d847708e2 0x20ec32388fd0446) (w 0x30452f81330f9a 0x7dc29588f30e62 0xc044ab81510e52 0x1b1415582e70e9a)) (q (w 0xdc00680030016 0x11c02287390e86 0x26c0a782950b7e 0x1cb407181a5041a) (w 0x86e0f985d28267 0xa8c5a8852b14be 0x4840a886f30e52 0x1ce401b830112ae))) (q (q (w 0x16fc13e8047008a 0x23d412080e3041a 0x29f43a682950266 0x34001800b0d8a) (w 0x4860d284c3084e 0x1ca4130854b0e61 0xb6c2fb857d0a42 0xea43a684270242)) (q (w 0x27840b28a7d0986 0x1cc1c5814d0786 0xa5412080e3034a 0x1cb409988f50586) (w 0x34001800b0d8a 0xa9c5af86788243 0x83614a82410b7e 0x834111c2db096d)))))) (q (q (q (q (q (w 0x109c39f812f0a52 0x12fc533815102ca 0x12743ab8069097a 0x176c07181a50702) (w 0x1cb409988f50586 0x34001800b0d8a 0x5941c18068841b 0x4cc106814d0242)) (q (w 0x69403980030016 0x8a459040e381c6 0xb9c11241218872 0x1be437184971626) (w 0x1bfc380897b113e 0x694237829500e6 0x15ac4b6874d05ae 0x30437980690bc2))) (q (q (w 0x121c37b815d0e62 0x2c3c006800b0d8a 0x4ce07184890006 0x1b1c0a6c55f0af9) (w 0xf1409985d30a42 0x10e43a681210e7e 0x15ac379815112da 0x1b1406085e109b2)) (q (w 0x2c3c24386f702ba 0x34001800b01c6 0xa542df8047008a 0x1b1c2b68b048183) (w 0x2c060801481c7 0x38a060c00d0006 0x34001800b0a42 0x22fc0ed8b1881c7)))) (q (q (q (w 0x2f0439441218472 0x10bc50084fa8267 0x1d3439f81d1098a 0x14ec3aa80e30a3e) (w 0x171c2b6851d1712 0x9f4023804512a6 0x2c36282950b7e 0x5963a8800d0006)) (q (w 0x11c21383851075 0x2c362829504fa 0x6963a8800d0006 0x3002106c42f0e99) (w 0x2c3628047008a 0x16742d2800d0006 0x156458d813284c3 0xa542df875501c6))) (q (q (w 0x34001800b0d8a 0x23d416d8a9681c7 0xa5402182ab0942 0x34001800b0d8a) (w 0x1bda021c1510ea2 0x1c842c6868d0cc2 0x16fc0208b5117e2 0x34001800b0d8a)) (q (w 0x10614a81f70ea2 0xa243798a6d0ded 0x1d34020873f1462 0x1ca41d187310086) (w 0x22b44bd86d7113e 0x38c2e986ff0e02 0x1d4414a85bf008e 0x3406086c9059a))))) (q (q (q (q (w 0x54427480030016 0x1cfc59f820c81c7 0x1b140d28a31034e 0x1d4400680030016) (w 0x15640b287288267 0x38c4a982610eaa 0xc00586c5008e 0x2c35c8133001a)) (q (w 0x1cb2071c00d0006 0x1cfc2ed82c5157e 0x14ec26288f50e52 0x1d5428c851f05ce) (w 0x254c2e3856d12ae 0x3043648047008a 0x34001800b0d8a 0x1d32022c0e308de))) (q (q (w 0x25ec36b80430082 0x1cfc4cd86ff115a 0x12141cc86f70a8e 0x1d4400680030016) (w 0x14ac479873101c6 0xa540fb85270eaa 0x1ca4396804502a2 0xbd417b88b68083)) (q (w 0xe1c24a85a311fa 0x11fc230895f0dee 0x34001800b0d8a 0x16d4071846f0ea2) (w 0x1cc40fb85270eaa 0x14ac396829511e6 0x10e02281510e52 0x11e12582d10e49)))) (q (q (q (w 0xe2c2f0855f13ed 0x149c3aa80410086 0x1cc4023822103ee 0x14ac396829511e6) (w 0x25d402281510e52 0x1b1403980c101c6 0x10600680030016 0x6fc021c4351565)) (q (w 0x1bdc21482970e7e 0xc0058485073e 0x38c3a885bf001a 0x7dc29387550a56) (w 0x1cb40228151052a 0x1042bb85750e52 0x2dc17887008267 0x10ac47e85d3014a))) (q (q (w 0x118437b83870612 0x4cc1c5845708fe 0x9042ed80410ad6 0x23cc398804711ea) (w 0x1cb439482cd0a56 0xa542df8743006e 0x3400186c50d92 0x38c4ba846f0ea2)) (q (w 0x54403980c10016 0x17945434003808a 0x14dc0a8400b85ce 0xde281834a801b) (w 0x542020c5030699 0x140c26f404589a6 0x1ce2b68150808f 0x542060c51b02a1))))))) (q (q (q (q (q (q (w 0x147c0a840e38a32 0x59628182048267 0x5420d2c53b02a1 0x173c0a842058a72) (w 0x8862e68150841b 0x542130c5c702a1 0x15bc0a8428d8ad2 0xaae1a38150852b)) (q (w 0x542100c20102a1 0x25bc0a842f1931a 0xd1e4f281508613 0x232a1a5c9e302a1) (w 0x293c0a8434d8a06 0xe1652881508707 0x5421c3caa902a1 0x254c0a8438b92c2))) (q (q (w 0xe8e55e8150873b 0x542214c73702a1 0x275c0a8449d8d9a 0x12de4ef81508943) (w 0x542269c98302a1 0xacc0a844d99602 0x137e28e81508567 0x542274ca2702a1)) (q (w 0x2dbc0a845158a2a 0x146e2818b568a33 0x54228ec91b02a1 0x2d940a8451f9716) (w 0x14de5c181508a4f 0x54229cc92b02a1 0x20340a8439b8736 0x152e281899e8a77)))) (q (q (q (w 0x6ea2b4c9db02a1 0x1ffc0a841bb8a06 0x136e26d81508adb 0x2f522b7c50317c5) (w 0x140c1af45c78a06 0x145e28b815086bf 0x5422e6caf702a1 0x300c0a845cf97f2)) (q (w 0x5465cb81508bef 0x17ca281c5031369 0xb2c45046619392 0x10fc20d46678156) (w 0x19ee29a8c048cf3 0xaee15d823b039a 0x29ac02b84210235 0x1c0a210c6570c3e))) (q (q (w 0x10e42e942c7858e 0x40c14f8b328d1b 0x7441db46bd8afe 0x1b1e21786ba876f) (w 0x23da03ac00300e9 0xc17246c98006 0x1b360018a1285cb 0x2452369c0031135)) (q (w 0xc31d46e38006 0x1bce00187f88c77 0xc42187c003061d 0xc18543118006) (w 0x1c0e00187c68617 0x2a0a0a2c0030289 0xc54d471b8006 0xe2e001838a8e43))))) (q (q (q (q (w 0x18920cdc0030335 0xc5a346258006 0x1ca60018ae28e4b 0x149a396c00311bd) (w 0xc5be45278006 0x60e00181828e63 0x15b239ac00313a5 0xc26d456d8006)) (q (w 0xbce00182f289b7 0x2e4a39bc00317a5 0xc5fe47398006 0x144e00185128e7f) (w 0x12e2069c00301a5 0xc2a644b98006 0x15362db88128007 0x1d0e1ea82210b61))) (q (q (w 0x1d36180817f00e9 0x1d464bd86d7153d 0x46a3aac0d505bd 0x3fc14740eb81d6) (w 0x3429e89fa851f 0x1d664ff8a988eaf 0xa7c3aec63b0601 0x1e7617282b08efb)) (q (w 0x47c08d81971389 0x1f1e19e850a8f77 0x11a4279842715b5 0x1f5e49880748f9b) (w 0xcb422a47f18da6 0x1cc2fc47f9880a 0x202622082bc8fff 0x2e02406c8ff0ba5)))) (q (q (q (w 0x1d2409c29d0492 0x3242b6481d833e 0x93c00a45cf8b9e 0xb0c3e94839849a) (w 0x213623c84dc9077 0x21f242dc0ff159d 0x1cc2fd485f8da6 0xfd4202486d84c2)) (q (w 0xfd62d9832d1596 0x2e542b0848b16c1 0x23143db448b9532 0x1f4c164866d111e) (w 0x11428b48758472 0x169c3e6487b801a 0x11bc2fd88690b2a 0x13cc30c885f07d2))) (q (q (w 0x21e444285591386 0x21f4130807310f6 0x27d413d8665114a 0x1f4c16487b7039a) (w 0x21d448c81ed0472 0x221c2e4887c8c33 0xb242ac81208f9b 0xc4626b83108243)) (q (w 0x16542d383fd10d1 0x21b418983e908de 0x156409084f3055a 0x21f433288a5039a) (w 0x223c38085d3084e 0xfa609d82c913ea 0x1f344348b730515 0x1d5c0fb8037110e)))))) (q (q (q (q (q (w 0xfa443c800d0a7a 0x4ec29085d3084e 0x1c0432f88ad0472 0x199616489f5111e) (w 0x21f23e6c52b11e5 0x1f342158435154e 0x21f242fc2db0cca 0x98c0f488190a32)) (q (w 0x100c237809b0062 0x157c54c83d70f56 0xc240c489ff0a9e 0x1140e6825b065a) (w 0x21a42d984270f9a 0xc63e9861910be 0x1cc29d8ad317b5 0x16cc018888710fa))) (q (q (w 0x1f34022885f10d2 0x1f4c30c82db0cca 0x16542f187588063 0x21f443682638a76) (w 0x11401884fb1092 0x223c380813b0f9a 0x186416d82c913ea 0x22141f440318fa6)) (q (w 0x186416d803110f2 0x2a1a018c7b70fa6 0xfa643e856b0bc2 0x122a2b3c2350acd) (w 0x1b343cc46198906 0x99440c80ab0ccb 0x1d660e682c91322 0x212402282630a39)))) (q (q (q (w 0x174c27d88850a56 0xbac3ac888f0e02 0x4ec3e987b710fa 0x98e3bc8031100a) (w 0x21f42f985d50e61 0x2c6428f473188de 0x21e42ac887d0eb2 0x6e23acc7b7039a)) (q (w 0x153c0c4829715d2 0x99444a87170e62 0x24b42d984030136 0x7343ac853d065a) (w 0x208c43483d50f6e 0x98c2138a0f106e 0x20143e982c904b6 0x18a20dcc7790062))) (q (q (w 0x163440c850f03da 0x1b5c4bf8655046e 0x174c38588d70dfe 0x221c19f89fd0276) (w 0x212429482c910e2 0x8ec4fe897e84c7 0x24d44348819086a 0xb241318103158a)) (q (w 0x1f4c4248529006e 0xa7c01888050372 0x98e0dc8031100a 0x18a42fe851b056d) (w 0xade2e582510bca 0xcb449f89590d91 0x153c2ac88790a7a 0x2fcc4ac81e88a37))))) (q (q (q (q (w 0x229c43c853d01a6 0x25fc2138a090a36 0x14ac15b88190476 0xa7c17587b7039a) (w 0x6e43e982c904b6 0x98c01888050b96 0x26c42bf40d38082 0x2d641f485ad0b36)) (q (w 0x111c081841f05d6 0x303440c42b78b96 0xa7c36a893511ae 0x76c29184c709de) (w 0x40c15b88790ab2 0x20143e9826301a6 0x201429381b90062 0xc643e81b90062))) (q (q (w 0xa74124893b10f9 0x21f2069c0310fda 0x3fc03a41b98a3a 0x21a2069c0d304c7) (w 0xade23784790eaa 0x2062223c39f0921 0x1f4c16182cd0cca 0xb5c396451b90fa)) (q (w 0x1fb443e82a10346 0x2ddc27c45278062 0x1d22bfc87b008a 0x18a62f184298852) (w 0x199602289ff1532 0x158454c8ad30691 0xd1c2bf855f0cca 0xfa21a3c04500e6)))) (q (q (q (w 0x79c03343e98da6 0x1584195829715ba 0x11b4173814680cf 0x129c1ed85fd042e) (w 0xfa40338a990bc6 0x21242138a090b92 0xd1c295899b0ba6 0x16fc434848f0eae)) (q (w 0x34c40287b710fa 0x51e01887ed0b6a 0xcb441c878d110d 0x100c4ad84670dce) (w 0x16d421384010e42 0x11342b6421787ae 0x13ec2e988490a56 0x2334223840288cf))) (q (q (w 0x111e39086e707b2 0x51c2338427042e 0x34c40287b70b7e 0x1fb42da85270542) (w 0x16d422342178062 0x1594556840c888f 0x2fc4288858b16d2 0x14d41ce81f7067e)) (q (w 0x110442488710692 0x16fc2238427089a 0x17fc4648494888f 0x129e255807488cf) (w 0x2062398c5b508ce 0xb6c173827b0482 0x1cc60fb87310eab 0x2a621a3c00d068d)))))))) (q (q (q (q (q (q (q (w 0xfb4033831312ba 0x21c422883cb0a7a 0x227c38586570e62 0x16d41a3852b0e02) (w 0x111c4348479091e 0x1bfc456897b0dae 0x21f43db82a1042e 0xc43f680d3100a)) (q (w 0x2fc2228c5270f32 0x19c27b8849098a 0x16d44ae8a990ac2 0x119a398c0310fda) (w 0x2fc424b8b6905b6 0x1cc429e88491786 0x21f41e583ed0626 0x34c40281f70b6a))) (q (q (w 0x11e401887ed0a56 0x16bc37a47318f32 0x3f43738277046e 0x2a6207ec5b50b7e) (w 0x19e29e806707d2 0x21c42e480fd006e 0x1c2c32b84510e62 0xd1c0fb8701113e)) (q (w 0x111c24788690b6a 0x1bfc456897b0dae 0x21f43db82a1042e 0xc43f680d3100a) (w 0x19c50840fd8a4e 0x21a424780fd1412 0x21f40698805088e 0x1fb429382a10f6e)))) (q (q (q (w 0x1b5c4bd88ad0062 0x1d2033c2170dfe 0x1d5423380fd8952 0xd1c0fb852b00ce) (w 0x1bfc38588ad0cae 0x1edc43e85b5042e 0xc43f680d3100a 0x34c4d6880480cf)) (q (w 0x19c43c81d10ab2 0x67210bc7d30f6e 0x109c25685d3056e 0xa840918129033e) (w 0xadc0d283488253 0x6cc0ff85170266 0xa410881eb0ca6 0xa2c07381290092))) (q (q (w 0x1564442851b0b7e 0x1edc033887903a2 0x1cc24a82610fa6 0x16a413b85e30b4a) (w 0x165429387990542 0x21b42f288190482 0x21f401887ed042e 0x21a2094c0d3100a)) (q (w 0x212420a83b71686 0x7b428b8133034a 0x16542d382770252 0x21b424a85a50b52) (w 0x1edc06988050b7e 0x19c43c85590542 0x85c03982610fa6 0x1b4c01887ed10fa))))) (q (q (q (q (w 0x109c1ff412990fa 0x11e42e9831310d2 0x7fc37f84f308de 0x4a433688ad1222) (w 0x21e4442855903a2 0x1edc293879900ce 0x34c40285bf0fa6 0xb4440c40678a36)) (q (w 0x2c2a094c5f30bb6 0xedc3db41338482 0x34c40285bf1092 0x1fb403380d510d2) (w 0x67e3e985590062 0x19042b285d50bf5 0x172428f88af0eaa 0x23f40ff88710cda))) (q (q (w 0x20143db888503a2 0x26c28d887d01a6 0x21a4066879908f2 0xc43f6806701aa) (w 0x67c3e9855909c2 0x2dac0de85f8833f 0x1cc2b083a109d2 0x98424e800d10f6)) (q (w 0x16d441c80d510fa 0x67c43c84d70dce 0x19c06880c3002a 0x51a0dec0310fda) (w 0x2a145048b170e02 0x22d400983130a9e 0x14f44ff84fd127a 0x11e441c851b10fa)))) (q (q (q (w 0x35443480cd0f32 0x21e426b86e70b6a 0x3440618015033e 0x51e01887ed00ce) (w 0xfbc094808917c1 0x94120828b16c6 0x2064456889f0e26 0x25cc37f8701121a)) (q (w 0x1edc0fb87570542 0x51c42483a11422 0x1f4c42c88310e9e 0x146c06988050b7e) (w 0x3343cc84790136 0x16d40d480d510d2 0x67c43c84d70dce 0x19c06880c3002a))) (q (q (w 0x19e0de80310fda 0x226411846f12ed 0x3462db8bd704ed 0x24ec17584190929) (w 0x201403982490536 0x16fc43e839d10e2 0xc43f685bb0b7a 0x3bc2c4828a81a7)) (q (w 0x10fc23788710be6 0x21241968735080a 0x1b9c13482ff07b2 0x16dc0338779037e) (w 0x1c2c32b86ff115a 0x14ac0fb87010e26 0xfd20a3c0310fda 0x11bc56188490a7a)))))) (q (q (q (q (q (w 0x19c3bc82790252 0x195c01887ed0b6e 0x67e38087130e16 0x2124094832d1281) (w 0x51c17f83d911ca 0x19c3bc81bf0dce 0x1c4c38586570b6e 0xc43f6852b0e02)) (q (w 0x13fc2b884fc828f 0x16a441c85fb066a 0x51c0cf85ad0b46 0x34c3db83470eaa) (w 0x22b401887ed0b6e 0x1ca20a3c8050dfe 0x11bc1ec81070ff2 0x34409486e703ce))) (q (q (w 0x92414d8a5b1276 0x19c3808713028e 0xc43f68bd70b6e 0xd1c1cd8664820f) (w 0x13ec2e988490a56 0x16dc06987b7020e 0x21c2083c0310fda 0x16f424a870f082e)) (q (w 0xd42e980730a3a 0x1edc0f58885145a 0x24ec43c8bd70fa6 0x92414d80d105d6) (w 0x174a0cfc0310fda 0x67c40285bf110a 0x5c00a419f90fa 0x1a1c1a783d90646)))) (q (q (q (w 0xc4c34d89dd080a 0x154c237847b08ea 0x22140e881ff09e6 0x67c38089110f6e) (w 0x2164418810710f2 0xb342db83e300ce 0x1fb443e8bd70fa6 0x11c1c340158062)) (q (w 0x1ce441c88c1150a 0x23a4201832d065e 0x10cc4bb83d50b92 0x109c41b88230876) (w 0x1de45eb887d002a 0xc43f685b700ce 0x2dac25c4015829e 0xbb408540178652))) (q (q (w 0x1724352841f05d6 0x19e436c87c6808f 0x15942ea85f30e26 0x1b4c25384950bfa) (w 0x14dc2dd8523098e 0x11c24883c1074a 0x172400b83fd08de 0x109c41b882307aa)) (q (w 0xb340a785b700ce 0x1fb400a800f0fa6 0xdc03940178062 0x2d12023c41b092a) (w 0x41e2d383d507ae 0x212436a805717fd 0x1de4189873909e6 0x67e3e981d100ce))))) (q (q (q (q (w 0x6f6130820114e1 0x26642a984751525 0x24440ff8197032a 0x1bfc3808063115a) (w 0x6f440285bf0ba6 0x14645b58819071a 0x98403981070696 0x1edc44281d1145a)) (q (w 0x19c3bc88591062 0x9343e982cd0b6e 0x5c01887ed002a 0x21f200bc87d10f2) (w 0x19241aa833d073a 0x15c29a84fb0e12 0x212441187b70626 0x1de4006830909fa))) (q (q (w 0x1fb40f285b700ce 0x18e06984d70062 0x10820dec53d1241 0x51c4c3809b039e) (w 0x21f442c8831100a 0x1f4c16680630a06 0x13ec385865700ae 0x6f441187791092)) (q (w 0x19c00a81e509ae 0x1fb400b80d30f6e 0x291c13b40638062 0x187c031829b1276) (w 0x21f402b84fb0e16 0x9342db87790f6e 0x6f4411884901a6 0x5c00a81e509ae)))) (q (q (q (w 0x5603380310fda 0x13ec38586570195 0x19c3bc88491046 0x109c559401783ee) (w 0xa5c5eb81bf0806 0xcb429e8ab1127a 0x153c2db81f7002e 0x1f4c2ac887901a6)) (q (w 0x1fb400a87b70a56 0x59414840638062 0x167c43e82eb028f 0xa6c124854f0312) (w 0x21e40f28063100a 0x1fb43e980150ab2 0x26ec20141eb8062 0x1e4c4388455067e))) (q (q (w 0x195c324821103da 0x15c27d870b0e12 0xf640f588491046 0x6fc0f286e717ae) (w 0x156443c80d30b6e 0x14ac03387790fa6 0x201414d80150f6e 0x7ae01887ed00c6)) (q (w 0x39c19f8a2510e1 0x187c324811b06aa 0x15c27d870b0e12 0x6f418988491046) (w 0x9dc26b8a790136 0xa6c0f580d104e6 0x14ac03188050492 0x21e4069854f0b6e))))))) (q (q (q (q (q (q (w 0x543db87d30ab2 0xc43f680670ef2 0x1c2c32b8bba80c7 0x346424882309f6) (w 0x11424e8189037e 0x21e406987b700c6 0x1f4c00a854f0ab2 0x1fb42db80670ef2)) (q (w 0x3443bc40158062 0x18e0df87b700ce 0xcb44ae86190809 0x19c37383d900c6) (w 0xc43f680db0b6e 0xcd441c4063801a 0x34031885709fa 0xc43f685b7008a))) (q (q (w 0x16b40de801680c7 0x56c2df806310ae 0x1e6416b87b70772 0x5e01887ed002a) (w 0x62432b82ff1091 0x174c2af84d50e16 0x100c24184270916 0x16fc06d85b7080a)) (q (w 0x1fb429580670ef2 0x249c17f40d18062 0xcb4424882309f6 0x6fc37383d901a2) (w 0x1edc031852b002e 0xee416b815b0b7e 0xc43f680150f32 0x2fea00bc0670ef2)))) (q (q (q (w 0xf542e480d91072 0x212421388370e0a 0x21f43808a1d0ba6 0x16dc0df894f1222) (w 0xee416b815b0b7e 0x19c3bc80150f32 0x21e429187d30ab2 0x18e01887ed002e)) (q (w 0xb0c51680890c81 0x93440c87b70bb6 0x16dc031885717ba 0x543cc82d701b6) (w 0x156403380310fda 0x18e3e9801710f2 0x215c2d4842910f9 0x1fb400a879905ae))) (q (q (w 0x2262044c0630062 0x100c237842703fe 0x206439b883b080a 0x16dc2d7824b049a) (w 0xe040cf40d1837e 0x101401a830b147e 0x1cc08385cd08b6 0x1edc03185b704c2)) (q (w 0x22444288ab01a2 0x5c43c87d30ab2 0xee416b815b0b7e 0x1fb400a879901b6) (w 0x212200ac87d0062 0x340d2887909ba 0x1de421c87d30a42 0x251c1c3401780ce))))) (q (q (q (q (w 0x1f4c2ac853109ba 0x11e403387790872 0x92414d8276806b 0x145401a887880c7) (w 0xae40398017068e 0x206443e84790bb6 0xb5c3cc87b705a2 0xc43f6801510d2)) (q (w 0x1c543098660806b 0x1c4c53a899914d6 0x1c04456861f113e 0x14ac2e986ff0e16) (w 0x1d3c40285bf006a 0x10e43e988591062 0xb4440c82b90f6e 0x11e40338779015a))) (q (q (w 0xc43f682d70f32 0x12b201ac01510d2 0x12542f1818d0832 0x5c28e80898566) (w 0x2fcc148816500e6 0x172c175893b00c6 0x21f401a82490536 0x20643cc85db08f2)) (q (w 0x21a415c82d105ae 0xd601887ed002a 0x174c42481f31745 0x15640e884cb076e) (w 0x1d3c1a38879110a 0x21a421c87d31062 0x19c3bc87b7002a 0x7ca068c8050b7e)))) (q (q (q (w 0x34e2df84cb076e 0x296c06cc0d110f9 0x41e01887ed006a 0x18bc2b2800b10f9) (w 0x7dc53a80ed1032 0x174c37f86d7115a 0x5443484390a56 0x67e2df80670ef2)) (q (w 0x183a0dec6cd04ad 0x7ae540821300a2 0x9044cc828b01d2 0x1d542e481bd1032) (w 0x1f4c42c88310e9e 0x195c37f88ad03ee 0x10e429585d30e16 0x19c3bc801510d2))) (q (q (w 0x21f4074c19f0b7e 0x20143db8107033f 0xc43f6803514b6 0x159424a887c842f) (w 0x125c2b1862f05b6 0x85c43886f901de 0x1bfc456897b0dae 0x41c29581f70ba6)) (q (w 0xd452d88050b7e 0x5443484390f6e 0x19c3bc80310fda 0x1e6423c8128806b) (w 0x4a651687b6820f 0x156400a88690872 0x1f4c01a85b510f2 0x19c3bc80310fda)))))) (q (q (q (q (q (w 0xae416b8106842f 0x21c428f887c820f 0xedc2e980d31092 0x85c3db888503a2) (w 0x10e4418874f0b7e 0x19c3bc801510d2 0xd42da88790ab2 0x85e3e980310fda)) (q (w 0x201401a85950371 0x21e42ac8129042e 0x10e43e980350b6a 0xc43f6801510d2) (w 0x198201ac0670ef2 0x227c166812988f2 0x14f436841b98e26 0x227c43885c71212))) (q (q (w 0x2a3c0f2827309ae 0x41c01a809b0372 0x2de443c85b50e26 0x14ac2e987011222) (w 0x1de400a88690872 0x1fb43e985bb00ce 0x9cc402819f0062 0x41c0dc8a8f03ca)) (q (w 0x16d438980350136 0x1c044888b7910f2 0x21a421c852b0ba6 0x16ec0338779002a) (w 0x41e01887ed0fa6 0x2a3c18981e514f1 0x19c3bc8a6d1212 0xd404d801510d2)))) (q (q (q (w 0x67e01887ed0b6a 0x9cc17586430dcd 0x3a42e488050536 0x67c43885b510fa) (w 0x2de443c81070a9e 0x1c0444f87d31222 0x10e43db852b0ba6 0x19c3bc801510d2)) (q (w 0x3a601887ed0b76 0x162c0fa8aa10a19 0xfbc55a8a9300e2 0x1e6423c8a6b0e76) (w 0xae416882d71032 0x41c2aa855b01d2 0x191432b889f0e2a 0x1c2c38086d70c3e))) (q (q (w 0x1edc29585d30dfe 0x1f4c42c88310e9e 0x1de400a88690872 0x16ec01a809b00ce) (w 0x21f2074c0310fda 0x16fc2e9888510f6 0x3a400a88690872 0x2d22083c0670ef2)) (q (w 0x98443e419f841a 0x694060421781d2 0xedc0698849070e 0x21e4442855903a2) (w 0x20c43a785970b6a 0x5443484390fa6 0x1edc07480670ef2 0x41c01887ed0b7e))))) (q (q (q (q (w 0x67c402821701b2 0x123443e406781d2 0x1fb4168824b0776 0x21f2033c0670062) (w 0x19c171820d037a 0x3a401887ed05a2 0x24ec175808880cf 0x5c43e80730a3a)) (q (w 0x9241008a8f08f2 0xc43f6801510d2 0xb0c2ed80e9006a 0x563e980671032) (w 0x3a406885950851 0x5600a801790fa 0x924106853f0521 0xc43f68015002e))) (q (q (w 0x3a406c401581d2 0x1fb414d803504da 0x62200ac0150062 0x5f44914017808a) (w 0x178c3f8403182fe 0x7c43458a7a806b 0x2262c98b0680cf 0x306196844d0d91)) (q (w 0xda450b8955004e 0x9e29e832d0312 0x142a068c23b12fd 0x2182069c3af0766) (w 0x128c03a40d9885e 0x21540d383c50982 0x266c21580151082 0x30449f40e9884e)))) (q (q (q (w 0x172443140c18a7a 0x7dc14580e711ce 0xdc56287fd0472 0x4ec1ea895b0182) (w 0x10bc01388408183 0x214406088550082 0x4ec2e9842701d2 0xc6c17940278a56)) (q (w 0x271c00a88630ffa 0x15843e58991039a 0x25741184027804e 0xcb449689bd07aa) (w 0x210442a85b30a7a 0x10ec219801510a2 0x109c01387710d1a 0x235c33986ff0ba6))) (q (q (w 0x14ac06986e10dae 0x1aea013c13b04b6 0x9c3d740c18876 0x21042898854804f) (w 0x3a64cd842b002a 0x1f2c2ac81db09dd 0x4ec06986d91222 0x9e013885d0a46)) (q (w 0x41e15f86cd1021 0x41e08382cb0f21 0x5fe06c85010d8d 0x1814103862300b1) (w 0x280c5e68357003e 0x235c324851104be 0x1c2c384897f0dae 0x21444cd84350dfe))))))))) (q (q (q (q (q (q (q (q (w 0x5fc42a85c903be 0x4ec01b88410a52 0xec41d983af075a 0x1634412806b0e82) (w 0x218c08384cf0b16 0x1c040744059804e 0x23140e6888f12fe 0x41c2c687af0a56)) (q (w 0x41e01388630f96 0x214414485130081 0x131c42e8059020e 0x9e00a8863004e) (w 0x1b5c206858b01a5 0x18b42e9405992f6 0x14d421d805706ae 0xd245698010820f))) (q (q (w 0x2434f419f8ac2 0x520d3c0130022 0x112c00a41df8892 0x85e24380148403) (w 0x52118c4890029 0xf0c00a4269890a 0xa2624f801484db 0x52159c4a50029)) (q (w 0x12cc00a42b78946 0xc6e1e2801485e7 0x52194c4b50029 0x110c00a432f889e) (w 0xe1e2228014868f 0x521d2c43d0029 0x120400a43bb88fe 0xf1624d80148787)))) (q (q (q (w 0x520d0c1a10029 0x12ec00a43e98986 0xff625e801487eb 0x52206c4bf0029) (w 0xf042a340158982 0xc60c080308783 0x1b1a0c0c52517b1 0x170443044158b82)) (q (w 0x6f617381bc882f 0x50220cc3811591 0x14b417f41418906 0x5fe2e0817e85ff) (w 0xab2114c4310451 0x342bf42ad839a 0x10f62e288c68843 0x110e197881d07d1))) (q (q (w 0x162222c4a70bf1 0x1662e083b1075e 0x1724223c4a71539 0x79c06a805e8893) (w 0xcb4184856d06d2 0xda610281df0b9e 0x1052225c39d10c5 0x14a402cc0590dfe)) (q (w 0x16f450e444b8896 0xd5c02b87ae889f 0x14bc22787090c92 0x21041a4844b10ba) (w 0x8040ef88550ee2 0xebc1d68427074a 0x113e36984948897 0x1146136826907e9))))) (q (q (q (q (w 0x125222ac3d515ad 0xeec0d3856b0dc6 0x114418d83f5002a 0x1d222dc8630896) (w 0xeec1fe846d02fa 0x1620bec5e307ae 0x17242948855085e 0x5f40d38a9d04c2)) (q (w 0x2104225845110c6 0x79434f405988b6 0xebc1d6810682fb 0xeb60c68074834f) (w 0x354150881d024e 0x116e15980748897 0x49a069c4c701a5 0x129c431447f903a))) (q (q (w 0x12dc39c83628903 0xc6c0ef83c50556 0x16422d88628907 0x34e29180d280b3) (w 0x5f2242c45b0029 0x3427e417d83ce 0x122618d8362890f 0x122e155834706c5)) (q (w 0xbb4246c2b30929 0x218c247c07300ea 0x24445bc87ca8923 0x2174069c0d30db2) (w 0x9c3f285bb02fa 0x16ec069417d8922 0x17fc27c40d38922 0x218c2a782eb0a7a)))) (q (q (q (w 0x275423c82b90be6 0x1b41b7837505ae 0x176c1bb806b00de 0x16d413982d11022) (w 0x9c3f2805910a2 0x214c431449b8922 0x1c4436b851103da 0xecc1d7829b0936)) (q (w 0x9c3f282490b76 0x5f40698a890922 0x1bc036806b0a56 0x12441bb837506de) (w 0x1ebc1a38bbd0ba2 0x1bfc07485d280d7 0x7dc28888630dae 0x21441d983af0a56))) (q (q (w 0x1b624885bb00b2 0x1ae03587fd0f5e 0x1dc43fe83870cc5 0xdc3d781a700da) (w 0x12442dd806b1082 0x68403a406b8902 0x1ff40f68a7280df 0x1ebc295806d0a22)) (q (w 0x2bf4359863110c6 0xebc03588550856 0x16442883b10766 0x124401387e50b76) (w 0xfcc2a781ae804f 0x16623c889f0372 0xf1c20885090515 0x16fc21c83cb01de)))))) (q (q (q (q (q (w 0x4a2035c97b115a 0x15d4246406d858a 0xa0428740d380ea 0x20743be40e98b1a) (w 0x5f60098b9a8253 0x69e002800f03d1 0x5920d7c26d07d1 0x9c4e541b38366)) (q (w 0xdbe013860e83d3 0x28d21bac0270d35 0x9c3134377804e 0xec6013862a875f) (w 0xdf21d9c0270d31 0x9c23e437d804e 0x1206013860688fb 0x662248c02711d5))) (q (q (w 0x9c3404199804e 0x127e01388a88937 0xe218bc027062d 0x9c2644039804e) (w 0x21e01380868947 0x2272252c02717d5 0x9c35044a9804e 0x12ce0138b0c895b)) (q (w 0x6a038c02700e1 0x9c365401b804e 0x12ee01387ba896b 0xdba013c02703d5) (w 0xeec34141eb8c12 0x111c4fc44bd84d2 0xdd2223c5b9135e 0x67a25fc3230d0e)))) (q (q (q (w 0x10840a880730abe 0x1d240b34151808a 0x9843ff41679476 0xeec2af8b4e833f) (w 0x532260c269127e 0x1a3c361414d851a 0x8b417e84990686 0xa3605680ef0df2)) (q (w 0xbf6124820d0b61 0x1e7c53688d10519 0x16fc22b83c310de 0x29b41e18950851b) (w 0x1ac44bd889f0dfe 0x1c92146c86f051a 0x21dc22bc2490536 0x14ac2a585d28987))) (q (q (w 0x19e40d284828993 0x120e1ea82210556 0x52265c82b10ee 0x13be18d84e980de) (w 0x13bc280c2b700e9 0x20ac284c8770a07 0x144e21984270226 0x145613483bb169d)) (q (w 0x1466196892d12ba 0x146e1eb83bb0f55 0x14762d988b51291 0x122c1b5833100bd) (w 0x81418d83470556 0x1fcc2da82fc80bf 0x118c232815d1016 0xa36022886f051a))))) (q (q (q (q (w 0x2d3c3f985b513fd 0xfa4230815d05fb 0xbf2231c31b002a 0x114437815d051a) (w 0x2d54405428d869e 0x1b144be84d90cbe 0x69c3f9802d0592 0x16d41d587d9037e)) (q (w 0xcac0c7818d052e 0x2d3c257856113fe 0x21dc102814d008a 0xa2403a418f892e) (w 0xa34206818f034f 0x53402f887700de 0x81443781130636 0x1ab202fc5130992))) (q (q (w 0x11e405683ef1472 0x1bc38d82d70f3e 0x26bc3f985b50536 0x13ec2dc85810276) (w 0x17c42780570a6a 0xcea02fc51310de 0x122c1f4836b0cd6 0x6941a382ab00de)) (q (w 0x66c38d418f8636 0x7443ec428985ae 0xa243cf80ad0c2e 0x21dc0c7884f0632) (w 0x4ec2de89af0fe6 0x17c44085310d1a 0x17e28984c910de 0xc6c02284c107d1)))) (q (q (q (w 0x14c4427888103be 0x13242e984fb0a42 0x26bc26187f2851b 0x1bc146813b0b7a) (w 0x1d1202fc05f0a26 0x40c15e8b330186 0x26bc124829d131e 0x1304231886e8187)) (q (w 0xfa40d28045029a 0x2cf4156428d8636 0x10ac437844b0fe6 0xa3444085310ba6) (w 0x1d43ec82b710ee 0x20741f4801508de 0x17c3bf831b065e 0x140400a4297935e))) (q (q (w 0x1bcc0808074857b 0xf5440e82bd05e6 0xaf428083fc857b 0x10d44378427057b) (w 0x213c2178877103a 0x4b459689d085fb 0x3542db82a11686 0x213c17e84fa8677)) (q (w 0x26bc02f877f052e 0x21dc40e82bc852f 0x213c4cd841510de 0x1dfc14b84c9084e) (w 0x26ac43742bd80be 0xadc43b80410856 0xaf418d801500ea 0xa5c40e84c9084e))))))) (q (q (q (q (q (q (w 0x21da15ec05f0efe 0x109c00a842b0a02 0x109c28442fd903a 0xf1c205828a8757) (w 0x9742f5865f115a 0x8e40ea82cb114e 0x49a205c4c703ee 0x102c3f980d50542)) (q (w 0xeac20484af031a 0xbf443782170f3e 0xc6c1f4801508c2 0xbf63bf881d084e) (w 0x4942c98b2d0111 0x13c4073809b11ce 0xf5419d87f31366 0x266c20a886f10ee))) (q (q (w 0x220417e884f006e 0x1324213881d057a 0x1dfc40589af052e 0x314362429780be) (w 0x20742b481271666 0x40c5628037053e 0x10bc21a887710de 0xa5c02f877f109e)) (q (w 0x3fc25740c5884e 0x142406a8409024e 0xfa41dd84ef053e 0x1f62081c81d0636) (w 0x11bc08187f3055a 0x4a418d82b907d2 0xa5c02f877f103a 0x220429880c5084e)))) (q (q (q (w 0x1af431d86e48207 0x21dc156c29f103a 0x40c43782bd8856 0xa5c02f877f084e) (w 0x21dc1c380c28207 0x30e09d85bd0fe6 0x40c17ec81d0ba6 0x17c3bf88810a62)) (q (w 0x26ac33582668207 0xc6c02083e9002a 0xcbc146853d055a 0xbf43bf4267903a) (w 0x99c3bf42fd80be 0x314081829700be 0x85c59d426785fa 0x21dc215886f065a))) (q (q (w 0x109c06282ad04ce 0x1dfc14b810305fa 0x207414640c580be 0x25740be4267865e) (w 0x146c184836913fe 0x5f602285b3065a 0x14ac29a8267109d 0x17c3bf8103018a)) (q (w 0x40e0da8736818b 0x2120dac43310cd 0x2161be84a909a2 0xbf62af8561009d) (w 0xc262e484a70bf9 0x72a19dc4270029 0x13340c88001025e 0x7dc145850d01ce))))) (q (q (q (q (w 0xacc24a856500e6 0x266411d86d70cea 0x7344e34001915a 0x12ac1bf84b88323) (w 0xdc43785c900ea 0x2c437437d81ce 0x18bc1208565102a 0x14ac2dd837d0516)) (q (w 0x2e36b88ad03ee 0x197c3f481910f9d 0xf6c4d3437d8016 0x106c1fe801505ae) (w 0xa8440e84a70e5a 0x1724213860d0eea 0x1bfc1be886f0ba6 0xdc29585bb0016))) (q (q (w 0x22b436b862e8017 0x10cc07785d30dfe 0xeae253841a86fb 0x124a1edc2b30bf9) (w 0x7dc0c0439f873e 0x21ac40087b30303 0x7242a4831688c7 0x156440a831d09da)) (q (w 0x17f424a85e50aca 0x104424b83d107a6 0x1b6c48886931296 0x2fc457386d90dbe) (w 0xbac0738bef03da 0x21bc2e5829b1276 0x10bc19f84630492 0x131c2dd87cf0e8e)))) (q (q (q (w 0x7261a7886b0a46 0x21bc12481091275 0xc5e14d81c910ce 0xf461fe83990029) (w 0xc5c400800b0f65 0x7261a781c910ce 0x5403a82b310dd 0x2114197831b103a)) (q (w 0x92449443178392 0x21ac5fb87ce88c7 0x129c27444658f66 0xadc00a44ab8636) (w 0x12ac43741a18342 0x1194213843310ce 0xc5c3ba81c9108a 0xc5e16881bc8393))) (q (q (w 0x119603a82f50919 0x72643781c9091d 0xe74006835b0a71 0x18a4027435b80e6) (w 0x16d44ff835b0abe 0x1082246c1c9008a 0xd2456982fd08ae 0x21bc1ce8073091a)) (q (w 0x3e2246c1c90b6a 0xbf449e40f980c2 0xb5c52f827885fb 0x1c6c01880748983) (w 0x1032018c29b05a2 0xd417e44c388de 0x12340e4862502ca 0xbac2e58bef0536)))))) (q (q (q (q (q (w 0x109c30042fd90de 0x15e42ff801509f2 0xacc2ba85770993 0x7dc03a82f508ca) (w 0x1bc39687b30a56 0x12342dd886f0b6a 0x134617e88010392 0xacc06984c90929)) (q (w 0x16ec43785b500ea 0x1ecc0fb852b0392 0xbdc17e8801091a 0x2c60840d389a2) (w 0xd1c255400b908a 0x2c29e80d28957 0x13443d982a10eea 0x72424682fd1002))) (q (q (w 0x2c255886e81a7 0x20043d982a10eea 0x2e268848d05fa 0x163c11a81710071) (w 0xa2c142862f023a 0x22b44bd86d70c3e 0x3bc2e986ff0e16 0x64c00588670866)) (q (w 0x1dd429581f701a6 0x200426882a10f66 0x123441485bb05fa 0x13dc1cb857c8017) (w 0x2d044868a5e8073 0x1bda069c5b505ae 0x24342da8905175e 0x34e14d80d282e3)))) (q (q (q (w 0x2bd20dac1b50ee9 0x7262948415067e 0x99216ac2d513d5 0x1c82011c0230042) (w 0x207409642fd8402 0x176c16185f2891b 0x134610b879e8993 0x136619f8b37017d)) (q (w 0x13be2a285430391 0x13c60ef851507d1 0x11e421c86690d19 0x13de05582cb0276) (w 0xc6c0d1832f07d1 0x143609d89d88a13 0x1d20ebc1d7045d 0x50e12c879d0286))) (q (q (w 0x27408e8195093d 0x8be0f784bb06ee 0x31c36281e7139d 0x18f2063c90d0cb2) (w 0xa344154259849e 0x9fc207428d884e 0xa843b0427f8b1e 0x23e048808e8977)) (q (w 0x103e1e980f1081d 0x2d72292c31b0af9 0x1d409c816301b6 0x149e00182170336) (w 0xb4017870d0981 0x130606d83e3000e 0x1b3c29fc26d0819 0x1c341ec885700b6))))) (q (q (q (q (w 0x66c06d8163080a 0x303c2608ba5042e 0xfa202dc2170336 0x1d22a3c1df0636) (w 0x3341808163030e 0xc6c22941878542 0xff22a4c40d07fa 0x14d44bf454b81fa)) (q (w 0xf641874569839a 0xf542e483aa861f 0x80409643ab874a 0xba4147456d903a) (w 0x4d40988490851f 0xba621b884c8263 0x251a2b8c4970029 0x239a2bfc42d0ab2))) (q (q (w 0x85c1fe4597874a 0x11fa2cfc1a30402 0x60c3ec447f8402 0x15c62b88bc28307) (w 0xaba2dcc1f70a19 0x20fc1ff83d90206 0x16dc12582e70802 0x2fa43ec821701b6)) (q (w 0x77c081c25b029e 0x1ae41738ab8855f 0x53c5f481e503ce 0xc5c3ec45c784b6) (w 0x1cdc5ef45cf8b42 0x17341a582b50df6 0x5062f2814104c2 0x1f040a081810f41)))) (q (q (q (w 0x1f442e787d90772 0x2fa412580db0b6e 0x1f243ea825b029e 0x40e08183a5055e) (w 0xf6409e821702cd 0x40c0f281e70d72 0x53c2db825b17d2 0xab43e8410381b6)) (q (w 0x26aa09ec42b0ec6 0xc6c0ef83690082 0x59e0f28ab68283 0x8f411f80230d09) (w 0x8e12e89f10d2e 0x142c287823303f9 0x8ce1d28afa83fb 0x172c17585e30fad))) (q (q (w 0xab62f08a2a847f 0x116c157c06f0819 0x1bec134826d056b 0x1f3c11f82ad0697) (w 0x66c10b8546847f 0x8fe11f87d88a17 0x14ac2e6c8fd0fa1 0x92403a87a1142a)) (q (w 0x96c55180ad08f2 0x63424a45cf847e 0x1f640c6c07300ea 0x24ec3ec45cf8b9e) (w 0x1d22e7c2490b9e 0x1d8c3ec846388c6 0x16540c145cf8b9e 0xa4a139c5cf04e6)))))))) (q (q (q (q (q (w 0x16a42ce85cf8e9a 0xeb42fe41838306 0x1f642e5893b0bca 0x60c16c859d84a2) (w 0xacc20645d184e6 0x66c23280750af2 0x1efc11f815d0fb2 0x9cc0c185d10c03)) (q (w 0x167430082d88307 0x60e50f818284e7 0x8fc21384390279 0x18040728126827b) (w 0x1d4124825501fe 0x8fc1f1852b0716 0x342072c7a10306 0x98c09340d1827a))) (q (q (w 0x39406887bf04de 0x6fc31d859d0f86 0xcbc40e82b90306 0x34440e875c81a3) (w 0x396037830081a3 0x29b455142638c76 0x59429b459d847e 0x172c539831b17e6)) (q (w 0x176c2f987d90a9e 0x1a9c3e1871708f2 0x1efc551859d05a2 0xae411f87d10306) (w 0x3443b18263143e 0x34412d827281a3 0x17d2068c263143e 0xd1c3ec83090212)))) (q (q (q (w 0x2972068ca1f01a2 0x247c11f41098a6a 0x1f2409e8183037e 0x14d42e6459d81a2) (w 0x1f540b387a10c86 0x1f240c180ad0b3a 0x2a8c11f847901a2 0x92449d85cb0e9a)) (q (w 0x1d8a068c25b05d6 0x9ca068c0d108c6 0xbac07280d105d6 0x60e17d80d18fb2) (w 0x1cc2f183c10df5 0x1f243ea839b10da 0x1a3427d85310a56 0x1d8c3d0813d047e))) (q (q (w 0xa6c3df813b053e 0x299209ec2eb01a2 0x1d8c0de87c3030a 0x34414d87bf053e) (w 0x235c2e58183047e 0x3463ec813d0e16 0x228209ec47714ad 0x60e06887c10be2)) (q (w 0x9b40dec0350df5 0x172425382af047f 0xf2c3e887d904e7 0x5740c1865f078e) (w 0x3443e085bf0472 0x60e2a285d70a82 0x14e41cdc52b0f41 0x16763ea85b50a42))))) (q (q (q (q (w 0x23742e6c00d0a71 0x174c37f86d70f42 0x60c3df85b50b3a 0x3443e0854f0b7e) (w 0x15443ea85430a8a 0x167629a87a08307 0x16d42e8c39b06b5 0x22842ce87bf0f92)) (q (w 0x1c0434685f10fb2 0x1f54356889f11ae 0x153c2df8557027a 0x2e3a2fac0d10f82) (w 0x2efc1f987d10956 0x174c380889f0bde 0x1e8424084e10a62 0x1f042df87c50fb2))) (q (q (w 0x9ca2fac5f501a2 0x241c1f987d108de 0xc6c1cd853684e7 0x1a341cdc59d0f92) (w 0x16fc139889f0e02 0xc4c3ec80d10f82 0x60e2a785410306 0x1c04346839b0fb1)) (q (w 0x60c2fa8715113e 0x153c06887c10b7e 0x157434a83ae8307 0x138c16e817b00ee) (w 0x117c0ac82a702aa 0xdc41e681350b22 0x19d430e85bf0e56 0x90435686450d46)))) (q (q (q (w 0x2bca03bc0d10f82 0x12042da838d0ba2 0x1f1426284e30faa 0x11a0acc5210a9e) (w 0x172425384ab0da6 0xf241e587d1070e 0x90403b8159078e 0x1cb41688a910f86)) (q (w 0x228440e87bf0542 0x174c2f585f10bde 0xf8c06887c10b7e 0x235c35181830ec6) (w 0x11e44f87010d5a 0x11e403bc7b10f05 0x14bc30b83f3037e 0x56627087c9171e))) (w 0x12ac1e383cb0fa1 0x148c26385d30dfe 0x9042df831b0a6e 0x139c0d10f82))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11402544391367528941222719658040146126152081292716704057492933974750707716),(1,12550865053),(4,128657491853445),(5,14228562004),(6,15638241382),(8,128657491853459),(9,128657491853475),(10,122060287901856),(11,1062975420436652134),(13,844301706370777174356961468422),(17,59156893052108737706391653046831841286),(18,126033652970105136648265733),(19,3300651857814417947005929404048191657905111046),(24,12550856885),(26,17114775771),(27,13423403111),(28,73753256709648536181686477),(32,14362927207),(33,35667148984244995493249060),(34,15369789542),(35,844352179835497418104490000404),(39,1053962173800874068),(42,812120101089506725772176728081),(44,69290958755258140848037683375175344148),(45,9002970478057467846813),(47,206725232009241),(48,13422895236),(49,1098978926540390548),(50,1053962173263609884),(51,65139433188284270213428723535915065379),(53,1022575348487643492341189591065),(54,940937192536449335824860028948),(55,161),(56,2150158270166174178968100162125830),(57,17114718310),(58,158),(59,815241702775554076),(60,1387141674135920659),(61,99135754527523827993837585),(66,309054435489316318992996336413041296484672730868793348),(67,3173083200348500451344),(68,1112507869512106132),(69,124824727087445609443172371),(71,9224227824150619791507),(73,117658147291287),(79,89464532370486938533437465),(90,983017480915942727563469889542),(95,1703885825068828578298268649308164),(96,1693418337990156313),(97,139648715399287),(98,25235013673),(99,76775792588064603965399197),(101,10920936402532599906329),(104,1499180),(105,1031424932129775700),(107,119989614136321549866778630),(108,103367511472574634396368969),(113,1071984267951915110),(114,12752224440),(116,886400735277397584968231051287),(117,84628054391807927929430024),(122,6288235307460345269194200354848786),(123,13134550210374361784388),(124,495231632205528642952067440772),(126,17114587355),(129,7859155248047463833644),(131,4353791929502516191257),(132,10920801276951391404057),(133,819742003801809042),(134,963857191877664914),(135,963870386419859607),(136,963870386419851410),(144,463926290647785517),(148,12617965721),(152,2150123604822501389363800002658310),(153,15237542083521692524599),(155,1825580282690812405835944039596036),(157,974901),(158,12544276910866094989332),(160,1031441976707850421),(161,137451571470483),(162,986391133604241540),(163,74355948497810652570861671),(166,1058473471150522470),(168,5172618633796494270934943064547430),(172,6896514495966820592412496945840148),(173,103366307266588),(174,14831755317),(175,472949921383446610264605212812),(178,11208507495),(179,1031423831544315948),(182,84628054148616846921859080),(183,113944505517479178828718100),(184,69218825439202670265180244),(185,125357748199527),(187,9408897945562712072370),(190,8560320693277451427942),(191,463922444504809545),(192,3800484190580187258921),(193,4021786571568088031252),(194,12080095291),(195,8117414168678689382553),(196,1062975421309165769),(198,140200484462694),(199,1026938926769184870),(200,1387138925357015081),(204,1697249090063535570950),(205,1319069),(206,113945243463828613737447460),(207,140204511576166),(208,118761685909663),(210,15638012006),(211,1827035),(215,120960776249504),(216,15237474508084322050083),(217,11208532071),(218,963886878691106900),(220,126034501587908512199188500),(221,619044375591205964700001157223),(222,1148553160614838316),(228,4353927053985891147849),(229,94905178115550792137392154),(233,119988322805682997972582406),(235,89464348029135995418124293),(239,14564368585),(244,31133492715769044853112836),(245,163421989087109479419942584324),(249,4203851097823481878875399682963338270123171846),(254,59488916131983744046680402108340305954),(255,126034501659974905484509220),(256,14564368537),(257,12215181474),(258,128108474212454),(262,16577388646),(267,14832803997),(269,1315885538801218609492570217677359276078866438),(271,812119194395164532798566768648),(272,16577650790),(273,140202632421439),(274,140203504943294),(276,124830999178606649434103833),(278,103367511405016791560798230),(279,3122224118154690021810773002245003062649356292),(280,14832738461),(281,1098999269787607236),(287,1148553160614879276),(291,1387141124380139545),(299,9408947467566427103388),(300,75566940623001156840759443),(304,17114783846),(305,12617973943),(307,1144040212923621478),(308,14832804045),(310,1712333),(312,846777897163456660),(313,5172598817382742553697349204926508),(314,8449455563656137965612),(317,11437445230550093021225),(319,846786653651262990049243226163),(322,1396149973036613654),(324,12282405021),(326,9371977401730251669593),(327,828762947891486873),(330,140203773485158),(331,206725233164329),(332,126033911292098154500366356),(341,118210990497894),(342,17114685623),(343,14899970256),(345,17114587295),(346,17114562768),(347,14967038111),(349,2693490376279687766041),(350,9371918867579546574933),(355,11363433064927097757716),(359,10967368335828140919577987365352816644),(362,66497819976327676002730131),(367,9003002018100078125204),(370,1564859),(372,2474711493702188371376422126854169),(376,1031442525658071142),(377,14967087313),(380,846777895754064009),(382,69218862314674768766509204),(383,89464311009554755215458329),(387,25692736069540179337207812),(388,140204511518910),(389,108312768168068),(390,109412279795844),(391,117112149655684),(392,125909316288644),(395,140204242854069),(397,1712329),(398,32644797613785567904186404),(400,107598235323386772274356229),(401,11953868503918762827780),(402,11953940561512800755716),(403,11953940565911115702276),(404,14967054545),(407,14564270233),(411,84628054184644544429211665),(412,1026932878649893001),(413,122059750637657),(416,179226167279687),(417,179227241021511),(418,179227241136199),(419,14564384969),(420,14362935495),(421,1148546562471403564),(422,13422633063),(429,9408938485658691379302),(430,604186074354943536047626813640),(431,74357535088955371765809255),(436,1031441426146566246),(439,1783450743219552262),(442,1783483732595408962),(443,163424709428498565612926271492),(446,292187098568775833104150741017),(447,9261373532570748764310),(449,484611276921322505937836149944800619339812),(450,9003074083390160969830),(451,14564384921),(453,100617260572774),(457,812120101274010199155186147398),(462,140203102093414),(463,995415378645000348),(464,604184865318429938479321612420),(465,9408870921217980743782),(466,14564384981),(467,6936696433977169444996),(469,140202162692294),(470,1826967),(472,1805968741356404742),(473,1769972933713297474),(474,7859159753297432559773),(475,35667296630261778424897577),(476,117110270763165),(477,14832853205),(480,130857253314761),(481,14832853149),(482,14967070935),(483,15237560108916392214578),(488,122060287877280),(493,1148555360443285663),(495,9224371956933029175443),(496,75566940623005555088785586),(500,120960776274080),(504,102762421305909871135760404),(506,122060556402896),(510,122060556402848),(511,990910679573102740),(515,107598235323379625314517013),(517,2393579379407650755920319540961309),(518,122060556337312),(519,103367511432038939214929939),(522,206715098947657),(523,103366958029716727928602697),(524,73753109117679898526916813),(526,999917878962077846),(527,9408947483511224983702),(528,9408938485658691223654),(529,12482740282),(532,17114808422),(542,465523227511552005697698957750849952071684),(545,120960239345817),(546,1148555360443678935),(547,15772074103),(548,17114685655),(549,1004421478455091353),(551,17114710238),(552,122060287942861),(554,604183656060523896177241456840),(555,14429905077),(556,103367511427536988922372166),(557,2089183),(561,1148519072331636889),(562,17114710205),(563,6004224665853854594610301426278438),(564,32644834507274264206811172),(569,1022641234502095135462077472788),(574,32039965719555534158839836),(575,959367885968556180),(576,32947139744651717296799788),(577,118211795820646),(578,140202229760160),(579,9003042556542897651814),(580,1044953874296258756),(581,8560257638483816382566),(582,972878684850651272),(583,2089062),(584,262470491963644309505084358662),(586,140203706269886),(588,192420910940190),(589,2324550987356571828230),(590,1099008066819752038),(591,163424709428498568361369796612),(592,1108014716520022118),(593,30529029805961730265759748),(594,59152755433118627688743013153593409540),(595,17114587351),(596,262470491963644302907209203716),(597,17114521801),(598,1837528577391214637),(599,1144036915530088606),(600,267425577109543161499457191961),(601,32522202698870588063585751863828033750738516623364),(602,484579704875981214396763475198574174715908),(603,129207046316134),(604,17114808535),(605,101716972601368),(606,1053963823135244342),(607,262470492258837264976979705860),(608,73752592523251048829264005),(609,122059750637661),(612,1711427238203187245),(613,9371905339734811680854),(616,139652809531420),(617,8449577170191993028710),(620,255925562426373911572701400578683027702694838152511492),(621,73752850809212523366490214),(622,2474711493702446693361194245783597),(623,1148545461617344614),(628,14899937488),(631,4353922552585622577225),(632,9371999948869205565600),(635,468421094047719449),(637,1693418336983523369),(640,1827031),(641,14497276105),(644,120959769223321),(645,14295834781),(646,1396146124611698710),(649,17046380569),(650,139653682012373),(651,1148545463496261734),(652,76775792601597944916517065),(653,1031444725688344777),(654,8560320698775345209508),(655,140202162593894),(658,130857723297993),(659,959370087273775261),(668,9003074085041038983270),(669,140203504681062),(671,122060556312736),(675,120960574890144),(676,8191345278307034988696),(677,1148538865957142688),(678,959370086871089305),(681,13134563722822712401961),(689,11437445230550092947478),(691,201218077835327),(692,26599061526401721494249513),(694,959367885968539784),(695,529893348694783285178199670809),(696,846816276540025465240675852361),(703,302087898172694364244205084697),(715,1108003720128938134),(719,122060086157465),(732,11437445226701668032534),(737,13208364209366676987945),(739,77077470451491016057004076),(742,1099008066820014182),(743,9076653871560742330546),(751,3837314614587719729177),(756,1130529414847176891),(763,1148542163082330214),(767,140202968072382),(769,14351864145614343290884),(770,14499438098204019703812),(772,14647012050793696116740),(773,3456776133339972999802994985281808532812906500),(774,116561655046169),(776,15089733908562725355524),(778,102762089264516543759458309),(779,31435797948646748888268820),(781,3481897),(783,3547417),(784,1531271707766267924),(786,140203370414263),(791,886458763938104537794700689430),(792,3481959),(796,2393542227302386202213211216969736),(797,1564855),(799,3514649),(800,36876037982439517922369577),(802,3547421),(803,770025001708277362223801901076),(804,3514697),(807,130307497607301),(810,169328750534692),(811,3547433),(813,851283146124476444),(814,1693418336782196777),(816,940937192536467351874382037012),(819,1387138925356883993),(820,113944653095951862753304596),(821,8560284664479895593158),(826,3383611),(827,3416379),(829,22065110055974098377670681),(833,1053962173263822902),(835,3252549),(838,1693418338057363481),(839,3285319),(843,881506399244266231986502672420),(846,10920940890739064381445),(850,1148553159742546110),(852,2190757759251544686370865824809028),(853,995415378645057565),(855,12544200349122673451028),(858,1053962173263970376),(859,31435871731112846156939289),(860,89070240825388),(863,9408970000958800429108),(866,139648849559684),(870,17114292381),(873,2089151),(875,3383655),(878,15384980920973775839252),(887,819744202422255670),(889,8191327264458147430550),(892,12617996332616766644249),(893,128657491853356),(894,1396149973036736534),(897,120409074065540),(899,113945095817803035383988232),(905,3416445),(906,1531273906991308820),(908,11437373172956055093273),(910,8707894651364685938852),(912,69218973125745250625945748),(918,140200350515360),(923,108312969625746),(924,1053962173867958469),(925,12544200349672429264915),(927,1031440325292630162),(929,75566866754954021261688934),(934,104466222612631),(936,8376927351593282970459234346778646),(950,983017480915911197966488092676),(953,9002835366218879410324),(974,1126003273486450842),(984,99516809453721),(1008,619044377030187124733630783666),(1011,1053962173263806516),(1028,64987621946024667106189460),(1030,35667148997762394196836372),(1033,9003042532902390931589),(1038,1319065),(1043,117661167190105),(1045,139651399745625),(1047,900819991233503286),(1049,25691703047370651400871958),(1055,1130524467246309524),(1057,125347882704933),(1062,2474711493702299105891207744954397),(1067,7859159751647963676829),(1069,65289373785582406743613593),(1074,123615100264523036400721926),(1078,140204511314022),(1085,140203101831270),(1093,886458763938104537795170590761),(1095,3416373),(1096,3088693),(1097,227807566732857313112659238932),(1103,3416405),(1104,1387141674270367764),(1105,777463219196379063835288641562),(1109,15302172819),(1110,3383607),(1112,3088695),(1113,169328750534676),(1116,169882466189400),(1117,1711498158716715068),(1120,9076793500193768792262),(1121,18112881625598445728196437345271070724),(1122,11363464594523139973161),(1124,732934256550516730919565729830),(1126,9003002018649833939091),(1129,217895582830901704302031716372),(1130,9076798002144061595846),(1131,3547445),(1132,10920927395333613625352),(1134,886400735498763035597200613417),(1136,197370256883800),(1137,3449209),(1138,959370087072440467),(1144,10805780520),(1145,3837386668333332799529),(1149,1603338098971279396),(1150,468424944620576788),(1152,187474652233816),(1153,1098981675319369875),(1154,9002857885867424555155),(1157,9003002020299303198868),(1158,1031427681110368419),(1159,89464347821972611783745544),(1160,3416421),(1161,113945612353666944493731862),(1163,954846687443263509),(1164,1396149973036736550),(1166,3726638649896664899604),(1170,9002984002600916123795),(1175,1107988325019869334),(1179,77078097798434753948926102),(1181,1148519072331612310),(1182,1062977070777671843),(1185,11437661434118532382758),(1186,32644834507276463230066724),(1187,302090013829781198936836644889),(1190,124824837894019089818902553),(1191,1603340847884836900),(1192,25234210844),(1197,8449581680390569140357),(1198,1099007517265797316),(1201,46527969874944918816594938571400577032),(1204,10469818396),(1205,13423124617),(1208,73752924596188818204934349),(1212,1126003273486491802),(1213,3383639),(1214,11363577188362316185625),(1215,3837319117087701352484),(1216,1148555360376570046),(1218,102816619397148),(1220,10920940922625841242148),(1221,10920936417926702243876),(1224,1387141124380270633),(1227,119859250946199),(1228,11437512782895236112425),(1229,206715098931273),(1230,60453338465720667601051796),(1232,84628054328766330044620820),(1233,84627943648301887787311124),(1236,1032473428561955796012945842181),(1237,8449581680390435315910),(1239,17047142519),(1247,42374132442590650273090883088098410644),(1248,217895582757038166813528195080),(1249,3726638652645578285097),(1251,1387138925357015076),(1252,12544339963460102823956),(1256,65289853454972069885542548),(1268,84628054247692739853574152),(1270,16040419490),(1271,17046511689),(1273,77078245363381793302241437),(1274,11363464595622852927529),(1279,1099004218328064201),(1282,55617340025843423485517960),(1283,8154447273364238590130),(1285,11437445230550093045801),(1286,15301255205),(1291,70126147119328882098487448),(1292,117657945448533),(1293,12550643756),(1294,1693418337855938585),(1296,1112518865702125732),(1297,93696104843578564000661529),(1302,3984960646214125461545),(1303,163285396422744),(1307,8377266591295115344888902369820697),(1308,589409938217299365422155652669928464654344),(1309,66498447197149730050310276),(1312,13208332683067693391913),(1313,963857191877664917),(1314,1053967671761666148),(1316,11437512780695071825939),(1317,107598382910851810972770345),(1321,128657491853352),(1322,10920940903933203914757),(1324,102266795630643),(1328,1333122667058085893),(1330,11363577188362718978073),(1332,1693418338057379913),(1333,84628054184644544429195281),(1334,1531271707766267929),(1337,140200014946470),(1338,11437512782895235981337),(1339,1333122667058061320),(1340,9003074083389556687011),(1343,10920940896236891086883),(1349,7971828801270361396126752725704710),(1350,99517815881782),(1352,103915995889692),(1354,1531273906991308868),(1355,11437445230550361497641),(1358,140204243247326),(1361,103907338846236),(1362,84628054184646193965113349),(1365,1144035262369284168),(1367,66498484131187316948705428),(1369,4353900024137964109860),(1373,999917878962077875),(1376,10920940922625841242120),(1377,10920936402533539455001),(1379,67404551139950653372268684),(1382,14499438109751106387972),(1383,7969894260933808824470),(1385,140203706245335),(1388,604183656060523895077528502472),(1391,212947450041573385342862540804),(1394,9003002018649834152084),(1397,12618536781614682906631),(1399,11990680904179520684036),(1400,886400735498763035597200875593),(1401,604186074354943536047022768328),(1404,1022571721747150195846537592854),(1405,9003002018649968648388),(1407,609131789255712101706524459157),(1409,110627633467188045274226724),(1412,118780098020886115820675078),(1417,465521675725584822268471689356),(1419,126034501605924562660786236),(1421,196270745256024),(1422,3837337146331765317661),(1423,113945612425733335698423846),(1425,3837337146331765121049),(1426,35667296643782474791059492),(1427,40546159957512831434937174097583816868),(1428,3837319117087835594788),(1429,819684822552518693),(1431,139650460254269),(1432,292185284589678529463749853209),(1434,71335072925416768129892485),(1436,99139628415845147576139784),(1438,17046151221),(1441,604183655912936430039031128212),(1445,1112518865903722660),(1447,139653681987788),(1448,3800421132487614603289),(1452,9076653868811560362134),(1453,8080529691580627828893),(1460,1396170314471628838),(1461,140204578537635),(1462,103371385505016089722675270),(1464,93696104699460626340290579),(1466,1148555909393907752),(1468,1603338098971090985),(1471,99139185693987378546917393),(1474,8449428540408032542774),(1475,1031423831544315944),(1478,702590681880928277),(1479,1026930671908069420),(1482,1053968221517553861),(1486,8191327264457341788313),(1487,125357748199465),(1488,10256772556582583205911),(1490,13221601412),(1491,9002839869818506780819),(1493,7951551351285401217082552576704534),(1494,1144013822027309205),(1496,76775239001092608731848850),(1497,124826092412243085223149587),(1498,84628054382809525573066757),(1499,9224227824150620053674),(1500,815249949717463084),(1501,1333105624627839001),(1506,13208400242012188368963),(1508,11363577188362450542617),(1511,8052879203663402824204893942857734),(1522,11437373172956323569689),(1523,66498188942734347585355909),(1524,851283137400242204),(1527,1107989974220185766),(1528,13208332681419566948390),(1541,1785032802502925514603269586100244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446916 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c3df83cf01ad 0x2e3c0ac83f10a5e 0x1f1439582730f92 0x13840c187630a9e) (w 0x1f0448e87a081af 0xb44396415981a2 0x1efc139c81d0542 0x1d8c06b87c302b2)) (q (w 0x4f41ba84810306 0x1f143ec80470e2a 0x35c2f689c881af 0x2eca023c7d9008e) (w 0x14ac46e40d7848a 0x8fc2be41598b7e 0x60e039800d04c2 0x16fc29588e102b1))) (q (q (w 0x153c0c187d8847f 0x8fc2a887d50a82 0x11c2a285430f42 0x61a023c0d10f82) (w 0x59c13c41878346 0x1e0c12582d517d2 0x1f0a16ac7bf0b6a 0x3bc28642dd8d9a)) (q (w 0x14240f687d10ec6 0x14ac3e4887b0a3e 0x22b438085d309f6 0x5743ea865f111e) (w 0x1e842df891d1166 0x1b343e180d10f82 0xc6c15a439b8fb2 0xff41d18b8e856b)))) (q (q (q (w 0xd6425386d303ee 0x66403e87d10426 0x29d408d89a101de 0x187c32b86491332) (w 0x1bfc3858709115a 0x1f2429a805709f6 0x1f042df872b056a 0x98425042b581a2)) (q (w 0xa2c290852b03da 0x1f44077864711fa 0x8c41e186fb0892 0xa843b182b508de) (w 0xe6c3df8aa30e5a 0x66c36687c30482 0x1f043d085bf029e 0x6f215ac7d901a2))) (q (q (w 0x1cc18d83c1029a 0x14ac3ea87c904c2 0x53629085310a6a 0x1b43df83170f85) (w 0x227c38986dd0b92 0x174c47e87010fa2 0xad43c18479029a 0x1f042df87a10fb2)) (q (w 0xb3a023c04701a2 0x1f1439582410486 0x12ca036c0d10f82 0x13b419085ed01ae) (w 0xf1a06bc477098e 0x176c05880a103d2 0xa843e187630482 0x35c3ea827505aa))))) (q (q (q (q (w 0x11c43c18a910336 0xfac1f2847708f2 0x26c3e2872b08de 0x227c37f825b008e) (w 0x14ac2e987011222 0x3443e085bf0f42 0x6f625387d881af 0x6fc13c85a3084a)) (q (w 0x2b408a8a910422 0x3443e081f70136 0x2c5a15ac0e70a56 0x9d41d982b90a86) (w 0x1d8c07a82a10c6a 0xa2c3e8833d056a 0x163c1e5823f0a1e 0x2a541f681e90792))) (q (q (w 0x11c04d87c50e56 0x1bfc36b88ad03ee 0x1c0444f870b0cae 0x16fc3d0852b0ba6) (w 0x16d406b80d10f82 0x133426788c2859f 0x9042ed83c70be6 0x1cac15c82d10f86)) (q (w 0x3443e085bf0f8a 0x13f40de835e85ab 0x9e42d685a30b5e 0x4543e88211037e) (w 0x7dc04d80e701de 0x16d429580d10f82 0x90450d87c2822b 0x2b43c181150516)))) (q (q (q (w 0xb5413a82a10ec6 0x26c167831307ce 0x1bfc45681f7008e 0x1c04389870b0cae) (w 0x16fc3d0852b0ba6 0x1f5406b80d10f82 0x192c0f18b02859f 0x2b3411f86030dd6)) (q (w 0x1f14395858d0486 0x174c385865704b6 0x1f042df87a10a56 0x78e167837301a2) (w 0x9d408a82a10ec5 0x176c3e141158136 0xb5615c82d10be6 0x4561898395022a))) (q (q (w 0xec41a083bf00a9 0xad407a86370d1e 0x143c3e88235067a 0xf242c583cb047e) (w 0xa2c0bc811507da 0x1cac16781e304f6 0x1b5c45681f7008e 0x227c38586570dfe)) (q (w 0x1c2432487010e26 0x16fc3d0852b0ba6 0x16d406b80d10f82 0x9145b840558faa) (w 0x6400f8210822b 0x17944c082788033 0x17cc3e182b905ce 0x1f0411b85890482)))))) (q (q (q (q (q (w 0x176c17041e381a2 0xa2c1e38179046a 0x13ac3ec81e304f6 0x1c04389809b07ce) (w 0x170c2b284c701ae 0x182433f81bf0dae 0x643958055038a 0x4543e2870b0cae)) (q (w 0x14ac2e986ff115a 0x16fc02387a103ee 0x12ca06bc0d10f82 0x35c4c540f781ee) (w 0x6402a84c701ee 0x195c44f8911022a 0x1bfc3858701115a 0x1cac0fb852b0ba6))) (q (q (w 0x1e8402385bf0f8a 0x2aca02ac0d10f82 0x14c406887c10b7e 0x147c3e840d78f42) (w 0xf1c140822d0fb2 0x12a434885d90686 0x16fc3e2872b0c22 0x1f040f7897b00aa)) (q (w 0x1f620f1c7a101a2 0x2a4415081a30e5a 0x28405287630f06 0x154427280d703c6) (w 0x1c0448884070dfe 0x3443e085bf0ba6 0x11c01087a10a62 0x13845c78319063e)))) (q (q (q (w 0x694039838281af 0x2e3c06b87d904c2 0x1c2c32b84e100aa 0x14c42e987011222) (w 0x3443e085bf0f42 0x2c405084a481af 0x1e0c54881870ec6 0xfb4237847708f2)) (q (w 0x1cac20380d7152a 0x1c04488889f008e 0x16fc3d085310ba6 0x3da058c0d10f82) (w 0x1d8a06bc58b079e 0x12cc3c180a10f62 0x35c1f6847708f2 0x244444f87c50e56))) (q (q (w 0x1e8429885d30e02 0x6fc06887c10b7e 0x3de02380b1003e 0x28405280770ec5) (w 0x175c2ec837480ef 0xf1c03685f2830f 0xa843b180ad030e 0x1dc30482d504e2)) (q (w 0xf9c18f84e709d6 0x7c0e280f707d6 0x1c0438980b1037e 0x1cac29885d30dfe) (w 0x11c04d85bf0f8a 0x3443e087a104b6 0x1de022848680db 0x3443ec800d02a1))))) (q (q (q (q (w 0xd3c03b81670163 0x1cac3088689064a 0x1f542da80550f8a 0x11c010831300da) (w 0x1f542da85cc81ef 0x1f440a6821a82a3 0x240c1a784d30ec6 0x1f1439582d50162)) (q (w 0x90c0d485b500aa 0x16fc03687d502ce 0x3443e087a10fb2 0x6a60a685d28163) (w 0x1f64058871711c6 0x1542df81510a9e 0x11c1f5831300da 0x2c606887c10f42))) (q (q (w 0x8b421e80f30931 0x1bfc0d441518b7e 0x134c3e8815112f6 0xc541a187c90fb2) (w 0x3dc360869106e2 0x1f1439586090c22 0x2c40f280210b7e 0x16d4189804700ee)) (q (w 0x1e8402a806d0faa 0x59c03f80d10f82 0x1f542da805500ee 0x1a8a03fc31300da) (w 0x58a058c3ed146e 0x1f44058846f0336 0x16c412c83c9012e 0x1fc02280d10f82)))) (q (q (q (w 0x154130824f0136 0x240c3b180ad0f06 0x11c03687d50b6a 0x5a41d48182812f) (w 0x178c37d819b0462 0x1f0c12080970bc2 0x1d8c05687830b8e 0x16d406887c11206)) (q (w 0x59c023809b00aa 0x119204bc06d0faa 0x15404b80b180e6 0xcf41ce40978fb2) (w 0x15c384864906aa 0xcc43e4853509f6 0x1f043d085bf00ee 0x1f6402a807f01a2))) (q (q (w 0x1ae413a82a10ec6 0x26c13c824d049e 0x1b43ea85b5008e 0x934101407f812e) (w 0x1d8c150827710f6 0x1f6403f8aa3015a 0x1b43ea85b5012e 0x26c068825b00aa)) (q (w 0xe541f64055808e 0x2e8407a84ef0aba 0x143431a85f302f2 0x1c4c54586e91416) (w 0x70c0e988ad113e 0x174c4bf86ff0e02 0x270c05381f70a56 0x1d8c0ae85090f92))))))) (q (q (q (q (q (q (w 0x11c05c87830166 0x1efc39585bf0472 0x1f1406887c100aa 0xb4c3e185db0162) (w 0x11c05c87830fb2 0x1b615c80550f7e 0x7b41a4840901e9 0x14243ec887b073a)) (q (w 0x9740e186050c6a 0x22b41e388d703d2 0x1f1439586ff0e16 0x3443e082390b7e) (w 0x1f2203fc7d50ec6 0x1f042df84fb0a12 0x2f3c0c3409781a2 0x25c385807f11ae))) (q (q (w 0x2ec11c87c50e56 0x1e0c0598763014e 0x1f044e180470172 0x11c402a87bf01a2) (w 0x1b423783e508ee 0x1b63d082b9008e 0x1d203fc18505b9 0xa9c16d80018002)) (q (w 0x1bfc4bf86750386 0x176c3d084fb029a 0x14243e1812f0f92 0x1f64366816300fe) (w 0x1e0c036815d0346 0x2e405d80a70ec6 0x1543df82390166 0x1f1439580470136)))) (q (q (q (w 0x11e06887c10b7e 0x2fc24b840f0fa1 0x1cac089859f05be 0x3443e085bf0f8a) (w 0x1f3c10b809b029e 0x1d8c03c800080db 0x7c2d988d700da 0x13ec4bf87d50e16)) (q (w 0x1cac3d0814d1386 0x1f0411c85bf0f8a 0x142c3e4819b01a2 0x1f0c2ed80470f9e) (w 0xd2a000c97b0d9a 0x1b6436853b0bc6 0x1f4204bc5c90b2d 0x39c04b80a797e2))) (q (q (w 0x7e426780370a1a 0x1b5c369800100da 0x1f2406887c1115a 0x602387cf0a16) (w 0x2c637f84fb0f41 0x16fc28587c90002 0x3443e080470f9e 0x7b443d8a0c8003)) (q (w 0x2ee06887c11232 0x16542d389bf1419 0xb6c43685a50b52 0x26c3e782610176) (w 0x1f4411487628177 0x3443e083a50402 0x1f4411484d881ef 0x1cac07b883f0612))))) (q (q (q (q (w 0x3443e085bf0f8a 0x4be4bd809b0f9e 0x6ac0d68309014d 0x1f3c07b812f107e) (w 0x29e00f86d70136 0x2fc097c2290fa1 0x6ac0738081012e 0x29c16d89190dfa)) (q (w 0x2ec28587c9006e 0x1f3c3e2872b042e 0x53c06887c1008e 0x1e8204bc01f115a) (w 0x1fc3c140a78386 0x11a03fc25b0596 0x2b4c37d40bb886a 0x129c54e807308a2))) (q (q (w 0xeec37d414d8b92 0x5320b3c26902a3 0x129c2e488d5006e 0x10bc3e88427069e) (w 0x5363ec80bb0f9e 0x110413681bd07e9 0x60e25c87d882f3 0xd3c0bc84550b2a)) (q (w 0x2dac3ec41798882 0x233419986b90306 0x5e42d9895b15f6 0xe720bcc3d50882) (w 0x223c38087d9082a 0x33c3c182cb1142 0x60e06887c10136 0xff41e48497082d)))) (q (q (q (w 0x534100881d0802 0x1bfc4bd81790fa2 0x16cc0bc87d1082a 0x6a41ce87d88353) (w 0x1f441a783490306 0x125c0bf418382f2 0xccc37d8a9d0353 0xffc48583c90b42)) (q (w 0x1f641ce82010802 0x16cc0c187bf01aa 0xd3c0bc83490fa2 0x1e840c084288307) (w 0x3443e08201107e 0x1f5406a81790fa2 0x5e63ec87bf0306 0x1e8203fc07f0fb1))) (q (q (w 0x5e40a6807f1386 0x3443e081830faa 0x6062cd8ae482f3 0x1f0438c82db0bf9) (w 0x22b4058418381a2 0x135c4df82370306 0x5e43b1814d0b7e 0x2c62d980d10f82)) (q (w 0x11445686ff0181 0x1f0c4df82410306 0x2c435c8145012a 0xf5c07e846d0b7e) (w 0x242c1d287d10bc6 0x1f040bc87630b66 0x16fc060409581a2 0x1bfa058c0d10f82)))))) (q (q (q (q (q (w 0x25413080b101ee 0x16cc0bc87631216 0x1340f54095866a 0x104408d807b07a6) (w 0x5bc4bd861f0c92 0x2c437f870b0e12 0xcfc35b81f903f6 0x172429487d101de)) (q (w 0x16fc3e2872b04c2 0x302026c0d10f82 0x125c077833f1226 0x1ae457f83df0fa2) (w 0x16fc02284d7006e 0x5e43b1814d069e 0x1ee1eb80d10f82 0x61446981930a95))) (q (q (w 0x42c20f87d101de 0x9343df80df13e6 0x24438186b90f86 0xfe4026807b0b62) (w 0x5342f180950136 0x3443e081790ec6 0xf5c19a83130b66 0x1ee1268bb8809b)) (q (w 0x149a026c04d0fb1 0x1345ca409185a6 0x25611486fe809b 0x1f441a4839d0182) (w 0x1d8c1a785bf0466 0x16cc06887c102f2 0x1f0a026c7d9009a 0x2a411740b197ca)))) (q (q (q (w 0x29d44cc828b0332 0x46c37f88ad0482 0x37e385861f023a 0x265c589838100d1) (w 0x62c17283a71156 0x68c0968029024e 0xa8413a87b1084e 0xa63df814f1546)) (q (w 0x57c0db802d0d71 0xb647283b50206 0xa401680550f9d 0x1efc55187b10542) (w 0x1f22014c1a3029e 0xb610b81790a16 0x33415080290601 0x1f3c02384390ec6))) (q (q (w 0xa60cd87bf0a16 0x1562918b1b11f5 0xc8c010801d023d 0x860ef851a803b) (w 0x40e1ea83a50801 0x42e184812f10d9 0xfd2097c42b008d 0x129c224845102a2)) (q (w 0x54621f831b028b 0x12220afc5310f41 0x1043e4832d03be 0x12d20b7c5210a52) (w 0x5fc50581e10b16 0x180c24b82db0c96 0x1cac05385f90bf6 0x244437f88ad0f8a))))) (q (q (q (q (w 0x53429485d30e02 0x29e06887c10b7e 0x12400a8b6d0249 0x60e1a98355077a) (w 0x17841898089014d 0x1f4440e833f0306 0x1504224856b0ec6 0x1e0c37d80ab0146)) (q (w 0x3dc04b82690776 0x1c2432486ff12f6 0x235c450801f0136 0x25fc2df85d30e16) (w 0x8e43e4814d0a52 0x7e3ec80d10f82 0x5e40008b8d0ec5 0x235c45087d9003e))) (q (q (w 0x53429485d30e16 0x3443e085bf0f92 0x7e369806c8003 0x5a000c7d90002) (w 0x1bec4d585610082 0x14f44ae81510636 0x16cc19681df0042 0x16fc20589c2802f)) (q (w 0x1f5406887c10f42 0x1f640a887d1002e 0x7c000850b0f06 0x81429c40018fb2) (w 0xb9c0584017865a 0x7e06887c105b6 0x1a2c30281c51565 0x7dc5208a490682)))) (q (q (q (w 0x1f62036c5310b7e 0x2260ef831b028a 0x25ec04bc27f0515 0x151a051c5df115a) (w 0x125c04b40a780de 0x125404bc1f70ac6 0x22b44bd801f10da 0x1f6437f85e10ad6)) (q (w 0x57c37d87a10ba6 0x1f5405382690776 0x1f440a0843301de 0x3443e085bf0112) (w 0x52044c0010f7e 0x2243b1881d0896 0x43df81df0636 0x11fc1d680148113))) (q (q (w 0xa8406a8201103a 0x51622d87d88163 0x1f5200fc01f10d9 0x1f042df804d143a) (w 0xe743ea404d81a2 0x16fc20a8a1d0fb2 0x7a0a8c0d10f82 0x22b43ec85e101ee)) (q (w 0xd243e881510dfe 0x1efc0588763074a 0x604487c90002 0x13a200fc167055d) (w 0x60a2801f0002 0xbcc3ec86d30449 0x2540a8401f8002 0x1b4c3e8834910da)))))))) (q (q (q (q (q (q (q (w 0x3443e084490bc2 0x5e43b187d90f92 0x7e04487c9003e 0x1bfc36985e30215) (w 0x5e43b1804d0fb2 0x9b400f81670df6 0x1f2406887c10002 0xcbc24640018112)) (q (w 0x13625587d8803f 0x11c3e4842b0fa2 0x600087cf0176 0x42db82cb0f7d) (w 0xafc0148782808f 0xa600082b9058a 0x226026812f0fa1 0x25ec29d80970f41))) (q (q (w 0x1bfc1738177115a 0x10cc07785d30fb2 0x1efc125854d0ec6 0x59c10b87830596) (w 0xae406887c10b7e 0x1f3c02687d10002 0xa601487c30112 0xa404480a70f9d)) (q (w 0xda403f87be8053 0xa40af87d502de 0x2243e7804d0002 0x6fc1bb81088053) (w 0x2a40a98279023a 0x13602b82b90136 0xf541d281bd0de5 0x46c07380ef0fa2)))) (q (q (q (w 0x195c30f8057009a 0x1d8c2df84fb0e16 0xb143e1824b0a9a 0x53402382cb0f7e) (w 0x415c80290f92 0x1363e280d10f82 0xf1411085e90fc1 0x1bcc17f84031686)) (q (w 0x1f440df83d5074a 0x26c07380ef04f2 0x195c0268a6b066e 0x16fc27d870b0c3e) (w 0x1f240a680d10f82 0x15343b180470052 0xae416287c30496 0x1e8400082cb0f7e))) (q (q (w 0x2ec3e740478f06 0x11e01487c9008e 0x215c026c1bf1775 0x85c0b484c100f6) (w 0x13ec38586570336 0x1efc06d85b70f42 0xae406887c10b7e 0xb43b1814d0002)) (q (w 0xa43e480bb0f9e 0x6000807f008e 0x72c1528175026d 0x8ec1bd821d0bba) (w 0xb624b840c8053 0x1972023c23b0ad1 0xe9446a407b8276 0x1824079836e80ff))))) (q (q (q (q (w 0xd5c03e811c8113 0x1924385861f00a6 0x69424540538e12 0x2a5c3ee407d8636) (w 0x179417385fa812f 0x26a406b83ec8153 0x10dc18c889f1222 0x207400a40b18a66)) (q (w 0x34615980148177 0x213a06bc31b0909 0x3ce43b888105e2 0x21cc155807301c5) (w 0x14d4290887b1096 0x24008830c81c7 0x77c0be40098026 0x1bc0d3840c8023))) (q (q (w 0x3de18d84428027 0x426077842d0235 0x7b429880e301e5 0x213a071c1f70a6a) (w 0x7b429085170a6a 0x1a2a079c1f7008a 0x8b408483431612 0x1c2c077897b0c3e)) (q (w 0x21bc3bf828d0dfe 0x9f441e8267052e 0x16fc10481ef007a 0x7b428b80e30a6a) (w 0x14840798011008a 0x2c245d5401183ee 0x1bc008403d81de 0x145c2d284288023)))) (q (q (q (w 0x220429081f703da 0x2ea008c5310022 0x16dc3a140e38636 0x42e253819e81e7) (w 0xe2097c4a70929 0x1dd201cc00d0ac2 0x2de400041378756 0x170c36c81459222)) (q (w 0xdc21a8136829b 0x1dd209bc4ab0ede 0x54650c88270282 0x1dec0a881370efd) (w 0xb340004137829a 0xc9405e83950be6 0x184430186890c66 0xfbc1f68019022a))) (q (q (w 0x161412d871f0ed6 0x195c37f88ad0b16 0x1c04389889f0e16 0x2f61a785bf0ba6) (w 0xd040788a610951 0x11c423b83b30d16 0x1c7c3b5834f017a 0x1634145870b0cae)) (q (w 0x16fc2e986ff115a 0x20341a88212817b 0xecc31a80f50102 0x1c2c32b847108ee) (w 0x1bfc45681f70516 0xcfc2df852b0ba6 0x6408a860a8103 0x7dc19f808107de)))))) (q (q (q (q (q (w 0x1c2c32b86ff115a 0x14ac2e98701113e 0x2f43b740818b7e 0x162c38f876b0102) (w 0x16340fb84cd099e 0x14f450b40818a56 0x1dfa07ac1df017b 0x1dbc19f87770756)) (q (w 0xcf4040877501ea 0x8fc37f86d70a22 0x5343bd81370ba6 0x2060fb852b0b7e) (w 0x6600c8115017d 0x207ac2c90001 0x1d9408ac52b11e6 0x12ac43940818102))) (q (q (w 0x174c06084331096 0x32c5308ade826f 0x1724253837e82a3 0x3bc19e88730612) (w 0xa2c28882db01ce 0x1bfc45686d716d2 0x16342638881026e 0x54e0fb852b0b7e)) (q (w 0xa2c0e281170421 0xd043458acd0c0a 0xfe0eb8a49007e 0x1bfc02f8145026d) (w 0x54c0ac86d90dae 0xda08bc52b0b7e 0x20209bc3ab0956 0x16fc5174117822e)))) (q (q (q (w 0x133c0a841458a56 0x2f140ac85110076 0x1b5c32b8a490c5e 0x16fc37f870b115a) (w 0xee04081f70a56 0x109c1d580bd104d 0xdc2558040817b 0x12ac43340bd817a)) (q (w 0x1a342e980bd0c1a 0x14ac2df803b00be 0xdf201dc1170102 0xec0fb852b0b7e) (w 0x1cfc201403b8102 0x16cc15080d513a2 0x2f600587e88103 0x45e19f8b1f0829))) (q (q (w 0x11920a8c7eb0fc6 0xacc23341539192 0x1cb403a82f502bf 0x1bfc14b881d0542) (w 0x59e2da827d0ca2 0xacc2bc833b0289 0x1d443b846502a6 0x16d440e82a101ca)) (q (w 0x222c16d8159098a 0xec0b388ad0dae 0x21ca0acc52b03ee 0x4543f58159029a) (w 0x212c21380d6829b 0x1bfc5bc85d3052e 0x9f436c86d71222 0x16fc29581f7022e))))) (q (q (q (q (w 0x56601d881d0002 0x212c19780d71101 0x53408b81590b86 0x20742df852b03ee) (w 0x35c3f941598076 0x2b1a0a8c151065e 0x1d403482d7019a 0x1184335805d073e)) (q (w 0x50400a836b06c6 0x207418d853d01ee 0xa2c0738ace80bb 0x8fc37f858d115a) (w 0x7dc29585bf0ba6 0x182034c03b103a 0x354390856d03ce 0x174034842b0016))) (q (q (w 0xec150814d0082 0x54c427405d82b2 0x22b413d82db01ca 0x8fc37f84c50b1a) (w 0x109c19781450ba6 0xec15085b500ba 0x16fc29581f7022e 0x20740a8814d02b2)) (q (w 0xec0fb852b0b7e 0x234096405d822a 0x1bfc14b40698256 0x140402e408d915a) (w 0x39c046828a822b 0x5418d8037083a 0x7dc2df827d022a 0x207411c805d070e)))) (q (q (q (w 0x11241f0408d8076 0x106c46085990b4e 0x18c4288833d1576 0x129c2e4852b0cde) (w 0x39c16d8936822b 0xe6408a828b04f6 0x172425383fd002a 0x1741c381f70b7e)) (q (w 0x23401d881d0472 0xc2435286be811b 0xb9c04b41158b92 0x541cc811505b6) (w 0xe1c3f984a707fa 0x23401d881d00ba 0x106c2d384b8812f 0xcf43f985c9094e))) (q (q (w 0x25c33786310a22 0xe1c0fb852b0b7e 0x236046803b00ba 0x140a04bc1a100e9) (w 0x4045674115870e 0x20741c3811500ea 0x17401d81158542 0x89c107403b811a)) (q (w 0x1c4c30d82a50be6 0x9ec336866f0cee 0xb0c2ed824103ee 0x4237822300bb) (w 0xe1c40e801507fa 0x3bc3cb408d894e 0xac03041178ebe 0xfa41ff812506c2))))))) (q (q (q (q (q (q (w 0x4961008217019e 0x243404083350615 0x4ae15081711206 0xdd20a2c1e50e6d) (w 0x2fc3b6847108ee 0x87411380830be6 0x97c2ed82a5054e 0x20e12e81c703b2)) (q (w 0xbe1ff802f1749 0x1a3204ac0950829 0x4ec123814d9122 0x29b403586a282a3) (w 0x424025860480d7 0x9141a1803d0d16 0x3bc0f9822d0486 0x1c2c30f86ff12f6))) (q (q (w 0x12e05089e8807b 0xd0437c817b05c1 0x1a2c2c682410a1e 0x9a050c2350cfa) (w 0x8d4050828b01da 0x7dc52481cf0c0a 0x3bc1a040278382 0x9c5b482850a1e)) (q (w 0x73c0e086050d16 0x2b0c55981f71492 0x1b5c4bd803b0872 0x1bfc456870b0cae) (w 0x16fc0fb852b0d1a 0x1460288214804f 0x1d32050c5c90889 0x3b6171892f05a2)))) (q (q (q (w 0x54e3c7856f0ebd 0x5661e780a507dd 0x51a0b3c5bf1661 0x2bc20a3c00f04aa) (w 0x7c43d241698a5a 0x2074180416f83f2 0x207442d807482e3 0x14030806882eb)) (q (w 0x1a616682e8800b 0x8e452c865b02b5 0x5e62d9851882ef 0x2d3c02085610709) (w 0x26ac010817912ba 0xc6c2d9853d065a 0x76c000417983be 0x13441ff417d9382))) (q (q (w 0x1240be809b0156 0x77c18d851306da 0x2aca0bec1791102 0x1ef40f6853103aa) (w 0x60e09d820d0942 0x60c40589c30f79 0x2204289817d0e72 0x7543de417d82f2)) (q (w 0x1041b1831300aa 0x77c18d85130276 0x1560be81791102 0xe2418d806f09e1) (w 0x2444011405580aa 0x1c2c38081d511ae 0x1484011c5d30f7a 0x5f61a7813b0eb6))))) (q (q (q (q (w 0x15424185230045 0xd3c0bc888102fa 0xf8c289813b0eb6 0x144c60587bc8047) (w 0x1560008023109e 0xb4c0b1813900e9 0x2ac3cf82170336 0x1ef202ac0550136)) (q (w 0x402a881f0576 0x2011c023109e 0x235c4be8055839a 0x21bc3de805f0e16) (w 0x15413240238046 0x8e59e802280ab 0x21c4a785f102a9 0x143c52081f5040e))) (q (q (w 0x14ac29e833d1102 0xc6c03e836d06ca 0x16042c58313068e 0xfcc43b884f0092) (w 0x29ac08f811907de 0x2b423c86211346 0x187c37f86d70872 0x244444f870b0c8a)) (q (w 0x1f63de805f0e02 0x20f43ad80270001 0x47e1618000810f 0x15c08e83770425) (w 0x12dc5a741558a6a 0x2aac43b82310786 0x20f43ad884f007a 0x66c043805f0872)))) (q (q (q (w 0x340228b26807b 0x14444081bf0b6a 0x404f8155076e 0x20f408f881f0496) (w 0x1c2c30f8bb50cae 0x21c16b843900be 0x202c01e8535069e 0x1f43cf8289135e)) (q (w 0x8c3f987bd10de 0x61c45d853880a3 0xc4c1f585b5001a 0x41c1aa8881071e) (w 0x18143458345043e 0x10e441e875b0c12 0x1c2432487010e26 0x1ef402b853500be))) (q (q (w 0x27c4878000813f 0x47402580ef00a2 0xf429a80571342 0xa244d7880b010e) (w 0x195c5da807d0f3e 0x10e402f870b0c3e 0x8c3f987bd10de 0x15c285884e80a3)) (q (w 0x21dc21980ef023a 0x16dc10b80db0206 0x17c385861f00a2 0x1f601187f30f7a) (w 0x14403e83b91015 0x290203ec0230fe6 0x14ac0fb8881007e 0x10ec41584cb02f2)))))) (q (q (q (q (q (w 0x22b441e81130866 0x1c2c32b86ff0dae 0x2744d0403f8b7e 0x10cc552801d0946) (w 0xc4c343823310ee 0x154c52584f306ea 0x20f43ad853103a2 0x18c405401d87c6)) (q (w 0x101443b84f501de 0xf5c08e809b0206 0x20ac5a780571342 0x5e42b0855f109e) (w 0x11ec23a801d1102 0x44c2a785f308de 0x1e7c16680510b6e 0x1c4c488861f00fa))) (q (q (w 0x402f870b0e02 0x27e01187f30f7a 0x3bc405804d00c5 0x16dc3de810310ee) (w 0x2eea026c179109e 0x1c641e875b00e2 0x4d40ab822b1775 0x17cc2a0855b00e2)) (q (w 0x274026846f0a2a 0x15c4d0811d0136 0x44c0bc884f1056 0x1f43cf82cd00a2) (w 0x1c4c32b86450c3e 0x402f870b0e02 0x176c01187f30f7a 0x11ec23a801c80e3)))) (q (q (q (w 0x22042ac85f308de 0x1442db85db00e2 0x403e879f059a 0x1c4c488870b0c3e) (w 0x1fcc3de805f0e02 0x26c02640718046 0x213c02b89a1023a 0x11ec00e888102f2)) (q (w 0xb342db85f308de 0x195c30f807d0f3e 0xfc38087131222 0x1c440f80311016) (w 0x14402f80010e16 0x7601187f30f7a 0x2684487809d0951 0x5e4427853500ae))) (q (q (w 0x156c2aa804d9102 0x20f43ad801d0ab2 0x202c01f8aa50cae 0x4038881f0062) (w 0x17c385861f00a2 0x1fcc3de807d0f3e 0x17a4079401d8046 0x21dc00680450a72)) (q (w 0x15c08e80ef1586 0x15644408179109e 0x27c00e84750be6 0x1f43cf82cd0b6e) (w 0x1c0438986570c3e 0xc4405803f0496 0x43858071103e 0x1fcc3de805100be))))) (q (q (q (q (w 0x156c026401d8046 0x195c41e875b0ab2 0xc4405803f154a 0x1440008071103e) (w 0x1e7c02f870b0c3e 0x8c3f987bd00fa 0x13600e85d70bb2 0x2b0c43b804501e5)) (q (w 0x213c02b811d01de 0x92c32b861f02f2 0x207c018880b007e 0x14402f870b00e2) (w 0x175401187f30f7a 0x14c45254023803a 0x161402680231102 0x17c3808911003a))) (q (q (w 0x213a00ec7bd0002 0x127400b81bf1776 0x416387bc802f 0x1ef2011c79f0156) (w 0x223c01fc701018a 0x21bc10b8023009b 0x195c00b402382ba 0x5e2af805f0e16)) (q (w 0x202c27f83fb00c5 0x32c10a81f7037e 0x135402b8535002e 0x5e428a884f0abe) (w 0x17c38586570b6a 0x14601187f30f7a 0x7d414d820d1471 0x84c24f836f1016)))) (q (q (q (w 0x195c3de8a770c12 0x1272038c75b107a 0x2d3c405855f010e 0x1e7c11883c30512) (w 0x2eec0df8071032e 0x16d430a80570a6a 0x227c39d870b0cae 0x1fcc3de805f0e02)) (q (w 0x21bc21c846f0046 0x7403a816b00a2 0x26bc01e880a80fb 0x68204fc7bd0512) (w 0x1e7c5368877068e 0x1f4427831b013e 0x17c380889f00ea 0x21bc01187f30f7a))) (q (q (w 0x6e4000402380a2 0x65c03840518a9e 0x1c2c2da801d032a 0x1c0444f86150e76) (w 0x14d402b843900be 0x9ac557407d8f7a 0x16d424e853915e6 0x1b12065c045001a)) (q (w 0x7941358a3b027e 0xcc5f340db83ce 0x2d3c06d83a100ee 0x11406585610abe) (w 0x31c4058087001a 0x16d416b82890f7a 0xf8c011801d0326 0x2cf402a87bc8067))))))))) (q (q (q (q (q (q (q (q (w 0x1363f980b3009a 0xce3cf834f0066 0x1e7c019809f0099 0x29b444f803e8067) (w 0x8c00e81931556 0x27bc27b403f8066 0x11e401f807d0fe6 0xc4c59c40338066)) (q (w 0xfe1d2823307d2 0xc4c1ac83bd0025 0x10645a783d7080a 0x3402280170136) (w 0x21dc0778b510236 0x1c2430f8649007e 0x17c02b85350e16 0x8c00e81930f7a))) (q (q (w 0x5e4415884f0b66 0x4e089803310de 0x1fcc00081cd1775 0x195c009880b01a6) (w 0x5e4427805f0e16 0x3aa009c03310de 0x1a740384017813a 0x65c0ca86570002)) (q (w 0x21dc009879f002e 0x14d43848649007e 0x740c980230b66 0x15c02f870b0c3e) (w 0x21bc0bc882b109e 0x2011c1130066 0x8c3f980ab058e 0x1c2c46b80130f3e)))) (q (q (q (w 0x16a009c7bd00be 0xb5c14485b70122 0x26a402584b28047 0x11dc3068911113e) (w 0xd3c18c80b100ae 0x202c011886f007a 0x20f43ad8289135e 0x187c38088810a62)) (q (w 0x4c3de805f0e16 0x29b40588aaa8047 0x64c41e875b08f2 0x17c380889f1102) (w 0xce00e80130f7a 0x213c02b88d90001 0x1e7c019886f0a8e 0x195c44081930046))) (q (q (w 0x4c3de805f0e16 0x15640ff401d803a 0xc40008b2f03a2 0xb340ff40238a62) (w 0x4019c1d10ab2 0x220429882170f3e 0x4c3de805f0e02 0x63a01ec01d08de)) (q (w 0x29b4405887700da 0x213c04f879f0046 0x21bc21c89a90162 0x1d6c00e846f007a) (w 0x22b44408531107a 0x1c0444f86ff0dae 0x7600987bd00be 0x75434b85590001))))) (q (q (q (q (w 0x244400e87f3167a 0x17c385870111ae 0x4c44087bd0a62 0x235c4c88780803b) (w 0xf600089510e16 0x26143c389f50f01 0xf43c480010592 0xf64a8870b11ae)) (q (w 0xfe01d856508c9 0x1e1c40e872d0f02 0xf43c282a108c6 0x16d40af8074808b) (w 0x1e042958b790f36 0x1e141758a7303da 0x24443858657007a 0x1e0201ec9510e02))) (q (q (w 0x1d7c01e8787004e 0x43c58723008a 0x8f44bf403d8f3e 0xa7450240458386) (w 0xf601e89688097 0x124a026c2e704ad 0x15442484055806a 0x11f41c8839280b7)) (q (w 0x7dc00c405f88b2 0xf6439f40199142 0x1b62d980630806 0x113406a89250101) (w 0x192038c32d0b66 0x45c2dc40778832 0x1f64a886ff115a 0x2063cf856b08c9)))) (q (q (q (w 0x1e1407a80450031 0x804040812b0f02 0xe7429480950ebe 0x1e5c1a4878f085e) (w 0x11240c48787088e 0x1c8c26a855f055a 0x235c37f88ad0f16 0x16cc4a8870b0cae)) (q (w 0x663cf803d0f2a 0x40bb80f51189 0x235c100812b0f0a 0x1e542d989510e16) (w 0x4ba022c27d007a 0x22b4505807d05b6 0x15943cf89510dfe 0x5040a9407d8076))) (q (q (w 0x11403e8785026e 0x1e542d9827d0842 0x1e22022c79f007a 0x1e140008991009a) (w 0xbac2e580e50536 0x1c2c46b80450f0e 0x113a022c79f12a2 0xeec07e82af0ae6)) (q (w 0xf43ca856100ca 0x1e02026c0190f3e 0x1082022c04d008a 0x1e542d98787007e) (w 0x114026879f007a 0x17fc03b403f8f02 0xbec15980350c4a 0xfc17585cb00ea)))))) (q (q (q (q (q (w 0x16cc3cf8019008a 0x125200cc03d0f2a 0x2de436982b300e6 0x1c04488800100ea) (w 0x1e0400c879b12a2 0x148c03940198f3e 0xf600e877e806b 0x3ec093832f00c1)) (q (w 0xa6c5d686c50096 0x1dfc2da8813103a 0x10d402c403f803a 0x1dcc29e809b109e) (w 0x16d401f81e5127a 0x4011854f1102 0x642ed84790be6 0xa2440f8b2f0efe))) (q (q (w 0x1c043898031003a 0x2de44404023818a 0xfe0cd80188063 0xcbc00f82f9024d) (w 0xb5c15080cd003f 0x672022c03d0336 0x156406282cd08f2 0x43de81d10a62)) (q (w 0x12e02280191102 0x7fc026c46f014d 0x156406282cd0e02 0x11400c804b10de) (w 0x2204298800103a2 0x25ac4e840458f7a 0x35415082010ada 0x7442ac84f30626)))) (q (q (q (w 0x14c400e877f0002 0x1c0448880451102 0xeda025c7bd018a 0x8c4d780010ab2) (w 0x213c440804b10de 0x2ec2022c7bd008a 0x12e02285b5120a 0xf416b82a1018d)) (q (w 0x16602285b50032 0x207403882010009 0x79c0f286c50542 0x29fc0424005808a) (w 0x10d40128a9507e6 0x14e442783130a6a 0x20f43ad800d04ce 0x1bfc02285b509c2))) (q (q (w 0x153c44f870b0cae 0x11e42f985550ab6 0x314380871310de 0x3602c82cd0f7a) (w 0x14006852b1311 0x176c3858657037e 0x31440e80c30482 0x12c168881f0f7a)) (q (w 0x48a002c0010542 0xa2c27f80e70056 0x342f981f70a9e 0x1bfc45683e308f2) (w 0x30c06287010e26 0x16b43de8059059a 0x2e9c13b824d0d8a 0x21ba006c0450b6a))))) (q (q (q (q (w 0x2074002800d05fa 0xb4440f82410bb6 0x11400082a10096 0x188408a8876800b) (w 0x1404d80d510de 0x1ef40628701113e 0x3ec0a2400580b2 0x80423f806d0ee6)) (q (w 0x202c011886f01aa 0x16d43de82a1000a 0xaf2002c03d008a 0x22e4163400d884e) (w 0x1fcc09d80b9001a 0xc41c54023800a 0x1c040ba891102f2 0x80416c80c504a2))) (q (q (w 0xae094829f000a 0x14c442782671101 0x21bc01185350a56 0x53c00e877f0056) (w 0x1fcc0ae8508803b 0x340234023800a 0x8c4278003103e 0x7400c80050fe6)) (q (w 0x143f982c9053e 0x12bc23581608007 0x604017880901fe 0x85c09282010b3e) (w 0xa7c001886f019e 0xf400e80190336 0xe3de880b0002 0x2006c2170031)))) (q (q (q (w 0x2cf438588d713ea 0x143f9827d052e 0x62002c7bd0006 0x68c00c401d819e) (w 0xd341ce87b88047 0x152015c7ad0a5e 0xe1c00a83fd04da 0x1192017c5c9094e)) (q (w 0xd743dc40318af2 0xcbc01587ad109a 0x542ff840d0082 0xacc03985750aee) (w 0xf8c15c807508ca 0xf601887b50856 0x1d42c9859507b5 0xf8c01786d3007a))) (q (q (w 0x176c16b80190002 0x23c400282d10f4e 0xd24015403d8ec2 0x10940fc89428057) (w 0xdc1e480458952 0x1c5430a813d0aaa 0x227c0dc842107de 0x16d402888ad0116)) (q (w 0x1a343dc86ff0e02 0x11e439387a900d2 0x172405684390bb6 0x1eb43d285bf0482) (w 0x178c01c8a52808f 0x1cc3dc85a50b2a 0x11c1a6852f0216 0x1ed425384570892))))))) (q (q (q (q (q (q (w 0x1425587ad000a 0x90403540398f6a 0x24f40b28a730f4a 0x16d42ed835b0a7a) (w 0x11c015868c808f 0x153c3dc87010026 0x18844a3857f113e 0x2b401c84090b7a)) (q (w 0x1e9c2ed803d0872 0x416b82d10032 0x63449d40138572 0xa6c13e800305d6) (w 0xfdc15740038492 0xc408680630566 0xe942db81470366 0x92449d8a7305d6))) (q (q (w 0xc00285cb0536 0xe00987b30402 0x169414581ed0bed 0xb6c37f85fb115a) (w 0x59c2e9807304c2 0x3bc002802b012a 0x16f400187a50482 0x77c3da87ad0692)) (q (w 0x109c1008761074a 0xb443d380130f66 0x23c401883e88007 0x17dc0f68a230ec2) (w 0x15642f9846f09b6 0x16dc15c839d0f72 0x176c00080130f66 0x1bfc45680050006)))) (q (q (q (w 0x10241a487010e26 0xe616887a70482 0x11fc0188b6d0029 0x1d8425d80d511e2) (w 0x1ecc01c833f0452 0xd3c00280030026 0xc621786ff12f6 0x39c0c6833f0ea1)) (q (w 0xbac539893b03da 0xc43d2829b0492 0x14204842f0056 0x2dd2018c6ff069e) (w 0x112409b819f08a2 0xc42e94039894e 0x16f41a7802b085e 0xc00280390f6a))) (q (q (w 0x1192015c0130f66 0x23c406b4031806a 0x1342f940358ec2 0x16f42e987010e26) (w 0xc401a84330ab2 0xac3d681410f72 0xae400280390f6a 0x176c00080130f66)) (q (w 0xe00182d10f4e 0x4e29185bb1649 0xae03a806f01a1 0xa9445182190261) (w 0xd605684728063 0x2e445088911335 0x296421a85688073 0x1f6c40087fb0f4a))))) (q (q (q (q (w 0x148c29587b8807b 0x12e2978a68808f 0x1fa2026c14d12f9 0x17ca028c0ad0156) (w 0xc0202ac4770aae 0x1d9a02cc2a105a2 0x186400880314da 0x209c213831b0055)) (q (w 0x196255802b8226 0x1a62f082950141 0x1ad2036c06f07f9 0x1a403683bb04d2) (w 0x19430683ab006e 0x10ec213802b094e 0x19613489708057 0x192015c02b0009))) (q (q (w 0x15402d40658b66 0x29d453584730cc2 0x187c44f87131332 0x1bfc3858701115a) (w 0xbc3b784390d1a 0x23f4002884700de 0x1cf42ed8479058a 0x16fc0a783e31042)) (q (w 0x2343b740558a62 0x142108027069a 0x18842f988470a9e 0x1cf444f87130002) (w 0x11e42da827d1042 0x15442585db058a 0x137c00240558f5a 0xd2447e85210a56)))) (q (q (q (w 0x16e23c87ad108e 0x14ac034c48f0009 0x1f8c139876e80db 0xc244238b1d1646) (w 0x1c623c85e505ce 0xe7419284cf15dd 0xfb42f9884b072a 0xf1c44f87130066)) (q (w 0x2942e986ff0e02 0x16c21583cb016e 0x207401788470692 0xf8c410873d0002) (w 0x11e42df827d029e 0x203c16285db0482 0x1c02019c06d00e2 0x1dbc056868d00aa))) (q (q (w 0x1c440785bf0066 0x2074017403380da 0x54405c876f00b6 0x1c440780330fc6) (w 0x53c1f1806d000a 0xa84390402f84fa 0x98a019c0d50402 0x82c31c40558536)) (q (w 0x2cc077842d1066 0x62008c2390022 0x3e403a405b96b6 0x235c0c8800080db) (w 0x4434640718e16 0x3dc255877b10e6 0x1c409d807b1096 0x12008c15d000a)))))) (q (q (q (q (q (w 0x2ac16340718152 0x10642d5806480ef 0x14f44d5895d0012 0x840ef832d0636) (w 0x9242e740098b66 0x3bc05140218536 0xca456c40658866 0x1ee2d0859305e6)) (q (w 0x185203ec29f051d 0x37459a4081886e 0x21e14d80ec810b 0x302046c0b90db9) (w 0x16f406c40918b76 0x2762c180e8812b 0x12fa04fc32f01c5 0x17040b440a18606))) (q (q (w 0x6e216801a8147 0x722052c43b0961 0x17043a840a78b82 0x2c621981668153) (w 0x19205bc2cd1099 0xde401440658b8a 0xc616080308053 0x1205cc5e50009)) (q (w 0x172400240c18b96 0x3162f080048187 0x12063c5e30009 0x1cc00240cb85de) (w 0x33e2b5800480e7 0x12068c2ed0009 0x125400240d38566 0x3662fd800481af)))) (q (q (q (w 0x1206dc5fd0009 0x4e400c40058bf2 0x336066801881c7 0x62073c2d70031) (w 0xf0c00c40e985a6 0x66118801881d7 0x522076c14f0295 0x53c07040f3829e)) (q (w 0x3d60a782d881c3 0x15f2041c23b0105 0x131c05340f980e6 0xfb207dc56500e6) (w 0x1c07040fd9202 0x15c0b689a28207 0x159406b410b886e 0x7400683fe821b))) (q (q (w 0x32e06580d8822b 0x45e19f843106a9 0x149208ec4791639 0x496039811f834a) (w 0x1d843b289910ed1 0x4ae0688074824f 0x1d406880d301ad 0x4c60738054825f)) (q (w 0x4d6060863b01b5 0x4de03a80ff16b1 0xc072c12b01c9 0x31c0628a448273) (w 0x48c1c38110827f 0xec0394111825a 0x4b641385d28247 0x50630684350edd))))) (q (q (q (q (w 0x2c20a2c12b01ad 0x34c03a41498482 0x32a0a6c0d70297 0x30c03f40cb8182) (w 0x30c002407f8a02 0xf2c07e40058a02 0x15d409740fd8b7a 0x54603e8074829f)) (q (w 0x3620a9c50101b5 0x34c5ce41558256 0x114409f4157870e 0x5320b0c0db02bf) (w 0x59e295816380e6 0x3820b1c63b02c5 0x1034003827704d2 0x1bc0a381650366))) (q (q (w 0x4d42ca813f04da 0x30431d8bef0492 0x39c08981630296 0x112003c80701ca) (w 0x15541e480c30a02 0x17cc09e83ef10e6 0x1ac040808b006a 0x20d43a98479015a)) (q (w 0x206c12085bf0bb6 0x1bfc45680370056 0x2443808713113e 0x125c08640359096) (w 0x11616d841315f2 0x21cc0778719067e 0x25ec01a886b00fe 0xdc04886ff115a)))) (q (q (q (w 0x16fc425802b02e6 0x3e201ac81b0482 0x1ae18d81a5029e 0x3bc2e988b10515) (w 0x12040c5bf0866 0x204439850102be 0x9c2b2886b03be 0x1ac023803b03ee)) (q (w 0x1ae12088350ea6 0xe94280845108a9 0x3bc19b80de8117 0x21ac2db808b10e6) (w 0x1c4c2f9846f08f2 0x13ec38587010c3e 0x1ac425802b00ae 0x16fc2ed88350ea6))) (q (q (w 0x187c19b406b9036 0x4b402b870b01be 0x20d43a9884b173e 0x3bc21985bf0226) (w 0x7dc092408b90e6 0x3bc40d82410516 0xb6c0b340df90e6 0x1bfc19b85d30062)) (q (w 0x19c445686770c7e 0x3bc04580df0cda 0x20d43a988730866 0x206c12085bf0bb6) (w 0xc6c1a380968063 0x140417a80d68117 0xc4045803500e6 0x1ac2a785550ab6)))))))) (q (q (q (q (w 0xb4407380070f72 0x1e07282b90002 0x1e74018c0e300e9 0x1ae2b28122806b) (w 0xa6c40387b9029a 0x140406b4097800e 0x1c17b809681bf 0x25e035812e800f)) (q (w 0x92431d80c1026d 0x1ee2003c0070ef6 0x1c070c807012e 0x40404f8ace800f) (w 0x7a071c387056e 0x69c09a401f903a 0x6e00d86ae81cb 0x13207cc2e501b5))) (q (q (w 0x1404439404d8276 0x6e059801a8203 0x201c008c0110f71 0x2ce43580070fde) (w 0x3dc067807b02a9 0xff41cb81a7148a 0x3408a83e9107e 0x8e011801d0402)) (q (w 0x3a4180407b8166 0x21aa059c03f05ca 0x4600387ef0022 0x210c33d85471095) (w 0x1fbc11c82c90f72 0x159c57c410d800e 0x2c607780b1067e 0xfc008800d0219)))) (q (q (q (w 0x201c03d877b0002 0x212c0f680428023 0x1343bd80f702a2 0x4ec435815d02ce) (w 0x1fbc42187b90592 0x4431d8001000e 0x3a401889788087 0x212c15d881b0172)) (q (w 0x8c006877b0a8e 0x1fbc3dc803f0086 0x460088001000e 0x47a011c0d3013d) (w 0x3fc4974043829e 0xa7c094807501ea 0x10cc0808160809b 0x21ac38085d3084e))) (w 0x1dec03b84f7111e 0x18ec0b38001009a 0x4ec3dc80e10182 0x1e00880070fde)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,44),(1,12685058088),(2,16779165911),(3,1867876),(4,15369674953),(5,14228562004),(6,14832803868),(9,486445391383560228),(10,122060287901856),(11,84628054391810127288229896),(12,14832738332),(13,27808503967441504933453830),(14,117108257234972),(15,905326891543765140),(16,1107989974555746485),(17,13490184345),(18,126033652970105136648265733),(19,255041340201673087950111580166),(20,427412432494233002523461965661257422913540),(21,729113),(22,120960239009887),(23,7379080475038257061917),(24,12550627356),(25,1031441424804249753),(26,1126003273486450716),(27,13423403111),(28,31132976130364993710759965),(29,60480052191273),(30,524947029810990517528172085293),(31,1318940),(32,14362927207),(33,15973556326),(34,68628332158666015953029398466478465046),(35,15301681255),(37,1693418337856053321),(38,1107986125727932445),(39,1053962173800874068),(40,954862078995406869),(41,933438224939442465862746030097),(42,12617965749),(44,855786745685606553),(45,8080529691580627828764),(46,257522661405694339059005366313),(47,31243254980791500466026962273795002182594097332252),(48,102766590828570214299779101),(49,1098978926540390548),(50,124825428221363991295082521),(51,65139433188284270213428723535915065379),(52,102),(53,16039469097),(54,60453080103210646802423940),(55,161),(56,16510730427),(57,1957990),(58,158),(59,11363433064927097757721),(60,1387141674135920659),(62,100616455315609),(63,14430150854),(64,3837314610739093487641),(65,4237569033550287725877699522990565070368604166),(66,8707894644215914078341),(67,135252481073333),(68,14456693229382109350876470473903882244),(69,1761481),(70,1878049428829806621),(71,9224227824150619791507),(72,206715098832921),(73,117658147291287),(74,12618036868861838114889),(75,450601),(78,108202698242185890940477463),(80,32039855012065095822385156),(81,108202919603130170765549609),(82,32644723700693638750437401),(83,495452590436966473),(84,1022569908321459731210048946198),(88,562207284484390442191015498572854142058521),(89,12550864924),(90,983017480915942727563469889542),(91,302088805383581433824610197533),(92,2056379),(93,122060287901849),(94,14227767348),(95,1703885825068828578298268649308164),(96,2023607),(97,2023639),(98,2056427),(99,2056411),(101,137454926913719),(102,99516071190556),(103,1958123),(104,1564831),(105,1826975),(107,15973728446),(108,137455464202430),(109,137455464071358),(111,15973671102),(113,968375085693132953),(114,16779010231),(115,12685058076),(116,12685107228),(117,14832853020),(118,981886983952621597),(121,981871590588432413),(123,14765596825),(124,137455464071355),(125,131398418227273),(126,3837337146881655611460),(129,7822153657564995403805),(131,4353791929502516191257),(132,84628017489329074265554952),(133,84627943648301887720202260),(135,963870386419859607),(136,455616946485482163241080733832),(138,972894630654976028),(139,812120101642940573180854738952),(142,468422195707027485),(144,463926290647785517),(147,11364032117902022123544),(149,191),(152,12282404892),(153,15237542083521692524599),(154,16779034807),(155,1107989974220161177),(156,12349513768),(160,954873082366599253),(161,137451571470483),(162,1949918),(163,9076653869361651671143),(164,3837314614587988303897),(165,223),(166,1949886),(167,237),(168,12282282137),(169,137455464014014),(171,118210788843673),(172,12544200349672429297683),(173,103366307266588),(174,14831755317),(178,11208507495),(183,100062470660131),(184,104466222612633),(187,100059115315228),(191,463922444504809545),(200,1387138925357015081),(211,1827035),(212,1004359347591594057),(215,120960776249504),(216,15237474508084322050083),(217,11208532071),(218,963886878691106900),(220,126034501587908512199188500),(221,619044375591205964700001157223),(254,59488916131983744046680402108340305954),(256,14564368537),(291,1387141124380139545),(308,14832804045),(312,846777897163456660),(317,11437445230550093021225),(322,1396149973036613654),(332,126033911292098154500366356),(347,14967038111),(370,1564859),(387,25692736069540179337207812),(391,117112149655684),(392,125909316288644),(397,1712329),(398,32644797613785567904186404),(403,11953940565911115702276),(407,14564270233),(412,1026932878649893001),(413,122059750637657),(422,13422633063),(451,14564384921),(473,1769972933713297474),(477,14832853205),(482,14967070935),(488,122060287877280),(500,120960776274080),(510,122060556402848),(518,122060556337312),(522,206715098947657),(523,103366958029716727928602697),(529,12482740282),(564,32644834507274264206811172),(589,2324550987356571828230),(596,262470491963644302907209203716),(598,1837528577391214637),(606,1053963823135244342),(609,122059750637661),(612,1711427238203187245),(622,2474711493702446693361194245783597),(637,1693418336983523369),(640,1827031),(654,8560320698775345209508),(671,122060556312736),(675,120960574890144),(676,8191345278307034988696),(692,26599061526401721494249513),(694,959367885968539784),(696,846816276540025465240675852361),(770,14499438098204019703812),(776,15089733908562725355524),(783,3547417),(797,1564855),(800,36876037982439517922369577),(804,3514697),(807,130307497607301),(810,169328750534692),(811,3547433),(819,1387138925356883993),(820,113944653095951862753304596),(826,3383611),(833,1053962173263822902),(838,1693418338057363481),(846,10920940890739064381445),(852,2190757759251544686370865824809028),(853,995415378645057565),(859,31435871731112846156939289),(875,3383655),(887,819744202422255670),(892,12617996332616766644249),(899,113945095817803035383988232),(905,3416445),(906,1531273906991308820),(910,8707894651364685938852),(1011,1053962173263806516),(1038,1319065),(1043,117661167190105),(1047,900819991233503286),(1074,123615100264523036400721926),(1095,3416373),(1097,227807566732857313112659238932),(1103,3416405),(1104,1387141674270367764),(1109,15302172819),(1110,3383607),(1113,169328750534676),(1116,169882466189400),(1120,9076793500193768792262),(1122,11363464594523139973161),(1131,3547445),(1145,3837386668333332799529),(1150,468424944620576788),(1160,3416421),(1163,954846687443263509),(1186,32644834507276463230066724),(1190,124824837894019089818902553),(1201,46527969874944918816594938571400577032),(1205,13423124617),(1212,1126003273486491802),(1213,3383639),(1215,3837319117087701352484),(1224,1387141124380270633),(1230,60453338465720667601051796),(1251,1387138925357015076),(1270,16040419490),(1279,1099004218328064201),(1283,8154447273364238590130),(1292,117657945448533),(1296,1112518865702125732),(1302,3984960646214125461545),(1313,963857191877664917),(1321,128657491853352),(1322,10920940903933203914757),(1330,11363577188362718978073),(1334,1531271707766267929),(1339,1333122667058061320),(1340,9003074083389556687011),(1350,99517815881782),(1376,10920940922625841242120),(1377,10920936402533539455001),(1397,12618536781614682906631),(1404,1022571721747150195846537592854),(1409,110627633467188045274226724),(1425,3837337146331765121049),(1428,3837319117087835594788),(1429,819684822552518693),(1445,1112518865903722660),(1452,9076653868811560362134),(1471,99139185693987378546917393),(1474,8449428540408032542774),(1475,1031423831544315944),(1482,1053968221517553861),(1499,9224227824150620053674),(1508,11363577188362450542617),(1527,1107989974220185766),(1528,13208332681419566948390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446916 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x12008c0b90195 0x1aa2002c0c5019e 0x156418c84dd0b0a 0x11e416680b70b0e) (w 0x27e05c80f880f7 0x15f205bc5010186 0x25ac08840cb819e 0x7c18088ab133a)) (q (w 0xfc06682a104e2 0xc4158401f81ce 0x2e4172824b0063 0xd8419c40cd81ce) (w 0x4541f4856d072e 0xfc100801d053e 0xb9402c401d801a 0x136060804c80b3))) (q (q (w 0x38616880b9176d 0x6ba07ac5010eed 0x8c03a40f984d2 0x4360a583fc8203) (w 0x1eb4280804b0f69 0x1cc095804301ae 0x76c4e3888f0e02 0x10e2df87a30242)) (q (w 0x10c025c2a10271 0x400380970ec2 0x25e06784bc8087 0x1f40b2825316b1) (w 0x1ec3fd407d81fe 0x109c100832f017a 0x7e00f87da80f7 0x200c07b842f0ff5)))) (q (q (q (w 0x11bc213810c817b 0x1564164894508d2 0x1c0e88531103a 0x1f8c18e87ea81ef) (w 0x7b401180e300e6 0x39c0a88075029a 0x3dc00f829f0602 0x74440e85590086)) (q (w 0x7e09580070002 0x109c1fe85010179 0x1344a2846908de 0x14c440e855904b6) (w 0x2ea011c2cd03a2 0x1d40a680d30af2 0x92409b407b80f6 0x8c03d80c1009a))) (q (q (w 0x1c298812b003e 0x103200fc0010086 0x1d40a680d30af2 0x1e8c00e87b302ba) (w 0xa7c1808003009a 0x207400f87a50c76 0x1404413401d8086 0x109c1f483fd0636)) (q (w 0x2514234846f00de 0x74429885590592 0x130c320401f8ec2 0x34c06b80730af2) (w 0x1da42ed806f00ea 0x1d9402a80870572 0x1d9c060863b003e 0x10c003801d0ec2))))) (q (q (q (q (w 0xac516401d8002 0x15640a580d700e6 0x7400080070256 0x17642eb80a0803f) (w 0x17cc07d8b23071a 0x281c16687b514a6 0x33c066824b016e 0x4c0ee840d08de)) (q (w 0x1c0448884ed0e26 0x15e400a84270ba6 0x1bc09087a30006 0x35c03984c70ab2) (w 0x1e9a011c5bf0296 0x1c0438980230992 0x5423784270ba6 0x1bc0238579081a))) (q (q (w 0x52c09580d700e6 0x8e00385590b7e 0x4a021c00300a9 0x35c039806f0676) (w 0x2943d6831b0296 0x10c3d181db0592 0x7c01187a50c76 0x7400380010ab2)) (q (w 0x4e0618152800f 0x3e079800f13d9 0x18ec060807d00e9 0x7e0958170803b) (w 0x8e073805502b5 0x30c06383c501b5 0xfc0068546808f 0x1560788088809b)))) (q (q (q (w 0x1c5425483b300cd 0x1384003406791fa 0x19624b806480e7 0x1ee06380c50fcd) (w 0x1a03ec0c701c9 0x16d400340878656 0x28627f80068113 0x1a052c4f9000d)) (q (w 0x1cc19340b78ac2 0x2ee29e800680e7 0x1a05ec1e5000d 0x13f400340c783ce) (w 0x3962af800681c7 0x1a078c71d000d 0x27fc00340f39442 0x3ee5a5800681ef))) (q (q (w 0x1a07fcb95000d 0x2e1c003410d970a 0x45653c80068223 0x1a042c085000d) (w 0x1474003411f8c9e 0x2600480068243 0x1a019c033000d 0x15c38340078622)) (q (w 0x208401584fb0a6a 0xff2091c303060a 0x1f9a092c1a70776 0x16a094c0eb0032) (w 0x16e12882e301d2 0x4b617180e90061 0x3a44bc80930375 0x1e8a049c0b900d2)))))) (q (q (q (q (q (w 0x1f7c3978765004e 0xd2013c0690fb6 0xd612880e90bce 0x3de2d2859501ed) (w 0x1eca00ec01d00d1 0x52c206404d809a 0x1e8c026815d0636 0x3dc03d404d807e)) (q (w 0x9c03a80d3026a 0x9e00080090fd2 0x109c18d814b0029 0xfc0bb801592fe) (w 0x1a40e682c90a56 0x4b407b804e825f 0xd602d8251006a 0xd4211823b0029))) (q (q (w 0x734164852b007e 0x560348009025e 0xd621180b90259 0x109c4bf82370476) (w 0xc6c00a815d07d2 0x734164852b007e 0x40138069025e 0x32c5294015809a)) (q (w 0x103400c814f01d6 0xfc18d80bb0296 0x15940a7857c8033 0xc6c05d815b0076) (w 0x4c400c80e700d2 0x3a00ac101002a 0x3841588047056e 0xb9405c809f00e2)))) (q (q (q (w 0x3e061824b05a2 0x1da00cca190369 0x43d9852b1172 0x16ec00a87750fd2) (w 0x9e034808b0032 0x14447e852b0f45 0x1a400a87650fd6 0x3040a5809e808f)) (q (w 0x6c44987a50846 0x2bac3da87610796 0xa642e986b10a56 0x16ec02389170cd2) (w 0x9c23c808b0032 0x1a400a8001059a 0x281c355401b8012 0x8dc16d8423010e))) (q (q (w 0xa2c142813306ce 0x141402481930a92 0x42408c84970a0e 0x25ec30f86f90822) (w 0x3bc35186ad115a 0x1e9453683cb11fa 0x11e402187b50006 0x6405d831b0b76)) (q (w 0x22c0208001059a 0x1a400a800b015a 0x162c52a80668007 0xfcc1f7855b0aaa) (w 0x195c44f81b902b2 0x1c04416874b0dae 0x1a3447e86ff0e16 0xd3c05680030a56))))) (q (q (q (q (w 0x16ec00a800b08f2 0x1a404580190002 0x1a42958ac08007 0x18c0d98bee804f) (w 0x9c3b3863b0182 0xc4c32b83670092 0x23f407e870b0136 0x1ddc3b0852b0ba6)) (q (w 0x2c23c80890006 0x2ec18d85bb002a 0x1a404580410032 0xe08080090036) (w 0x1b5c20b858b0145 0x1dd2004c06912f6 0x1daa00ac02b0282 0x6603485bb0246))) (q (q (w 0x6e3b3807702ed 0x9e03d812b0025 0xdc413807f0029 0x2c43da401580d2) (w 0x1e9c378807f0052 0x7640e388650f66 0x199c4508bc90166 0x1e9415182391652)) (q (w 0x1ea439387ad006e 0x235c03c86ff0cea 0x16ec1a685d30e16 0xb243b08003002a) (w 0xae03487a30002 0x1ecc04f8a650f4d 0xc01b807f0a02 0x18ec049404180d2)))) (q (q (q (w 0x117415440438182 0x162c2568227012a 0x193402f81fd0be6 0x71c30886050052) (w 0x22cc32a8a65015e 0x10c3d3823b0bb6 0x25ec33a87a90e4e 0x1c0438986ff0dae)) (q (w 0x9f403c87090c92 0x30402087b5067e 0xd342e9870b11ae 0xb243b080150b76) (w 0xa603480030f5a 0x16340088565014d 0x2ac123825f0f4e 0x30402087b50052))) (q (q (w 0x174c38588d70056 0xb241a687ad0ec2 0x542dd87a30002 0x1f6a014c0690006) (w 0x1a43f187651586 0x64400d88c48057 0x235c01580010592 0x14ac2e9870b0cae)) (q (w 0xc00a85bb0052 0x169c4b1401b80d2 0x1fc280801300a2 0x9c094853e8057) (w 0x1601f8501000a 0x10342b284970011 0xc3f1800d029a 0x3600287eb007e))))))) (q (q (q (q (q (q (w 0x343f484530ae1 0x1fac19f8107077a 0x1bfc4bd803f000a 0x542dd852b0ba6) (w 0x1a43b280030fc6 0x18443448072800b 0x41c1c7869d14ee 0x29b419f8017022e)) (q (w 0x4002802b0fd6 0x1cbc3f1876500ae 0x195c30f8019006e 0x1924380889f0e16) (w 0xa429585d30e12 0x18ec00180150b76 0x16034801b0182 0x264446282370069))) (q (q (w 0x1c2c46b80010592 0x542dd852b0ba6 0x6c01480690006 0x3fc078400d800a) (w 0x35c09a80cf0b4a 0x29c3bb40178c76 0x1634008807f0aca 0x23143b781270eea)) (q (w 0x1c2c46b803700ee 0x542dd852b0ba6 0xb2c046800100d2 0x1c0400d8005001a) (w 0x16ec014852b0ba6 0x160348003002a 0xb6c2c581a901ad 0x1b5c04e828717e2)))) (q (q (q (w 0x10bc37f80a9115a 0x14a42dd8415067e 0x14040a2400d80d2 0x7dc035800d0fd6) (w 0x1f6c00187e30f46 0x55c03a401180d2 0x76405f88b28033 0x5bc1e583d311ae)) (q (w 0x340bf870b1652 0x14043da8415085e 0x1c9c16480d7092e 0x20a00dc0690f52) (w 0x235c38985110506 0x1c0433a86d715f2 0xcfc21786ff0e16 0x1a416485bb082a))) (q (q (w 0x9c00c87b4804f 0x1c9c089801b0aca 0x168c04f40198f52 0x3a403a803101a6) (w 0x643d3401b8172 0x1a41a680370f5a 0x9e47980688033 0xd34013801b0031)) (q (w 0x15200cc0690006 0x7ec079841316fe 0x6fc0ec81c7092e 0x3406c897b0c92) (w 0x1bfc3848b2901ae 0x10bc07280cf018a 0x1ed45298415067e 0x1fc10080f9024a))))) (q (q (q (q (w 0xdc00c80390f66 0x1eb4164881d0b76 0xd3401387a90e4e 0x409580690006) (w 0x150458140198022 0x2d434180a70dda 0x80407c81250b1a 0x20042b488d70cae)) (q (w 0x105408e842f0e16 0x1a43fb87330592 0x30c04f803c8037 0xc01b807f0a02) (w 0x5dc2b4402780d2 0x9c401842f0036 0x643fd87a51656 0xc1a680010592))) (q (q (w 0x140348011103a 0x1aaa002c005003a 0xe1c1fe83d11182 0x12008c5010186) (w 0xc3d640198096 0x7ec0bd849a8037 0x1adc4a6841300a6 0x3c3da833f01de)) (q (w 0x1c9c00287a7019a 0x9e03486ff12f6 0xcfc0a480ef0089 0x1a44bd85290b76) (w 0x15dc2ba80a48053 0x140400980d70b4a 0x14044807501a2 0x109408280748027)))) (q (q (q (w 0x30c009811107ba 0x9c01487b50a02 0x14a43b080910dfe 0xc01b80150036) (w 0x4e03485bb000a 0x1da43bb80c300e1 0x35c03288468037 0xc06682e5001e)) (q (w 0x37c4234027800a 0x90413d808105b6 0x7dc3b78027101e 0x1bfc456803b0aca) (w 0x14ac00180150ba6 0x1a2013c0690b76 0xec2b2801b1586 0x2b0c07a401b80d2))) (q (q (w 0x90413d82db01ae 0x195c013800d0036 0x174c37f870b115a 0x14ac0fb8565002a) (w 0x16ec00180130076 0x563d2801380d2 0x1c08a857b01c5 0x9e404780dd0dde)) (q (w 0x14168824b0112 0x43200dc0b905ca 0x45c189801b0286 0x2e4007880300c2) (w 0x227c02b852905a2 0x8c38486490e02 0x16ec41784fb000a 0x1d9c00a80030ff6)))))) (q (q (q (q (w 0x46a007c0690026 0x11e408583ef060e 0x227c02b8025015a 0x2dc07286828037) (w 0x35c06c81a701e6 0x24037802c804b 0x200c3fd8565012e 0x1a4001803700fe)) (q (w 0x1a0c05b80a08013 0x940d385a5018a 0x32404c402581ae 0x3b4087830f151a) (w 0x34c05e80c7021a 0x4ac06b8025034e 0x41c18983bd0012 0x1fc401833f022e))) (q (q (w 0x40d8801b1002 0xdc011800f0fea 0x15c29480050112 0x1c2c30f86ff0ece) (w 0x13ec38486490e02 0x4c3fd85bb105e 0x2603480150006 0x25ac2b6400f8032)) (q (w 0xa8400180d50066 0xa8400f4013800a 0x17440b4015800a 0xbc0a6800d05b6) (w 0x7dc02c80010a56 0x2074008803b0aca 0x39c23c8003006e 0x14009800b002a)))) (q (q (q (w 0x169406d400180d2 0x15dc06980a501f6 0x2240a680750aea 0x1b2005c12b000a) (w 0x2c063810d04de 0xa840018001003e 0x14004800f103a 0x2240d980628003)) (q (w 0x924060863b0522 0x1a400280010536 0xa6c08f80848013 0x5a005c0050002) (w 0x1c06981210af6 0x2413780c91486 0xc01b807f0016 0x18ec149802100fa))) (q (w 0x30400282490536 0x18a001c0690002 0x6cc0b281470206 0x92414880890006) (w 0x18ec01080e70536 0x1a400280010182 0x1003a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446916 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,Z2166,(R Z3262 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4157 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1355,Z2359,Z3610⟩,⟨Z526,(R (R u96 Z1655 96) u128 128),Z2593,Z3859⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R u57 Z2921 57),(R Z3960 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1070 u69 69) u86 86) u87 87),Z2220,Z3351⟩,⟨Z444,(R u96 Z1432 96),Z2414,Z3670⟩,⟨Z588,Z1732,Z2647,Z3896⟩,⟨(R u96 Z794 96),(R u101 Z1937 101),(R u121 Z2937 121),(R (R Z3980 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1248 57),Z2253,Z3439⟩,⟨Z467,Z1508,(R Z2486 u128 128),Z3753⟩,⟨Z635,Z1787,Z2700,Z3917⟩,⟨Z865,(R u120 Z2049 120),(R u57 Z3013 57),(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4123,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3564⟩,⟨Z488,(R (R Z1577 u32 32) u63 63),Z2541,Z3792⟩,⟨Z700,Z1857,(R u120 Z2791 120),(R Z3940 u84 84)⟩,⟨Z887,Z2112,(R u121 Z3142 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z2170,Z3322⟩,⟨(R u1 Z402 1),(R Z1364 u28 28),Z2370,Z3641⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),Z2610,Z3863⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),(R u57 Z2925 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1094,Z2225,Z3385⟩,⟨Z451,Z1472,Z2424,Z3712⟩,⟨Z596,Z1749,(R u60 Z2655 60),(R Z3900 u84 84)⟩,⟨Z811,(R u101 Z1941 101),(R u121 Z2941 121),(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4107 u48 48),Z141,Z141⟩,(R u121 Z1265 121),Z2260,Z3477⟩,⟨Z476,(R u62 Z1518 62),(R u57 Z2493 57),Z3773⟩,⟨(R Z647 u69 69),Z1813,Z2722,Z3922⟩,⟨Z871,Z2064,(R u121 Z3037 121),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4133 u48 48),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,Z1325,(R u101 Z2313 101),Z3570⟩,⟨Z496,(R u96 Z1585 96),Z2553,Z3813⟩,⟨Z704,Z1868,(R u120 Z2833 120),Z3944⟩,⟨(R (R Z911 u84 84) u86 86),Z2128,(R u121 Z3150 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z994 u28 28),Z2194,Z3327⟩,⟨(R u65 Z421 65),Z1389,(R Z2379 u126 126),Z3651⟩,⟨Z545,(R u101 (R u65 Z1704 65) 101),Z2619,Z3873⟩,⟨Z754,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58),Z3969⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4089 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1146 7),Z2232,Z3401⟩,⟨Z455,Z1496,Z2462,Z3718⟩,⟨Z602,Z1754,(R u60 Z2662 60),Z3904⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),(R u121 Z2945 121),(R Z3989 u84 84)⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,(R u121 Z1274 121),(R Z2270 u124 124),Z3508⟩,⟨Z480,(R u96 Z1527 96),Z2511,Z3780⟩,⟨Z659,Z1822,(R u62 Z2758 62),(R Z3926 u48 48)⟩,⟨Z877,(R u57 Z2076 57),(R u121 Z3041 121),(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4140 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1335,(R u62 Z2335 62),Z3578⟩,⟨Z509,Z1595,(R Z2565 u58 58),Z3825⟩,⟨(R u7 Z714 7),(R u37 Z1875 37),(R u120 Z2886 120),Z3949⟩,⟨Z921,(R Z2141 u58 58),(R u64 (R u62 Z3173 62) 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4058 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1025,Z2214,Z3333⟩,⟨Z436,Z1393,(R (R Z2406 u48 48) u63 63),Z3663⟩,⟨(R Z569 u28 28),Z1726,Z2643,Z3877⟩,⟨(R (R Z782 u32 32) u48 48),(R u101 Z1933 101),(R u121 Z2933 121),(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1239 57),(R u60 Z2239 60),Z3432⟩,⟨Z459,Z1500,Z2474,Z3733⟩,⟨Z628,Z1761,Z2676,Z3913⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1999 71) 101),Z2999,(R Z3993 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4118 u48 48),Z162,Z162⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3524⟩,⟨Z484,(R (R Z1551 u86 86) u126 126),(R u121 Z2525 121),Z3786⟩,⟨Z677,Z1844,(R u62 Z2771 62),Z3930⟩,⟨Z881,(R u121 Z2100 121),(R u62 (R u57 Z3111 57) 62),(R (R Z4016 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4147 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1339,(R u62 Z2348 62),Z3593⟩,⟨Z520,(R u96 (R u88 Z1640 88) 96),Z2589,Z3840⟩,⟨(R u7 Z722 7),(R u37 Z1883 37),(R u120 (R u88 Z2895 88) 120),(R Z3953 u48 48)⟩,⟨Z932,Z2158,(R Z3258 u128 128),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z964 u84 84) u87 87),Z2167,Z3317⟩,⟨⟨(R u1 Z392 1),(R Z4161 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1358,Z2362,Z3620⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),Z2594,Z3860⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),(R u57 Z2922 57),(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1072 u69 69) u86 86) u87 87),Z2221,Z3352⟩,⟨Z446,(R (R Z1444 u84 84) u124 124),Z2415,Z3707⟩,⟨Z593,Z1734,(R u60 Z2649 60),Z3897⟩,⟨(R u96 Z796 96),(R u101 Z1938 101),(R u121 Z2938 121),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1250 57),Z2254,Z3445⟩,⟨Z469,(R u62 Z1509 62),(R Z2487 u128 128),Z3754⟩,⟨Z637,Z1788,(R u37 Z2703 37),Z3919⟩,⟨Z866,(R u120 Z2051 120),(R u57 Z3014 57),(R Z4001 u86 86)⟩⟩,⟨⟨⟨Z261,(R Z4130 u63 63),Z261,Z261⟩,(R Z1313 u58 58),(R u101 Z2307 101),Z3566⟩,⟨Z490,(R u96 Z1580 96),Z2542,Z3805⟩,⟨Z701,Z1865,(R (R Z2804 u86 86) u126 126),(R Z3941 u86 86)⟩,⟨Z889,Z2117,(R u121 Z3143 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z2174,Z3323⟩,⟨Z410,(R Z1365 u28 28),Z2373,Z3644⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),Z2615,Z3864⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1095,(R u60 Z2226 60),Z3386⟩,⟨Z452,Z1475,Z2427,Z3713⟩,⟨Z597,Z1750,(R u60 Z2656 60),(R Z3901 u86 86)⟩,⟨(R u1 Z814 1),Z1957,(R u121 Z2942 121),(R Z3986 u84 84)⟩⟩,⟨⟨⟨Z155,Z4108,Z155,Z155⟩,(R u121 Z1268 121),Z2262,Z3488⟩,⟨Z477,(R u62 Z1519 62),(R u57 Z2497 57),Z3775⟩,⟨(R Z649 u69 69),Z1814,(R u101 Z2742 101),Z3923⟩,⟨Z873,(R u57 Z2067 57),(R u121 Z3038 121),(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1328,(R u101 Z2317 101),Z3572⟩,⟨Z497,(R u96 Z1586 96),Z2560,Z3820⟩,⟨Z705,Z1869,(R u120 Z2834 120),Z3946⟩,⟨(R (R Z913 u84 84) u86 86),Z2135,(R u64 (R u62 Z3160 62) 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4055,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z995 u24 24) u28 28),Z2195,Z3328⟩,⟨(R u65 Z424 65),Z1390,(R Z2380 u126 126),Z3656⟩,⟨Z546,Z1712,Z2627,Z3874⟩,⟨Z758,(R u37 Z1910 37),(R u121 Z2930 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4090 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),(R u60 Z2233 60),Z3412⟩,⟨Z456,Z1497,Z2463,Z3721⟩,⟨Z605,Z1755,Z2663,Z3905⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),(R u121 Z2980 121),(R Z3990 u84 84)⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,(R u121 Z1276 121),(R Z2273 u124 124),Z3509⟩,⟨Z481,(R u96 Z1529 96),(R u121 Z2516 121),Z3782⟩,⟨Z664,Z1839,Z2760,Z3927⟩,⟨Z878,(R u57 Z2080 57),(R u60 (R (R Z3076 u28 28) u58 58) 60),(R (R Z4010 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4141,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1336,Z2336,Z3579⟩,⟨Z512,Z1598,(R Z2567 u58 58),Z3830⟩,⟨(R u7 Z716 7),(R u37 Z1876 37),(R u120 Z2888 120),Z3950⟩,⟨Z922,(R Z2143 u58 58),(R u62 (R Z3183 u58 58) 62),(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4059,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,Z2217,Z3335⟩,⟨Z440,(R u96 Z1421 96),Z2409,Z3665⟩,⟨(R Z570 u28 28),Z1727,Z2644,Z3879⟩,⟨(R u96 Z787 96),(R u101 Z1934 101),(R u121 Z2934 121),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1242 57),(R u60 Z2243 60),Z3433⟩,⟨Z460,Z1505,(R Z2482 u128 128),Z3746⟩,⟨Z629,Z1763,(R u120 Z2679 120),Z3914⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60),(R Z3994 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4119 u48 48),Z164,Z164⟩,Z1288,(R u37 Z2287 37),Z3530⟩,⟨Z485,Z1553,(R u121 Z2529 121),Z3787⟩,⟨Z685,Z1845,(R u62 Z2773 62),(R Z3937 u63 63)⟩,⟨Z882,(R u121 Z2102 121),(R u62 (R u57 Z3112 57) 62),Z4017⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4148 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1340,(R u62 Z2349 62),Z3601⟩,⟨Z522,(R u96 (R u88 Z1643 88) 96),Z2590,Z3841⟩,⟨(R u7 Z725 7),(R u37 Z1885 37),(R u120 (R u88 Z2898 88) 120),Z3954⟩,⟨Z935,Z2161,(R Z3259 u128 128),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4043 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z966 u84 84) u87 87),Z2168,Z3319⟩,⟨(R u1 Z396 1),(R Z1362 u28 28),Z2366,Z3632⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2597,Z3861⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),(R u57 Z2923 57),Z3962⟩⟩,⟨⟨⟨Z61,Z4081,Z61,Z61⟩,(R (R (R Z1073 u69 69) u86 86) u87 87),Z2222,Z3382⟩,⟨Z447,Z1469,Z2418,Z3708⟩,⟨Z594,Z1735,Z2650,Z3898⟩,⟨(R u96 Z800 96),(R u101 Z1939 101),(R u121 Z2939 121),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4105,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1251 57),Z2256,Z3458⟩,⟨Z470,(R u62 Z1510 62),Z2488,Z3756⟩,⟨Z644,Z1791,(R u37 Z2706 37),Z3920⟩,⟨Z868,(R u120 Z2054 120),(R u57 Z3015 57),(R Z4003 u86 86)⟩⟩,⟨⟨⟨Z264,(R Z4131 u63 63),Z264,Z264⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2310 101),Z3568⟩,⟨Z491,(R u96 Z1582 96),Z2547,Z3810⟩,⟨Z702,Z1866,Z2806,Z3942⟩,⟨Z899,Z2124,(R u121 Z3144 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z991 u24 24) u28 28),Z2191,Z3324⟩,⟨(R u65 Z415 65),(R Z1366 u28 28),(R Z2376 u126 126),Z3645⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),Z2616,Z3866⟩,⟨(R u71 Z749 71),Z1905,(R u57 Z2927 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1098 u24 24),Z2227,Z3388⟩,⟨Z453,Z1494,Z2430,Z3715⟩,⟨Z598,Z1752,Z2657,(R Z3902 u86 86)⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121),(R Z3987 u84 84)⟩⟩,⟨⟨⟨Z156,Z4109,Z156,Z156⟩,(R u121 Z1270 121),Z2264,Z3500⟩,⟨Z478,(R u62 Z1520 62),(R u57 Z2499 57),Z3776⟩,⟨(R Z651 u69 69),Z1817,Z2748,Z3924⟩,⟨Z875,(R u57 Z2070 57),(R u121 Z3039 121),(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1330,Z2325,Z3574⟩,⟨Z499,(R u96 Z1589 96),(R Z2562 u58 58),Z3821⟩,⟨(R u7 Z710 7),Z1870,(R u120 Z2837 120),Z3947⟩,⟨Z917,(R Z2138 u58 58),(R u62 Z3166 62),(R Z4027 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z996 u24 24) u28 28),Z2201,Z3330⟩,⟨(R u65 Z430 65),Z1391,(R Z2381 u126 126),Z3658⟩,⟨Z548,Z1723,Z2641,Z3875⟩,⟨Z759,(R u37 Z1911 37),(R u121 Z2931 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),(R u60 Z2237 60),Z3424⟩,⟨Z457,Z1498,Z2466,Z3722⟩,⟨Z609,Z1758,(R u60 Z2667 60),Z3906⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),(R u121 Z2981 121),(R Z3991 u84 84)⟩⟩,⟨⟨⟨Z160,Z4116,Z160,Z160⟩,(R u121 Z1277 121),(R Z2274 u124 124),Z3512⟩,⟨Z482,Z1532,(R u121 Z2519 121),Z3783⟩,⟨Z675,Z1842,(R u62 Z2762 62),Z3928⟩,⟨Z879,(R u121 Z2093 121),Z3105,(R Z4011 u86 86)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z4142,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,Z1337,(R u62 Z2339 62),Z3589⟩,⟨Z515,(R u96 (R u88 Z1634 88) 96),Z2586,Z3833⟩,⟨(R u7 Z719 7),(R u37 Z1879 37),(R u120 (R u88 Z2889 88) 120),Z3951⟩,⟨Z924,Z2145,Z3253,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,Z2218,Z3337⟩,⟨Z441,Z1423,Z2411,Z3666⟩,⟨(R Z571 u28 28),Z1728,Z2645,Z3881⟩,⟨Z788,(R u101 Z1935 101),(R u121 Z2935 121),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4101 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1244 57),Z2250,Z3436⟩,⟨Z461,Z1506,(R Z2484 u128 128),Z3750⟩,⟨Z631,Z1765,(R u120 Z2685 120),Z3915⟩,⟨(R u65 Z853 65),Z2011,(R u60 (R u57 Z3002 57) 60),(R (R Z3998 u63 63) u84 84)⟩⟩,⟨⟨⟨Z182,Z4120,Z182,Z182⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2291 37),Z3534⟩,⟨Z486,Z1564,(R u121 Z2532 121),Z3789⟩,⟨Z697,Z1849,(R Z2776 u56 56),(R Z3938 u63 63)⟩,⟨Z883,(R u121 Z2106 121),(R u57 Z3123 57),Z4018⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4152 u48 48) u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,(R Z2351 u48 48),Z3608⟩,⟨Z523,(R u96 (R u88 Z1646 88) 96),Z2591,Z3854⟩,⟨(R u71 Z733 71),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2906 120) u128 128),Z3955⟩,⟨Z938,Z2164,(R Z3260 u128 128),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,Z2169,Z3321⟩,⟨(R u1 Z398 1),(R Z1363 u28 28),Z2368,Z3635⟩,⟨Z535,(R u37 (R u1 Z1677 1) 37),Z2604,Z3862⟩,⟨(R u71 Z745 71),(R u101 Z1898 101),(R u57 Z2924 57),Z3963⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1083,Z2223,Z3384⟩,⟨Z450,Z1470,Z2420,Z3710⟩,⟨Z595,Z1737,Z2651,(R Z3899 u84 84)⟩,⟨(R u96 Z803 96),(R u101 Z1940 101),(R u121 Z2940 121),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4106,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1253 57),Z2258,Z3469⟩,⟨Z472,Z1517,(R u57 Z2490 57),Z3763⟩,⟨(R Z646 u69 69),Z1799,(R u37 Z2719 37),Z3921⟩,⟨Z869,(R Z2059 u72 72),(R u121 Z3036 121),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z4132,(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,Z1319,(R u101 Z2311 101),Z3569⟩,⟨Z493,(R u96 Z1583 96),Z2551,Z3811⟩,⟨Z703,Z1867,(R (R Z2830 u56 56) u63 63),Z3943⟩,⟨Z910,Z2126,(R u121 Z3149 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z992 u24 24) u28 28),Z2193,Z3325⟩,⟨(R u65 Z418 65),Z1388,(R Z2378 u126 126),Z3647⟩,⟨Z544,(R u101 (R u65 Z1703 65) 101),Z2618,Z3868⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R u57 Z2928 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1102 u24 24),(R u60 Z2231 60),Z3390⟩,⟨Z454,Z1495,Z2434,Z3716⟩,⟨Z599,Z1753,(R u60 Z2661 60),Z3903⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121),(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z157,(R Z4113 u63 63),Z157,Z157⟩,(R u121 Z1271 121),Z2267,Z3505⟩,⟨Z479,(R Z1521 u32 32),(R u57 Z2503 57),Z3778⟩,⟨Z652,Z1818,Z2753,(R Z3925 u48 48)⟩,⟨Z876,(R u57 Z2074 57),(R u121 Z3040 121),(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4139 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1331,Z2329,Z3577⟩,⟨Z503,Z1592,(R Z2563 u58 58),Z3823⟩,⟨(R u7 Z713 7),(R u37 Z1873 37),Z2843,Z3948⟩,⟨Z919,(R Z2140 u58 58),(R u64 (R u62 Z3172 62) 64),Z4028⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,Z1023,Z2203,Z3331⟩,⟨(R u65 Z431 65),Z1392,Z2382,Z3661⟩,⟨Z555,Z1724,Z2642,Z3876⟩,⟨Z769,(R u101 Z1932 101),(R u121 Z2932 121),Z3972⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1235,Z2238,Z3427⟩,⟨Z458,Z1499,Z2472,Z3724⟩,⟨(R Z621 u5 5),Z1760,(R u120 Z2674 120),Z3908⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z1997 71) 101),(R u121 Z2982 121),(R (R Z3992 u48 48) u84 84)⟩⟩,⟨⟨⟨Z161,Z4117,Z161,Z161⟩,(R u121 Z1279 121),Z2276,Z3515⟩,⟨Z483,(R u96 Z1538 96),(R u121 Z2523 121),Z3784⟩,⟨Z676,Z1843,(R u62 Z2770 62),Z3929⟩,⟨Z880,(R u121 Z2096 121),(R u62 (R u57 Z3110 57) 62),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4146 u63 63),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1338,(R u62 Z2346 62),Z3591⟩,⟨Z519,(R u96 (R u88 Z1637 88) 96),Z2588,Z3835⟩,⟨(R u7 Z720 7),(R u37 Z1880 37),(R u120 (R u88 Z2892 88) 120),Z3952⟩,⟨Z926,Z2156,Z3257,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4064 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),Z2219,Z3339⟩,⟨Z443,(R u96 Z1426 96),Z2412,Z3668⟩,⟨(R Z572 u28 28),Z1729,Z2646,Z3895⟩,⟨(R u96 Z790 96),(R u101 Z1936 101),(R u121 Z2936 121),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4102 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1245 57),Z2251,Z3437⟩,⟨Z462,(R u62 Z1507 62),(R Z2485 u128 128),Z3752⟩,⟨Z632,Z1773,(R (R Z2697 u84 84) u124 124),Z3916⟩,⟨Z864,Z2024,(R u60 (R u57 Z3003 57) 60),(R Z3999 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4122,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3563⟩,⟨Z487,Z1565,Z2537,Z3791⟩,⟨Z699,Z1852,(R u120 Z2780 120),Z3939⟩,⟨Z884,(R u121 Z2109 121),(R u57 Z3124 57),Z4020⟩⟩,⟨⟨⟨Z387,Z4153,Z387,Z387⟩,Z1353,Z2356,Z3609⟩,⟨Z525,(R u96 (R u88 Z1649 88) 96),Z2592,Z3858⟩,⟨(R u71 Z736 71),(R u101 Z1889 101),(R u57 Z2920 57),(R Z3959 u63 63)⟩,⟨Z940,Z2165,(R Z3261 u128 128),Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
